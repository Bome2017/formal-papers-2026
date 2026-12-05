module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Stability of Individually
   Eventually Positive Semigroups on $L^p$-Spaces", arXiv:2608.15038,
   https://arxiv.org/abs/2608.15038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Function.Lp.Order
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.MeanInequalities
public import TauCeti.Analysis.Semigroups.Basic

/-!
# Vector $L^p$ Power-Mean, Orbit Integration, and Vogt's Lemma

This module formalizes the real-valued $L^p(\Omega, \mu; \mathbb{R})$ vector power-mean, orbit
integration operator, and Vogt's lattice supremum representation used in the proof of the main
stability theorem of Loris Arnold, *Stability of Individually Eventually Positive Semigroups on
$L^p$-Spaces* (`arXiv:2608.15038`), proved under standard Lean axioms and without any
$\sigma$-finiteness assumption on $(\Omega, \mu)$.

## Main declarations

* `Papers.arxiv_2608_15038.lpTimePowerMean`: for $1 < p < \infty$ and a continuous curve
  $u : \mathbb{R} \to L^p(\Omega, \mu; \mathbb{R})$ on $[a, b]$, the vector $L^p$ power-mean
  $F = \left(\int_a^b |u(t)|^p \, dt\right)^{1/p} \in L^p(\Omega, \mu; \mathbb{R})_+$ constructed
  as the limit of dyadic Riemann-partition approximations on arbitrary measure spaces.
* `Papers.arxiv_2608_15038.lpTimePowerMean_nonneg`,
  `Papers.arxiv_2608_15038.norm_lpTimePowerMean_rpow`, and
  `Papers.arxiv_2608_15038.norm_lpTimePowerMean_rpow_intervalIntegral`: nonnegativity $0 \le F$
  and the norm identities $\|F\|_p^p = \int_{I_{a,b}} \|u(t)\|_p^p \, dt = \int_a^b \|u(t)\|_p^p$.
* `Papers.arxiv_2608_15038.lpOrbitIntegralCLM` and
  `Papers.arxiv_2608_15038.abs_lpOrbitIntegralCLM_le`: the bounded linear orbit integration
  operator $J : L^{p'}((a, b]) \to L^p(\Omega, \mu; \mathbb{R})$, $Jh = \int_a^b h(t) u(t) \, dt$,
  and the vector Hölder inequality $|Jh| \le \|h\|_{p'} F$.
* `Papers.arxiv_2608_15038.isLUB_lpOrbitIntegralCLM_unitBall` and
  `Papers.arxiv_2608_15038.integral_norm_rpow_le_of_forall_lpOrbitIntegral_le`: Vogt's lattice
  supremum representation of $\left(\int_a^b |u(t)|^p \, dt\right)^{1/p}$ over the positive unit
  ball of $L^{p'}((a, b])$ for positive curves $u(t) \ge 0$, together with the resulting
  norm-integral bound.

## Source correspondence

* Section 3, lines 289–304 (`\eqref{eqJf}`): `lpTimePowerMean`, `lpTimePowerMean_nonneg`,
  `norm_lpTimePowerMean_rpow`, `lpOrbitIntegralCLM`, `abs_lpOrbitIntegralCLM_le`.
* Section 3, lines 379–403 (Vogt's lattice duality lemma and norm bound):
  `isLUB_lpOrbitIntegralCLM_unitBall`, `integral_norm_rpow_le_of_forall_lpOrbitIntegral_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_15038

/-! ## Conjugate-exponent and `Lp` norm-power helpers -/

section BasicHelpers

private lemma conjExponent_one_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    1 < ENNReal.conjExponent p :=
  (ENNReal.HolderConjugate.lt_top_iff_one_lt p (ENNReal.conjExponent p)).1 hptop.lt_top

private lemma conjExponent_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    ENNReal.conjExponent p ≠ ⊤ :=
  ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).2 hp1).ne

private lemma conjExponent_one_le {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    1 ≤ ENNReal.conjExponent p :=
  ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p

private lemma holderConjugate_toReal {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal :=
  ENNReal.HolderConjugate.toReal_of_ne_top hptop (conjExponent_ne_top hp1)

private lemma toReal_pos_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hptop

private lemma lp_norm_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (f : Lp ℝ p μ) :
    ‖f‖ ^ p.toReal = ∫ ω, ‖f ω‖ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hf := Lp.memLp f
  have hnorm : ‖f‖ = (∫ ω, ‖f ω‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ := by
    rw [Lp.norm_def, hf.eLpNorm_eq_integral_rpow_norm hp0 hptop,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
  rw [hnorm, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

end BasicHelpers

/-! ## Finite-family $L^p$ power-means and dyadic partitions -/

section FinitePowerMean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def finitePowerMeanFun (p : ℝ≥0∞) {N : ℕ} (v : Fin N → Lp ℝ p μ) (δ : ℝ) (ω : Ω) : ℝ :=
  (∑ k : Fin N, |v k ω| ^ p.toReal * δ) ^ (1 / p.toReal)

private lemma finitePowerMeanFun_nonneg {p : ℝ≥0∞} {N : ℕ} (v : Fin N → Lp ℝ p μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (ω : Ω) :
    0 ≤ finitePowerMeanFun p v δ ω :=
  Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hδ) _

private lemma finitePowerMeanFun_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {N : ℕ} (v : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) (ω : Ω) :
    (finitePowerMeanFun p v δ ω) ^ p.toReal = ∑ k : Fin N, |v k ω| ^ p.toReal * δ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hsum : 0 ≤ ∑ k : Fin N, |v k ω| ^ p.toReal * δ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hδ
  rw [finitePowerMeanFun, ← Real.rpow_mul hsum, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

private lemma memLp_finitePowerMeanFun {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {N : ℕ} (v : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (finitePowerMeanFun p v δ) p μ := by
  have hint : Integrable
      (fun ω ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)), |v k ω| ^ p.toReal * δ) μ := by
    refine integrable_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ ?_
    have hk := (Lp.memLp (v k)).integrable_norm_rpow hp0 hptop
    simpa only [Real.norm_eq_abs] using hk.mul_const δ
  have hmeas : AEStronglyMeasurable (finitePowerMeanFun p v δ) μ :=
    (hint.aestronglyMeasurable.aemeasurable.pow_const (1 / p.toReal)).aestronglyMeasurable
  have hint_norm : Integrable (fun ω ↦ ‖finitePowerMeanFun p v δ ω‖ ^ p.toReal) μ := by
    refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (finitePowerMeanFun_nonneg v hδ ω),
      finitePowerMeanFun_rpow hp0 hptop v hδ ω]
  rw [← memLp_norm_rpow_iff hmeas hp0 hptop, ENNReal.div_self hp0 hptop, memLp_one_iff_integrable]
  exact hint_norm

private def lpFinitePowerMean (p : ℝ≥0∞) (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {N : ℕ} (v : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) : Lp ℝ p μ :=
  (memLp_finitePowerMeanFun hp0 hptop v hδ).toLp (finitePowerMeanFun p v δ)

private lemma coeFn_lpFinitePowerMean {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {N : ℕ} (v : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ⇑(lpFinitePowerMean p hp0 hptop v hδ) =ᵐ[μ] finitePowerMeanFun p v δ :=
  (memLp_finitePowerMeanFun hp0 hptop v hδ).coeFn_toLp

private lemma lpFinitePowerMean_nonneg {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {N : ℕ} (v : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ lpFinitePowerMean p hp0 hptop v hδ := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_lpFinitePowerMean hp0 hptop v hδ] with ω hω
  rw [hω]
  exact finitePowerMeanFun_nonneg v hδ ω

private lemma norm_lpFinitePowerMean_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {N : ℕ} (v : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖lpFinitePowerMean p hp0 hptop v hδ‖ ^ p.toReal =
      ∑ k : Fin N, ‖v k‖ ^ p.toReal * δ := by
  rw [lp_norm_rpow_eq_integral hp0 hptop]
  have hcongr : (fun ω ↦ ‖lpFinitePowerMean p hp0 hptop v hδ ω‖ ^ p.toReal) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)), ‖v k ω‖ ^ p.toReal * δ := by
    filter_upwards [coeFn_lpFinitePowerMean hp0 hptop v hδ] with ω hω
    rw [hω, Real.norm_of_nonneg (finitePowerMeanFun_nonneg v hδ ω),
      finitePowerMeanFun_rpow hp0 hptop v hδ ω]
    simp only [Real.norm_eq_abs]
  rw [integral_congr_ae hcongr,
    integral_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      ((Lp.memLp (v k)).integrable_norm_rpow hp0 hptop).mul_const δ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const, lp_norm_rpow_eq_integral hp0 hptop (v k)]

private lemma finitePowerMeanFun_eq_piLp_norm {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {N : ℕ} (v : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) (ω : Ω) :
    finitePowerMeanFun p v δ ω =
      ‖WithLp.toLp p (fun k : Fin N ↦ v k ω * δ ^ (1 / p.toReal))‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [PiLp.norm_eq_sum hp_pos, finitePowerMeanFun]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hδ _),
    Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hδ _),
    ← Real.rpow_mul hδ, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

private lemma norm_lpFinitePowerMean_sub_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {N : ℕ} (v w : Fin N → Lp ℝ p μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖lpFinitePowerMean p (zero_lt_one.trans_le Fact.out).ne' hptop v hδ -
        lpFinitePowerMean p (zero_lt_one.trans_le Fact.out).ne' hptop w hδ‖ ^ p.toReal ≤
      ∑ k : Fin N, ‖v k - w k‖ ^ p.toReal * δ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [lp_norm_rpow_eq_integral hp0 hptop]
  have hae_sub : ∀ᵐ ω ∂μ, ∀ k : Fin N, (v k - w k) ω = v k ω - w k ω := by
    rw [eventually_all]
    intro k
    exact Lp.coeFn_sub (v k) (w k)
  have hpoint : ∀ᵐ ω ∂μ,
      ‖(lpFinitePowerMean p hp0 hptop v hδ - lpFinitePowerMean p hp0 hptop w hδ) ω‖ ^ p.toReal ≤
        ∑ k ∈ (Finset.univ : Finset (Fin N)), ‖(v k - w k) ω‖ ^ p.toReal * δ := by
    filter_upwards [Lp.coeFn_sub (lpFinitePowerMean p hp0 hptop v hδ)
        (lpFinitePowerMean p hp0 hptop w hδ),
      coeFn_lpFinitePowerMean hp0 hptop v hδ,
      coeFn_lpFinitePowerMean hp0 hptop w hδ, hae_sub] with ω hsub hv hw hvw
    rw [hsub, Pi.sub_apply, hv, hw,
      finitePowerMeanFun_eq_piLp_norm hp0 hptop v hδ ω,
      finitePowerMeanFun_eq_piLp_norm hp0 hptop w hδ ω]
    set xv : PiLp p (fun _ : Fin N ↦ ℝ) :=
      WithLp.toLp p (fun k : Fin N ↦ v k ω * δ ^ (1 / p.toReal))
    set xw : PiLp p (fun _ : Fin N ↦ ℝ) :=
      WithLp.toLp p (fun k : Fin N ↦ w k ω * δ ^ (1 / p.toReal))
    have htri : ‖‖xv‖ - ‖xw‖‖ ≤ ‖xv - xw‖ := by
      simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le xv xw
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
    refine hrpow.trans_eq ?_
    rw [PiLp.norm_eq_sum hp_pos,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff : (xv - xw) k = (v k - w k) ω * δ ^ (1 / p.toReal) := by
      change v k ω * δ ^ (1 / p.toReal) - w k ω * δ ^ (1 / p.toReal) = _
      rw [hvw k, sub_mul]
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hδ _),
      Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hδ _),
      ← Real.rpow_mul hδ, one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.norm_eq_abs]
  have hint_lhs : Integrable (fun ω ↦
      ‖(lpFinitePowerMean p hp0 hptop v hδ -
        lpFinitePowerMean p hp0 hptop w hδ) ω‖ ^ p.toReal) μ :=
    (Lp.memLp _).integrable_norm_rpow hp0 hptop
  have hint_rhs : Integrable
      (fun ω ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)), ‖(v k - w k) ω‖ ^ p.toReal * δ) μ :=
    integrable_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      ((Lp.memLp (v k - w k)).integrable_norm_rpow hp0 hptop).mul_const δ
  calc
    ∫ ω, ‖(lpFinitePowerMean p hp0 hptop v hδ -
        lpFinitePowerMean p hp0 hptop w hδ) ω‖ ^ p.toReal ∂μ
      ≤ ∫ ω, (∑ k ∈ (Finset.univ : Finset (Fin N)), ‖(v k - w k) ω‖ ^ p.toReal * δ) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs hpoint
    _ = ∑ k : Fin N, ‖v k - w k‖ ^ p.toReal * δ := by
        rw [integral_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
          ((Lp.memLp (v k - w k)).integrable_norm_rpow hp0 hptop).mul_const δ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_mul_const, lp_norm_rpow_eq_integral hp0 hptop (v k - w k)]

private lemma sum_fin_pow_two_coarsen {M : Type*} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n)
    (f : Fin (2 ^ m) → M) :
    ∑ j : Fin (2 ^ n), f ⟨j.1 / 2 ^ (n - m), by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hmn]
      exact j.2⟩ =
      2 ^ (n - m) • ∑ k : Fin (2 ^ m), f k := by
  have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  let e : Fin (2 ^ m) × Fin (2 ^ (n - m)) ≃ Fin (2 ^ n) :=
    finProdFinEquiv.trans (finCongr hpow)
  rw [← Equiv.sum_comp e]
  have he : ∀ x : Fin (2 ^ m) × Fin (2 ^ (n - m)),
      (⟨(e x).1 / 2 ^ (n - m), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hmn]
        exact (e x).2⟩ : Fin (2 ^ m)) = x.1 := by
    rintro ⟨k, r⟩
    ext
    dsimp [e, finProdFinEquiv]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt r.2, zero_add]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.smul_sum]

/-! ### Dyadic partition geometry on `[a, b]` -/

private def dyadicStep (a b : ℝ) (m : ℕ) : ℝ :=
  (b - a) / (2 : ℝ) ^ m

private def dyadicPt (a b : ℝ) (m k : ℕ) : ℝ :=
  a + (k : ℝ) * dyadicStep a b m

private abbrev dyadicCell (a b : ℝ) (m k : ℕ) : Set ℝ :=
  Set.Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1))

private lemma dyadicStep_nonneg {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    0 ≤ dyadicStep a b m :=
  div_nonneg (sub_nonneg.2 hab) (by positivity)

private lemma dyadicStep_pos {a b : ℝ} (hab : a < b) (m : ℕ) :
    0 < dyadicStep a b m :=
  div_pos (sub_pos.2 hab) (by positivity)

private lemma sum_dyadicStep (a b : ℝ) (m : ℕ) :
    ∑ _k : Fin (2 ^ m), dyadicStep a b m = b - a := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, dyadicStep]
  exact mul_div_cancel₀ (b - a) (by positivity)

private lemma dyadicPt_zero (a b : ℝ) (m : ℕ) :
    dyadicPt a b m 0 = a := by
  simp [dyadicPt]

private lemma dyadicPt_last (a b : ℝ) (m : ℕ) :
    dyadicPt a b m (2 ^ m) = b := by
  simp only [dyadicPt, dyadicStep, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel]

private lemma dyadicPt_mono {a b : ℝ} (hab : a ≤ b) (m : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    dyadicPt a b m j ≤ dyadicPt a b m k := by
  unfold dyadicPt
  gcongr
  exact dyadicStep_nonneg hab m

private lemma dyadicPt_mem_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicPt a b m k ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · calc
      a = dyadicPt a b m 0 := (dyadicPt_zero a b m).symm
      _ ≤ dyadicPt a b m k := dyadicPt_mono hab m (Nat.zero_le k)
  · calc
      dyadicPt a b m k ≤ dyadicPt a b m (2 ^ m) := dyadicPt_mono hab m hk
      _ = b := dyadicPt_last a b m

private lemma dyadicCell_subset_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : Fin (2 ^ m)) :
    dyadicCell a b m k.1 ⊆ Set.Icc a b := by
  intro t ht
  exact ⟨(dyadicPt_mem_Icc hab m k.2.le).1.trans ht.1.le,
    ht.2.trans (dyadicPt_mem_Icc hab m (Nat.succ_le_of_lt k.2)).2⟩

private lemma dyadicCell_subset_Ioc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : Fin (2 ^ m)) :
    dyadicCell a b m k.1 ⊆ Set.Ioc a b := by
  intro t ht
  exact ⟨(dyadicPt_mem_Icc hab m k.2.le).1.trans_lt ht.1,
    ht.2.trans (dyadicPt_mem_Icc hab m (Nat.succ_le_of_lt k.2)).2⟩

private lemma dyadicPt_sub_self (a b : ℝ) (m k : ℕ) :
    dyadicPt a b m (k + 1) - dyadicPt a b m k = dyadicStep a b m := by
  simp only [dyadicPt, Nat.cast_add, Nat.cast_one]
  ring

private lemma volume_real_dyadicCell {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : ℕ) :
    volume.real (dyadicCell a b m k) = dyadicStep a b m := by
  rw [dyadicCell, Real.volume_real_Ioc_of_le (dyadicPt_mono hab m (Nat.le_succ k)),
    dyadicPt_sub_self]

private lemma volume_dyadicCell_ne_top (a b : ℝ) (m k : ℕ) :
    volume (dyadicCell a b m k) ≠ ⊤ := by
  rw [dyadicCell, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private lemma pairwiseDisjoint_dyadicCell {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    (↑(Finset.univ : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))).PairwiseDisjoint
      (fun k : Fin (2 ^ m) ↦ dyadicCell a b m k.1) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_iff]
  intro t ⟨hti, htj⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : dyadicPt a b m (i.1 + 1) ≤ dyadicPt a b m j.1 :=
      dyadicPt_mono hab m (Nat.succ_le_of_lt hlt)
    linarith [hti.2, htj.1]
  · have hle : dyadicPt a b m (j.1 + 1) ≤ dyadicPt a b m i.1 :=
      dyadicPt_mono hab m (Nat.succ_le_of_lt hgt)
    linarith [htj.2, hti.1]

private lemma biUnion_dyadicCell_range {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    ∀ n : ℕ, (⋃ k ∈ Finset.range n, dyadicCell a b m k) =
      Set.Ioc a (dyadicPt a b m n)
  | 0 => by simp [dyadicPt_zero]
  | n + 1 => by
    have hsplit : (⋃ k ∈ Finset.range (n + 1), dyadicCell a b m k) =
        (⋃ k ∈ Finset.range n, dyadicCell a b m k) ∪ dyadicCell a b m n := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨k, hk, htk⟩
        rcases hk.lt_or_eq with hlt | rfl
        · exact Or.inl ⟨k, hlt, htk⟩
        · exact Or.inr htk
      · rintro (⟨k, hlt, htk⟩ | htn)
        · exact ⟨k, hlt.le, htk⟩
        · exact ⟨n, le_rfl, htn⟩
    rw [hsplit, biUnion_dyadicCell_range hab m n, dyadicCell, Set.Ioc_union_Ioc_eq_Ioc]
    · calc
        a = dyadicPt a b m 0 := (dyadicPt_zero a b m).symm
        _ ≤ dyadicPt a b m n := dyadicPt_mono hab m (Nat.zero_le n)
    · exact dyadicPt_mono hab m (Nat.le_succ n)

private lemma iUnion_dyadicCell {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    (⋃ k : Fin (2 ^ m), dyadicCell a b m k.1) = Set.Ioc a b := by
  ext t
  simp only [Set.mem_iUnion, Fin.exists_iff]
  have h := Set.ext_iff.1 (biUnion_dyadicCell_range hab m (2 ^ m)) t
  simpa only [Set.mem_iUnion, Finset.mem_range, dyadicPt_last] using h

private lemma setIntegral_Ioc_eq_sum_dyadicCell {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (m : ℕ) {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioc a b) volume) :
    ∫ t in Set.Ioc a b, f t = ∑ k : Fin (2 ^ m), ∫ t in dyadicCell a b m k.1, f t := by
  have hU : (⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ m))), dyadicCell a b m k.1) = Set.Ioc a b := by
    simpa using iUnion_dyadicCell hab m
  have hbi := integral_biUnion_finset (Finset.univ : Finset (Fin (2 ^ m)))
    (s := fun k : Fin (2 ^ m) ↦ dyadicCell a b m k.1)
    (fun _ _ ↦ measurableSet_Ioc)
    (pairwiseDisjoint_dyadicCell hab m)
    (fun k _ ↦ hf.mono_set (dyadicCell_subset_Ioc hab m k))
  simpa only [hU] using hbi

private lemma dyadicStep_coarsen (a b : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (2 : ℝ) ^ (n - m) * dyadicStep a b n = dyadicStep a b m := by
  unfold dyadicStep
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow]
  field_simp

private lemma dist_dyadicPt_coarsen_le {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (hmn : m ≤ n)
    (j : Fin (2 ^ n)) :
    |dyadicPt a b n j.1 - dyadicPt a b m (j.1 / 2 ^ (n - m))| ≤ dyadicStep a b m := by
  have hstep_n : 0 ≤ dyadicStep a b n := dyadicStep_nonneg hab n
  have hdiv_le : (j.1 / 2 ^ (n - m)) * 2 ^ (n - m) ≤ j.1 := Nat.div_mul_le_self _ _
  have hlt_succ : j.1 < (j.1 / 2 ^ (n - m) + 1) * 2 ^ (n - m) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).1 (lt_add_one _)
  have h1 : dyadicPt a b m (j.1 / 2 ^ (n - m)) ≤ dyadicPt a b n j.1 := by
    unfold dyadicPt
    rw [← dyadicStep_coarsen a b hmn, ← mul_assoc]
    gcongr
    exact_mod_cast hdiv_le
  have h2 : dyadicPt a b n j.1 - dyadicPt a b m (j.1 / 2 ^ (n - m)) ≤ dyadicStep a b m := by
    unfold dyadicPt
    rw [← dyadicStep_coarsen a b hmn]
    have hj_le : (j.1 : ℝ) ≤ ((j.1 / 2 ^ (n - m) : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (n - m) := by
      exact_mod_cast hlt_succ.le
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  exact h2

private lemma tendsto_dyadicStep_zero (a b : ℝ) :
    Tendsto (dyadicStep a b) atTop (𝓝 0) := by
  unfold dyadicStep
  simpa using tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

private lemma lpFinitePowerMean_coarsen_eq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (hmn : m ≤ n) (v : Fin (2 ^ m) → Lp ℝ p μ) :
    lpFinitePowerMean p hp0 hptop
      (fun j : Fin (2 ^ n) ↦ v ⟨j.1 / 2 ^ (n - m), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hmn]
        exact j.2⟩)
      (dyadicStep_nonneg hab n) =
      lpFinitePowerMean p hp0 hptop v (dyadicStep_nonneg hab m) := by
  unfold lpFinitePowerMean
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [finitePowerMeanFun]
  congr 1
  have hsum := sum_fin_pow_two_coarsen (M := ℝ) hmn
    (fun k : Fin (2 ^ m) ↦ |v k ω| ^ p.toReal * dyadicStep a b n)
  rw [hsum, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_left_comm, dyadicStep_coarsen a b hmn]

private lemma tendsto_dyadic_riemann_sum {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    Tendsto (fun m : ℕ ↦ ∑ k : Fin (2 ^ m), φ (dyadicPt a b m k.1) * dyadicStep a b m)
      atTop (𝓝 (∫ t in Set.Ioc a b, φ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨0, fun m _ ↦ ?_⟩
    simp [dyadicStep, hε]
  · have hφ_int : IntegrableOn φ (Set.Ioc a b) volume :=
      hφ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have huc : UniformContinuousOn φ (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφ
    have hη : 0 < ε / (2 * (b - a)) := div_pos hε (mul_pos zero_lt_two (sub_pos.2 hab_lt))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (b - a))) hη
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 (tendsto_dyadicStep_zero a b) δ hδ_pos)
    refine ⟨M, fun m hm ↦ ?_⟩
    have hm_step : dyadicStep a b m < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (dyadicStep_nonneg hab_lt.le m)] using hM m hm
    rw [Real.dist_eq, setIntegral_Ioc_eq_sum_dyadicCell hab_lt.le m hφ_int]
    have hconst : ∀ k : Fin (2 ^ m),
        φ (dyadicPt a b m k.1) * dyadicStep a b m =
          ∫ _t in dyadicCell a b m k.1, φ (dyadicPt a b m k.1) := by
      intro k
      rw [setIntegral_const, volume_real_dyadicCell hab_lt.le m k.1, smul_eq_mul, mul_comm]
    simp_rw [hconst, ← Finset.sum_sub_distrib]
    calc
      |∑ k : Fin (2 ^ m), ((∫ _t in dyadicCell a b m k.1, φ (dyadicPt a b m k.1)) -
          ∫ t in dyadicCell a b m k.1, φ t)|
        ≤ ∑ k : Fin (2 ^ m), |(∫ _t in dyadicCell a b m k.1, φ (dyadicPt a b m k.1)) -
            ∫ t in dyadicCell a b m k.1, φ t| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (2 ^ m), |∫ t in dyadicCell a b m k.1, (φ (dyadicPt a b m k.1) - φ t)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_sub (integrableOn_const (volume_dyadicCell_ne_top a b m k.1))
            (hφ_int.mono_set (dyadicCell_subset_Ioc hab_lt.le m k))]
      _ ≤ ∑ k : Fin (2 ^ m), (ε / (2 * (b - a))) * dyadicStep a b m := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hbound : ∀ᵐ t ∂volume.restrict (dyadicCell a b m k.1),
              ‖φ (dyadicPt a b m k.1) - φ t‖ ≤ ε / (2 * (b - a)) := by
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine Eventually.of_forall fun t ht ↦ ?_
            have hk_mem : dyadicPt a b m k.1 ∈ Set.Icc a b :=
              dyadicPt_mem_Icc hab_lt.le m k.2.le
            have ht_mem : t ∈ Set.Icc a b := dyadicCell_subset_Icc hab_lt.le m k ht
            have hdist : dist (dyadicPt a b m k.1) t < δ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht.1)]
              have hle : t - dyadicPt a b m k.1 ≤ dyadicStep a b m := by
                have := ht.2
                linarith [dyadicPt_sub_self a b m k.1]
              exact hle.trans_lt hm_step
            exact (hδ _ hk_mem _ ht_mem hdist).le
          calc
            |∫ t in dyadicCell a b m k.1, (φ (dyadicPt a b m k.1) - φ t)|
              = ‖∫ t in dyadicCell a b m k.1, (φ (dyadicPt a b m k.1) - φ t)‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ (ε / (2 * (b - a))) * (volume.restrict (dyadicCell a b m k.1)).real Set.univ :=
                norm_integral_le_of_norm_le_const hbound
            _ = (ε / (2 * (b - a))) * dyadicStep a b m := by
                rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real,
                  volume_real_dyadicCell hab_lt.le m k.1]
      _ = ε / 2 := by
          rw [← Finset.mul_sum, sum_dyadicStep]
          have hba : b - a ≠ 0 := (sub_pos.2 hab_lt).ne'
          field_simp [hba]
      _ < ε := half_lt_self hε

end FinitePowerMean

/-! ## Section 1: Continuous-curve vector $L^p$ power-mean -/

section TimePowerMean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def dyadicSamplePowerMean (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (m : ℕ) : Lp ℝ p μ :=
  lpFinitePowerMean p (zero_lt_one.trans_le Fact.out).ne' hptop
    (fun k : Fin (2 ^ m) ↦ u (dyadicPt a b m k.1)) (dyadicStep_nonneg hab m)

private lemma norm_dyadicSamplePowerMean_sub_rpow_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) {m n : ℕ} (hmn : m ≤ n) :
    ‖dyadicSamplePowerMean p hptop hab u n -
        dyadicSamplePowerMean p hptop hab u m‖ ^ p.toReal ≤
      ∑ j : Fin (2 ^ n),
        ‖u (dyadicPt a b n j.1) - u (dyadicPt a b m (j.1 / 2 ^ (n - m)))‖ ^ p.toReal *
          dyadicStep a b n := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  unfold dyadicSamplePowerMean
  rw [← lpFinitePowerMean_coarsen_eq hp0 hptop hab hmn
    (fun k : Fin (2 ^ m) ↦ u (dyadicPt a b m k.1))]
  exact norm_lpFinitePowerMean_sub_rpow_le hptop _ _ (dyadicStep_nonneg hab n)

private lemma cauchySeq_dyadicSamplePowerMean (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ)
    (hu : ContinuousOn u (Set.Icc a b)) :
    CauchySeq (dyadicSamplePowerMean p hptop hab u) := by
  have hp_pos : 0 < p.toReal := toReal_pos_of_one_lt hp1 hptop
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨0, fun m _ n _ ↦ ?_⟩
    have hz : ∀ k, dyadicSamplePowerMean p hptop (le_refl a) u k = 0 := by
      intro k
      have h0 : ‖dyadicSamplePowerMean p hptop (le_refl a) u k‖ ^ p.toReal = 0 := by
        rw [dyadicSamplePowerMean, norm_lpFinitePowerMean_rpow]
        simp [dyadicStep]
      have hn : ‖dyadicSamplePowerMean p hptop (le_refl a) u k‖ = 0 := by
        contrapose! h0
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _).ne'
      exact norm_eq_zero.1 hn
    simp [hz m, hz n, hε]
  · have hba_pos : 0 < b - a := sub_pos.2 hab_lt
    have hba_rpow_pos : 0 < (b - a) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hba_pos _
    set η := (ε / 3) / (b - a) ^ (1 / p.toReal)
    have hη_pos : 0 < η := div_pos (by linarith) hba_rpow_pos
    have huc : UniformContinuousOn u (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hu
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη_pos
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_dyadicStep_zero a b) δ hδ_pos
    have hclose : ∀ n ≥ M,
        dist (dyadicSamplePowerMean p hptop hab_lt.le u n)
          (dyadicSamplePowerMean p hptop hab_lt.le u M) < ε / 2 := by
      intro n hn
      have hM_step : dyadicStep a b M < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (dyadicStep_nonneg hab_lt.le M)] using hM M le_rfl
      have hrpow_le : ‖dyadicSamplePowerMean p hptop hab_lt.le u n -
          dyadicSamplePowerMean p hptop hab_lt.le u M‖ ^ p.toReal ≤
          η ^ p.toReal * (b - a) := by
        refine (norm_dyadicSamplePowerMean_sub_rpow_le p hptop hab_lt.le u hn).trans ?_
        calc
          ∑ j : Fin (2 ^ n),
              ‖u (dyadicPt a b n j.1) - u (dyadicPt a b M (j.1 / 2 ^ (n - M)))‖ ^ p.toReal *
                dyadicStep a b n
            ≤ ∑ _j : Fin (2 ^ n), η ^ p.toReal * dyadicStep a b n := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le)
                (dyadicStep_nonneg hab_lt.le n)
              have hj_mem : dyadicPt a b n j.1 ∈ Set.Icc a b :=
                dyadicPt_mem_Icc hab_lt.le n j.2.le
              have hM_lt : j.1 / 2 ^ (n - M) < 2 ^ M := by
                rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hn]
                exact j.2
              have hM_mem : dyadicPt a b M (j.1 / 2 ^ (n - M)) ∈ Set.Icc a b :=
                dyadicPt_mem_Icc hab_lt.le M hM_lt.le
              have hdist : dist (dyadicPt a b n j.1) (dyadicPt a b M (j.1 / 2 ^ (n - M))) < δ := by
                rw [Real.dist_eq]
                exact (dist_dyadicPt_coarsen_le hab_lt.le hn j).trans_lt hM_step
              simpa [dist_eq_norm] using (hδ _ hj_mem _ hM_mem hdist).le
          _ = η ^ p.toReal * (b - a) := by
              rw [← Finset.mul_sum, sum_dyadicStep]
      rw [dist_eq_norm]
      have hnorm_le := Real.rpow_le_rpow
        (Real.rpow_nonneg (norm_nonneg _) _) hrpow_le (by positivity : 0 ≤ 1 / p.toReal)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg hη_pos.le _) hba_pos.le,
        ← Real.rpow_mul hη_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hnorm_le
      have hη_eq : η * (b - a) ^ (1 / p.toReal) = ε / 3 :=
        div_mul_cancel₀ (ε / 3) hba_rpow_pos.ne'
      linarith
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    calc
      dist (dyadicSamplePowerMean p hptop hab_lt.le u m)
          (dyadicSamplePowerMean p hptop hab_lt.le u n)
        ≤ dist (dyadicSamplePowerMean p hptop hab_lt.le u m)
            (dyadicSamplePowerMean p hptop hab_lt.le u M) +
          dist (dyadicSamplePowerMean p hptop hab_lt.le u M)
            (dyadicSamplePowerMean p hptop hab_lt.le u n) := dist_triangle _ _ _
      _ = dist (dyadicSamplePowerMean p hptop hab_lt.le u m)
            (dyadicSamplePowerMean p hptop hab_lt.le u M) +
          dist (dyadicSamplePowerMean p hptop hab_lt.le u n)
            (dyadicSamplePowerMean p hptop hab_lt.le u M) := by
            rw [dist_comm _ (dyadicSamplePowerMean p hptop hab_lt.le u n)]
      _ < ε / 2 + ε / 2 := add_lt_add (hclose m hm) (hclose n hn)
      _ = ε := add_halves ε

/-- For $1 < p < \infty$ and a continuous curve $u : \mathbb{R} \to L^p(\Omega, \mu; \mathbb{R})$
on $[a, b]$, the vector $L^p$ power-mean
$\left(\int_a^b |u(t)|^p \, dt\right)^{1/p} \in L^p(\Omega, \mu; \mathbb{R})$, constructed as the
limit of dyadic Riemann-partition approximations without assuming $\sigma$-finiteness of $\mu$. -/
def lpTimePowerMean (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b)) :
    Lp ℝ p μ :=
  (cauchySeq_tendsto_of_complete
    (cauchySeq_dyadicSamplePowerMean p hp1 hptop hab u hu)).choose

private lemma tendsto_dyadicSamplePowerMean (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ)
    (hu : ContinuousOn u (Set.Icc a b)) :
    Tendsto (dyadicSamplePowerMean p hptop hab u) atTop
      (𝓝 (lpTimePowerMean p hp1 hptop hab u hu)) :=
  (cauchySeq_tendsto_of_complete
    (cauchySeq_dyadicSamplePowerMean p hp1 hptop hab u hu)).choose_spec

/-- The vector $L^p$ power-mean of any continuous curve on $[a, b]$ belongs to the positive cone
of $L^p(\Omega, \mu; \mathbb{R})$. -/
theorem lpTimePowerMean_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b)) :
    0 ≤ lpTimePowerMean p hp1 hptop hab u hu :=
  ge_of_tendsto' (tendsto_dyadicSamplePowerMean p hp1 hptop hab u hu) fun m ↦
    lpFinitePowerMean_nonneg (zero_lt_one.trans_le Fact.out).ne' hptop _ (dyadicStep_nonneg hab m)

/-- The $p$-th power of the $L^p(\Omega, \mu)$-norm of `lpTimePowerMean` equals the time integral
$\int_{(a, b]} \|u(t)\|_p^p \, dt$. -/
theorem norm_lpTimePowerMean_rpow (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b)) :
    ‖lpTimePowerMean p hp1 hptop hab u hu‖ ^ p.toReal =
      ∫ t in Set.Ioc a b, ‖u t‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := toReal_pos_of_one_lt hp1 hptop
  have htend_norm : Tendsto (fun m ↦ ‖dyadicSamplePowerMean p hptop hab u m‖ ^ p.toReal)
      atTop (𝓝 (‖lpTimePowerMean p hp1 hptop hab u hu‖ ^ p.toReal)) :=
    (tendsto_dyadicSamplePowerMean p hp1 hptop hab u hu).norm.rpow_const (Or.inr hp_pos.le)
  have hnorm_eq : (fun m ↦ ‖dyadicSamplePowerMean p hptop hab u m‖ ^ p.toReal) =
      fun m ↦ ∑ k : Fin (2 ^ m), ‖u (dyadicPt a b m k.1)‖ ^ p.toReal * dyadicStep a b m := by
    ext m
    exact norm_lpFinitePowerMean_rpow hp0 hptop _ (dyadicStep_nonneg hab m)
  rw [hnorm_eq] at htend_norm
  have hcont_norm : ContinuousOn (fun t ↦ ‖u t‖ ^ p.toReal) (Set.Icc a b) :=
    hu.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le
  exact tendsto_nhds_unique htend_norm (tendsto_dyadic_riemann_sum hab hcont_norm)

/-- Interval-integral form of `norm_lpTimePowerMean_rpow`:
$\|\mathrm{lpTimePowerMean}\|^p = \int_a^b \|u(t)\|^p \, dt$. -/
theorem norm_lpTimePowerMean_rpow_intervalIntegral (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ)
    (hu : ContinuousOn u (Set.Icc a b)) :
    ‖lpTimePowerMean p hp1 hptop hab u hu‖ ^ p.toReal =
      ∫ t in a..b, ‖u t‖ ^ p.toReal := by
  rw [norm_lpTimePowerMean_rpow p hp1 hptop hab u hu, intervalIntegral.integral_of_le hab]

end TimePowerMean

/-! ## Section 2: Local time-integration operator and vector Hölder inequality -/

section OrbitIntegral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For $1 \le p$, the Hölder conjugate exponent $p' = p.\mathrm{conjExponent}$ satisfies
$1 \le p'$, equipping $L^{p'}$ with its Banach space structure. -/
instance instFactOneLeConjExponent {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Fact (1 ≤ ENNReal.conjExponent p) :=
  ⟨conjExponent_one_le⟩

private lemma integrableOn_lp_conjExponent {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (h : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioc a b))) :
    IntegrableOn h (Set.Ioc a b) volume := by
  have hq : 1 ≤ ENNReal.conjExponent p := conjExponent_one_le
  exact memLp_one_iff_integrable.1 ((Lp.memLp h).mono_exponent hq)

private lemma integrableOn_smul_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (u : ℝ → E) (hu : ContinuousOn u (Set.Icc a b))
    (h : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioc a b))) :
    IntegrableOn (fun t ↦ h t • u t) (Set.Ioc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioc a b)) :=
    (hu.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), ‖u t‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)
  exact (integrableOn_lp_conjExponent h).smul_bdd C hmeas hbound

private lemma scalar_holder_on_set {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {s : Set ℝ} (hvol : volume s ≠ ⊤) {g : ℝ → ℝ}
    (hg : MemLp g (ENNReal.conjExponent p) (volume.restrict s)) :
    |∫ t in s, g t| ≤
      volume.real s ^ (1 / p.toReal) *
        (∫ t in s, |g t| ^ (ENNReal.conjExponent p).toReal) ^
          (1 / (ENNReal.conjExponent p).toReal) := by
  let q := ENNReal.conjExponent p
  have hq0 : q ≠ 0 := (zero_lt_one.trans (conjExponent_one_lt hptop)).ne'
  have hqtop : q ≠ ⊤ := conjExponent_ne_top hp1
  have hpq : p.toReal.HolderConjugate q.toReal := holderConjugate_toReal hp1 hptop
  let _ : Fact (volume s < ⊤) := ⟨hvol.lt_top⟩
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal p.toReal) (volume.restrict s) :=
    memLp_const (1 : ℝ)
  have hg_mem : MemLp g (ENNReal.ofReal q.toReal) (volume.restrict s) := by
    rwa [ENNReal.ofReal_toReal hqtop]
  calc
    |∫ t in s, g t|
      ≤ ∫ t in s, |g t| := abs_integral_le_integral_abs
    _ = ∫ t in s, ‖(1 : ℝ)‖ * ‖g t‖ := by simp [Real.norm_eq_abs]
    _ ≤ (∫ _t in s, ‖(1 : ℝ)‖ ^ p.toReal) ^ (1 / p.toReal) *
          (∫ t in s, ‖g t‖ ^ q.toReal) ^ (1 / q.toReal) :=
        integral_mul_norm_le_Lp_mul_Lq hpq h1_mem hg_mem
    _ = volume.real s ^ (1 / p.toReal) *
          (∫ t in s, |g t| ^ q.toReal) ^ (1 / q.toReal) := by
        simp [Measure.real, Real.norm_eq_abs]

private lemma dyadic_step_orbit_integral_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (m : ℕ)
    (h : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioc a b))) :
    |∑ k : Fin (2 ^ m), (∫ t in dyadicCell a b m k.1, h t) • u (dyadicPt a b m k.1)| ≤
      ‖h‖ • dyadicSamplePowerMean p hptop hab u m := by
  let q := ENNReal.conjExponent p
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans (conjExponent_one_lt hptop)).ne'
  have hqtop : q ≠ ⊤ := conjExponent_ne_top hp1
  have hpq : p.toReal.HolderConjugate q.toReal := holderConjugate_toReal hp1 hptop
  have hp_pos : 0 < p.toReal := toReal_pos_of_one_lt hp1 hptop
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  set c : Fin (2 ^ m) → ℝ := fun k ↦ ∫ t in dyadicCell a b m k.1, h t
  set I_k : Fin (2 ^ m) → ℝ := fun k ↦ ∫ t in dyadicCell a b m k.1, |h t| ^ q.toReal
  have hI_nonneg : ∀ k, 0 ≤ I_k k := fun k ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_le : ∀ k : Fin (2 ^ m),
      |c k| ≤ dyadicStep a b m ^ (1 / p.toReal) * I_k k ^ (1 / q.toReal) := by
    intro k
    have hsub := dyadicCell_subset_Ioc hab m k
    have hg_mem : MemLp h q (volume.restrict (dyadicCell a b m k.1)) := by
      rw [← Measure.restrict_restrict_of_subset hsub]
      exact (Lp.memLp h).restrict (dyadicCell a b m k.1)
    simpa only [c, I_k, volume_real_dyadicCell hab m k.1] using
      scalar_holder_on_set hp1 hptop (volume_dyadicCell_ne_top a b m k.1) hg_mem
  have hsum_Ik : ∑ k : Fin (2 ^ m), I_k k = ‖h‖ ^ q.toReal := by
    have hint_rpow : IntegrableOn (fun t ↦ ‖h t‖ ^ q.toReal) (Set.Ioc a b) volume :=
      (Lp.memLp h).integrable_norm_rpow hq0 hqtop
    rw [lp_norm_rpow_eq_integral hq0 hqtop h,
      setIntegral_Ioc_eq_sum_dyadicCell hab m hint_rpow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [I_k, Real.norm_eq_abs]
  rw [← Lp.coeFn_le]
  have hae_smul : ∀ᵐ ω ∂μ, ∀ k : Fin (2 ^ m),
      (c k • u (dyadicPt a b m k.1)) ω = c k * u (dyadicPt a b m k.1) ω := by
    rw [eventually_all]
    intro k
    exact Lp.coeFn_smul (c k) (u (dyadicPt a b m k.1))
  filter_upwards [Lp.coeFn_abs (∑ k : Fin (2 ^ m), c k • u (dyadicPt a b m k.1)),
    Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin (2 ^ m)))
      (fun k ↦ c k • u (dyadicPt a b m k.1)),
    hae_smul,
    Lp.coeFn_smul ‖h‖ (dyadicSamplePowerMean p hptop hab u m),
    coeFn_lpFinitePowerMean hp0 hptop
      (fun k : Fin (2 ^ m) ↦ u (dyadicPt a b m k.1)) (dyadicStep_nonneg hab m)]
    with ω habs hsum hsmul hrhs hGm
  rw [habs, hsum, hrhs, Pi.smul_apply, smul_eq_mul]
  rw [dyadicSamplePowerMean]
  rw [hGm]
  have hsum_eq : (∑ k : Fin (2 ^ m), (c k • u (dyadicPt a b m k.1)) ω) =
      ∑ k : Fin (2 ^ m), c k * u (dyadicPt a b m k.1) ω :=
    Finset.sum_congr rfl fun k _ ↦ hsmul k
  rw [hsum_eq]
  calc
    |∑ k : Fin (2 ^ m), c k * u (dyadicPt a b m k.1) ω|
      ≤ ∑ k : Fin (2 ^ m), |c k * u (dyadicPt a b m k.1) ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (2 ^ m), |c k| * |u (dyadicPt a b m k.1) ω| := by
        refine Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ k : Fin (2 ^ m),
          I_k k ^ (1 / q.toReal) *
            (|u (dyadicPt a b m k.1) ω| * dyadicStep a b m ^ (1 / p.toReal)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc
          |c k| * |u (dyadicPt a b m k.1) ω|
            ≤ (dyadicStep a b m ^ (1 / p.toReal) * I_k k ^ (1 / q.toReal)) *
                |u (dyadicPt a b m k.1) ω| :=
              mul_le_mul_of_nonneg_right (hc_le k) (abs_nonneg _)
          _ = I_k k ^ (1 / q.toReal) *
                (|u (dyadicPt a b m k.1) ω| * dyadicStep a b m ^ (1 / p.toReal)) := by ring
    _ ≤ (∑ k : Fin (2 ^ m), (I_k k ^ (1 / q.toReal)) ^ q.toReal) ^ (1 / q.toReal) *
          (∑ k : Fin (2 ^ m),
            (|u (dyadicPt a b m k.1) ω| *
              dyadicStep a b m ^ (1 / p.toReal)) ^ p.toReal) ^ (1 / p.toReal) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin (2 ^ m))) hpq.symm
          (fun k _ ↦ Real.rpow_nonneg (hI_nonneg k) _)
          (fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (dyadicStep_nonneg hab m) _))
    _ = ‖h‖ * finitePowerMeanFun p (fun k : Fin (2 ^ m) ↦ u (dyadicPt a b m k.1))
          (dyadicStep a b m) ω := by
        congr 1
        · have h1 : ∀ k : Fin (2 ^ m), (I_k k ^ (1 / q.toReal)) ^ q.toReal = I_k k := fun k ↦ by
            rw [← Real.rpow_mul (hI_nonneg k), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          simp_rw [h1, hsum_Ik]
          rw [← Real.rpow_mul (norm_nonneg h), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        · unfold finitePowerMeanFun
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (dyadicStep_nonneg hab m) _),
            ← Real.rpow_mul (dyadicStep_nonneg hab m), one_div_mul_cancel hp_pos.ne',
            Real.rpow_one]

private lemma tendsto_dyadic_step_orbit_integral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b))
    (h : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioc a b))) :
    Tendsto (fun m : ℕ ↦
      ∑ k : Fin (2 ^ m), (∫ t in dyadicCell a b m k.1, h t) • u (dyadicPt a b m k.1))
      atTop (𝓝 (∫ t in Set.Ioc a b, h t • u t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨0, fun m _ ↦ ?_⟩
    have hcell : ∀ k : Fin (2 ^ m), dyadicCell a a m k.1 = ∅ := by
      intro k
      simp [dyadicCell, dyadicPt, dyadicStep]
    simp [hcell, hε]
  · have hint_h : IntegrableOn h (Set.Ioc a b) volume := integrableOn_lp_conjExponent h
    have hint_hu : IntegrableOn (fun t ↦ h t • u t) (Set.Ioc a b) volume :=
      integrableOn_smul_orbit u hu h
    set L := ∫ t in Set.Ioc a b, |h t|
    have hL_nonneg : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
    set η := ε / (2 * (L + 1))
    have hη_pos : 0 < η := div_pos hε (by linarith)
    have huc : UniformContinuousOn u (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hu
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη_pos
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_dyadicStep_zero a b) δ hδ_pos
    refine ⟨M, fun m hm ↦ ?_⟩
    have hm_step : dyadicStep a b m < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (dyadicStep_nonneg hab_lt.le m)] using hM m hm
    rw [dist_eq_norm, setIntegral_Ioc_eq_sum_dyadicCell hab_lt.le m hint_hu]
    have hsmul_int : ∀ k : Fin (2 ^ m),
        (∫ t in dyadicCell a b m k.1, h t) • u (dyadicPt a b m k.1) =
          ∫ t in dyadicCell a b m k.1, h t • u (dyadicPt a b m k.1) := by
      intro k
      rw [integral_smul_const]
    simp_rw [hsmul_int, ← Finset.sum_sub_distrib]
    calc
      ‖∑ k : Fin (2 ^ m),
          ((∫ t in dyadicCell a b m k.1, h t • u (dyadicPt a b m k.1)) -
            ∫ t in dyadicCell a b m k.1, h t • u t)‖
        ≤ ∑ k : Fin (2 ^ m),
            ‖(∫ t in dyadicCell a b m k.1, h t • u (dyadicPt a b m k.1)) -
              ∫ t in dyadicCell a b m k.1, h t • u t‖ := norm_sum_le _ _
      _ = ∑ k : Fin (2 ^ m),
            ‖∫ t in dyadicCell a b m k.1, h t • (u (dyadicPt a b m k.1) - u t)‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsub := dyadicCell_subset_Ioc hab_lt.le m k
          rw [← integral_sub ((hint_h.mono_set hsub).smul_const _) (hint_hu.mono_set hsub)]
          congr 2
          ext t
          rw [smul_sub]
      _ ≤ ∑ k : Fin (2 ^ m), ∫ t in dyadicCell a b m k.1, η * |h t| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hsub := dyadicCell_subset_Ioc hab_lt.le m k
          refine norm_integral_le_of_norm_le ((hint_h.mono_set hsub).norm.const_mul η) ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun t ht ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hk_mem : dyadicPt a b m k.1 ∈ Set.Icc a b := dyadicPt_mem_Icc hab_lt.le m k.2.le
          have ht_mem : t ∈ Set.Icc a b := dyadicCell_subset_Icc hab_lt.le m k ht
          have hdist : dist (dyadicPt a b m k.1) t < δ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht.1)]
            have hle : t - dyadicPt a b m k.1 ≤ dyadicStep a b m := by
              have := ht.2
              linarith [dyadicPt_sub_self a b m k.1]
            exact hle.trans_lt hm_step
          simpa [dist_eq_norm] using (hδ _ hk_mem _ ht_mem hdist).le
      _ = η * L := by
          have hint_abs : IntegrableOn (fun t ↦ η * |h t|) (Set.Ioc a b) volume := by
            change Integrable (fun t ↦ η * |h t|) (volume.restrict (Set.Ioc a b))
            simpa only [Real.norm_eq_abs] using hint_h.norm.const_mul η
          rw [← setIntegral_Ioc_eq_sum_dyadicCell hab_lt.le m hint_abs, integral_const_mul]
      _ ≤ η * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      _ = ε / 2 := by
          have hL1 : L + 1 ≠ 0 := by linarith
          dsimp [η]
          field_simp [hL1]
      _ < ε := half_lt_self hε

private lemma abs_orbit_integral_le_aux (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b))
    (h : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioc a b))) :
    |∫ t in Set.Ioc a b, h t • u t| ≤ ‖h‖ • lpTimePowerMean p hp1 hptop hab u hu := by
  have htend_lhs : Tendsto (fun m : ℕ ↦
      |∑ k : Fin (2 ^ m), (∫ t in dyadicCell a b m k.1, h t) • u (dyadicPt a b m k.1)|)
      atTop (𝓝 |∫ t in Set.Ioc a b, h t • u t|) := by
    have hcont_abs : Continuous (fun x : Lp ℝ p μ ↦ |x|) :=
      continuous_sup.comp (continuous_id.prodMk continuous_neg)
    exact (hcont_abs.tendsto _).comp (tendsto_dyadic_step_orbit_integral hab u hu h)
  have htend_rhs : Tendsto (fun m : ℕ ↦ ‖h‖ • dyadicSamplePowerMean p hptop hab u m)
      atTop (𝓝 (‖h‖ • lpTimePowerMean p hp1 hptop hab u hu)) :=
    (tendsto_dyadicSamplePowerMean p hp1 hptop hab u hu).const_smul ‖h‖
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs fun m ↦
    dyadic_step_orbit_integral_bound hp1 hptop hab u m h

/-- The bounded real linear orbit integration operator
$J : L^{p'}((a, b]; \mathbb{R}) \to L^p(\Omega, \mu; \mathbb{R})$ given by
$Jh = \int_{I_{a,b}} h(t) u(t) \, dt$ for a continuous curve $u$ on $[a, b]$. -/
def lpOrbitIntegralCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b)) :
    Lp ℝ (ENNReal.conjExponent p) (MeasureTheory.volume.restrict (Set.Ioc a b)) →L[ℝ]
      Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ t in Set.Ioc a b, h t • u t
      map_add' := fun h₁ h₂ ↦ by
        have hcongr : (fun t ↦ (h₁ + h₂) t • u t) =ᵐ[volume.restrict (Set.Ioc a b)]
            fun t ↦ h₁ t • u t + h₂ t • u t := by
          filter_upwards [Lp.coeFn_add h₁ h₂] with t ht
          rw [ht, Pi.add_apply, add_smul]
        rw [integral_congr_ae hcongr,
          integral_add (integrableOn_smul_orbit u hu h₁) (integrableOn_smul_orbit u hu h₂)]
      map_smul' := fun c h ↦ by
        have hcongr : (fun t ↦ (c • h) t • u t) =ᵐ[volume.restrict (Set.Ioc a b)]
            fun t ↦ c • (h t • u t) := by
          filter_upwards [Lp.coeFn_smul c h] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [RingHom.id_apply, integral_congr_ae hcongr, integral_smul] }
    ‖lpTimePowerMean p hp1 hptop hab u hu‖
    (fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have habs := abs_orbit_integral_le_aux p hp1 hptop hab u hu h
      have hsolid : ‖∫ t in Set.Ioc a b, h t • u t‖ ≤
          ‖‖h‖ • lpTimePowerMean p hp1 hptop hab u hu‖ := by
        apply HasSolidNorm.solid
        exact habs.trans (le_abs_self _)
      simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg h), mul_comm ‖h‖] using hsolid)

@[simp]
theorem lpOrbitIntegralCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b))
    (h : Lp ℝ (ENNReal.conjExponent p) (MeasureTheory.volume.restrict (Set.Ioc a b))) :
    lpOrbitIntegralCLM p hp1 hptop hab u hu h = ∫ t in Set.Ioc a b, h t • u t := by
  rfl

/-- Vector Hölder inequality for the orbit integration operator:
$|Jh| \le \|h\|_{p'} F$ in $L^p(\Omega, \mu; \mathbb{R})$, where $F$ is `lpTimePowerMean`. -/
theorem abs_lpOrbitIntegralCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b))
    (h : Lp ℝ (ENNReal.conjExponent p) (MeasureTheory.volume.restrict (Set.Ioc a b))) :
    |lpOrbitIntegralCLM p hp1 hptop hab u hu h| ≤
      ‖h‖ • lpTimePowerMean p hp1 hptop hab u hu :=
  abs_orbit_integral_le_aux p hp1 hptop hab u hu h

end OrbitIntegral

/-! ## Section 3: Vogt's lattice supremum lemma and norm-integral estimate -/

section VogtLemma

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma exists_nonneg_rat_approx {x : ℝ} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) ≤ x ∧ x - ε ≤ (r : ℝ) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact ⟨0, le_rfl, by norm_num, by norm_num; linarith⟩
  · obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (max_lt (sub_lt_self x hε) hx_pos)
    have hr0 : (0 : ℝ) < (r : ℝ) := (le_max_right _ _).trans_lt hr_lo
    exact ⟨r, Rat.cast_nonneg.1 hr0.le, hr_hi.le, (le_max_left _ _).trans hr_lo.le⟩

private lemma finite_power_mean_le_of_forall_rat {p q : ℝ} (hpq : p.HolderConjugate q)
    {N : ℕ} {δ H : ℝ} (hδ : 0 < δ) (v : Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (h_rat : ∀ c : Fin N → ℚ, (∀ k, 0 ≤ c k) →
      (∑ k : Fin N, ((c k : ℝ) ^ q) * δ ≤ 1) →
      ∑ k : Fin N, (c k : ℝ) * δ * v k ≤ H) :
    (∑ k : Fin N, v k ^ p * δ) ^ (1 / p) ≤ H := by
  have hp1 : 1 < p := hpq.lt
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_sub_pos : 0 < p - 1 := sub_pos.2 hp1
  have hH0 : 0 ≤ H := by
    have := h_rat (fun _ ↦ 0) (fun _ ↦ le_rfl)
      (by simp [Real.zero_rpow hq_pos.ne'])
    simpa using this
  set A := ∑ k : Fin N, v k ^ p * δ
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hv k) _) hδ.le
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (by positivity)]
    exact hH0
  · set S := A ^ (1 / p)
    have hS_pos : 0 < S := Real.rpow_pos_of_pos hA_pos _
    have hSp : S ^ p = A := by
      dsimp [S]
      rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    set d : Fin N → ℝ := fun k ↦ S ^ (1 - p) * v k ^ (p - 1)
    have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦
      mul_nonneg (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg (hv k) _)
    have hd_unit : ∑ k : Fin N, d k ^ q * δ = 1 := by
      have hterm : ∀ k : Fin N, d k ^ q * δ = S ^ (-p) * (v k ^ p * δ) := by
        intro k
        dsimp [d]
        rw [Real.mul_rpow (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg (hv k) _),
          ← Real.rpow_mul hS_pos.le, ← Real.rpow_mul (hv k)]
        have hexp1 : (1 - p) * q = -p := by linear_combination -hpq.sub_one_mul_conj
        have hexp2 : (p - 1) * q = p := hpq.sub_one_mul_conj
        rw [hexp1, hexp2, mul_assoc]
      have hsum_eq : ∑ k : Fin N, d k ^ q * δ = S ^ (-p) * A := by
        dsimp [A]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
      rw [hsum_eq, ← hSp, Real.rpow_neg hS_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hS_pos _).ne']
    have hd_pair : ∑ k : Fin N, d k * δ * v k = S := by
      have hterm : ∀ k : Fin N, d k * δ * v k = S ^ (1 - p) * (v k ^ p * δ) := by
        intro k
        dsimp [d]
        have hvp : v k ^ (p - 1) * v k = v k ^ p := by
          rcases (hv k).eq_or_lt with hvk0 | hvk_pos
          · rw [← hvk0, Real.zero_rpow hp_sub_pos.ne', zero_mul, Real.zero_rpow hp_pos.ne']
          · have h1 := Real.rpow_add hvk_pos (p - 1) 1
            rw [sub_add_cancel, Real.rpow_one] at h1
            exact h1.symm
        calc
          S ^ (1 - p) * v k ^ (p - 1) * δ * v k
            = S ^ (1 - p) * ((v k ^ (p - 1) * v k) * δ) := by ring
          _ = S ^ (1 - p) * (v k ^ p * δ) := by rw [hvp]
      have hsum_eq : ∑ k : Fin N, d k * δ * v k = S ^ (1 - p) * A := by
        dsimp [A]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
      rw [hsum_eq, ← hSp, ← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
    by_contra! hgt
    set ε := S - H
    have hε_pos : 0 < ε := sub_pos.2 hgt
    set V := (∑ k : Fin N, v k) + 1
    have hV_pos : 0 < V := by
      have : 0 ≤ ∑ k : Fin N, v k := Finset.sum_nonneg fun k _ ↦ hv k
      linarith
    set η := ε / (2 * δ * V)
    have hη_pos : 0 < η := div_pos hε_pos (by positivity)
    choose c hc0 hc_le hc_low using fun k : Fin N ↦ exists_nonneg_rat_approx (hd_nonneg k) hη_pos
    have hc_norm : ∑ k : Fin N, (c k : ℝ) ^ q * δ ≤ 1 := by
      rw [← hd_unit]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Rat.cast_nonneg.2 (hc0 k)) (hc_le k) hq_pos.le) hδ.le
    have hc_est := h_rat c hc0 hc_norm
    have hdiff : S - ∑ k : Fin N, (c k : ℝ) * δ * v k ≤ η * δ * ∑ k : Fin N, v k := by
      rw [← hd_pair, ← Finset.sum_sub_distrib]
      calc
        ∑ k : Fin N, (d k * δ * v k - (c k : ℝ) * δ * v k)
          = ∑ k : Fin N, (d k - (c k : ℝ)) * (δ * v k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ k : Fin N, η * (δ * v k) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ.le (hv k))
            linarith [hc_low k]
        _ = η * δ * ∑ k : Fin N, v k := by
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum]
    have hstrict : η * δ * ∑ k : Fin N, v k < ε := by
      calc
        η * δ * ∑ k : Fin N, v k
          ≤ η * δ * V := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hη_pos.le hδ.le)
            dsimp [V]
            linarith
        _ = ε / 2 := by
            dsimp [η]
            have hδ0 : δ ≠ 0 := hδ.ne'
            have hV0 : V ≠ 0 := hV_pos.ne'
            field_simp [hδ0, hV0]
        _ < ε := half_lt_self hε_pos
    linarith

private def dyadicCellStepLp (q : ℝ≥0∞) (a b : ℝ) (m : ℕ) (c : Fin (2 ^ m) → ℚ) :
    Lp ℝ q (volume.restrict (Set.Ioc a b)) :=
  ∑ k : Fin (2 ^ m),
    (c k : ℝ) • indicatorConstLp q measurableSet_Ioc
      (by
        rw [Measure.restrict_apply measurableSet_Ioc]
        exact ((measure_mono Set.inter_subset_left).trans_lt
          (volume_dyadicCell_ne_top a b m k.1).lt_top).ne)
      (1 : ℝ)

private lemma coeFn_dyadicCellStepLp {q : ℝ≥0∞} {a b : ℝ} (m : ℕ)
    (c : Fin (2 ^ m) → ℚ) :
    ⇑(dyadicCellStepLp q a b m c) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun t ↦ ∑ k : Fin (2 ^ m), (dyadicCell a b m k.1).indicator (fun _ ↦ (c k : ℝ)) t := by
  let μ₀ := volume.restrict (Set.Ioc a b)
  let term : Fin (2 ^ m) → Lp ℝ q μ₀ := fun k ↦
    (c k : ℝ) • indicatorConstLp (μ := μ₀) q measurableSet_Ioc
      (by
        rw [Measure.restrict_apply measurableSet_Ioc]
        exact ((measure_mono Set.inter_subset_left).trans_lt
          (volume_dyadicCell_ne_top a b m k.1).lt_top).ne)
      (1 : ℝ)
  have hterm : ∀ k : Fin (2 ^ m),
      ⇑(term k) =ᵐ[μ₀] (dyadicCell a b m k.1).indicator (fun _ ↦ (c k : ℝ)) := by
    intro k
    have hind_ae :
        ⇑(indicatorConstLp (μ := μ₀) q measurableSet_Ioc
          (by
            rw [Measure.restrict_apply measurableSet_Ioc]
            exact ((measure_mono Set.inter_subset_left).trans_lt
              (volume_dyadicCell_ne_top a b m k.1).lt_top).ne) (1 : ℝ)) =ᵐ[μ₀]
          (dyadicCell a b m k.1).indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul (c k : ℝ)
        (indicatorConstLp (μ := μ₀) q measurableSet_Ioc _ (1 : ℝ)),
      hind_ae] with t hsmul hind
    rw [hsmul, Pi.smul_apply, hind, smul_eq_mul]
    by_cases ht : t ∈ dyadicCell a b m k.1 <;> simp [ht]
  have hall : ∀ᵐ t ∂μ₀, ∀ k : Fin (2 ^ m),
      term k t = (dyadicCell a b m k.1).indicator (fun _ ↦ (c k : ℝ)) t := by
    rw [eventually_all]
    exact hterm
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin (2 ^ m))) term, hall]
    with t hsum hk
  rw [dyadicCellStepLp, hsum]
  exact Finset.sum_congr rfl fun k _ ↦ hk k

private lemma dyadicCellStepLp_nonneg {q : ℝ≥0∞} {a b : ℝ} (m : ℕ)
    {c : Fin (2 ^ m) → ℚ} (hc : ∀ k, 0 ≤ c k) :
    0 ≤ dyadicCellStepLp q a b m c := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_dyadicCellStepLp m c] with t ht
  rw [ht]
  refine Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ ?_) t
  exact Rat.cast_nonneg.2 (hc k)

private lemma norm_dyadicCellStepLp_le_one {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (m : ℕ) {c : Fin (2 ^ m) → ℚ} (hc : ∀ k, 0 ≤ c k)
    (hsum : ∑ k : Fin (2 ^ m), (c k : ℝ) ^ q.toReal * dyadicStep a b m ≤ 1) :
    ‖dyadicCellStepLp q a b m c‖ ≤ 1 := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  set h_c := dyadicCellStepLp q a b m c
  have hrpow_le : ‖h_c‖ ^ q.toReal ≤ 1 := by
    rw [lp_norm_rpow_eq_integral hq0 hqtop, setIntegral_Ioc_eq_sum_dyadicCell hab m
      ((Lp.memLp h_c).integrable_norm_rpow hq0 hqtop)]
    have hcell_eq : ∀ k : Fin (2 ^ m),
        ∫ t in dyadicCell a b m k.1, ‖h_c t‖ ^ q.toReal =
          (c k : ℝ) ^ q.toReal * dyadicStep a b m := by
      intro k
      have hsub := dyadicCell_subset_Ioc hab m k
      have hae_cell : ∀ᵐ t ∂volume.restrict (dyadicCell a b m k.1),
          ‖h_c t‖ ^ q.toReal = (c k : ℝ) ^ q.toReal := by
        have hcoe : ∀ᵐ t ∂volume.restrict (dyadicCell a b m k.1),
            h_c t =
              ∑ j : Fin (2 ^ m),
                (dyadicCell a b m j.1).indicator (fun _ ↦ (c j : ℝ)) t := by
          rw [← Measure.restrict_restrict_of_subset hsub]
          exact ae_restrict_of_ae (coeFn_dyadicCellStepLp m c)
        filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioc] with t ht htk
        rw [ht, Finset.sum_eq_single k]
        · rw [Set.indicator_of_mem htk, Real.norm_of_nonneg (Rat.cast_nonneg.2 (hc k))]
        · intro j _ hjk
          have hdisj := pairwiseDisjoint_dyadicCell hab m (Finset.mem_coe.2 (Finset.mem_univ k))
            (Finset.mem_coe.2 (Finset.mem_univ j)) hjk.symm
          have hnot : t ∉ dyadicCell a b m j.1 :=
            Set.disjoint_left.1 hdisj htk
          exact Set.indicator_of_notMem hnot _
        · intro hk_not
          exact False.elim (hk_not (Finset.mem_univ k))
      rw [integral_congr_ae hae_cell, setIntegral_const, volume_real_dyadicCell hab m k.1,
        smul_eq_mul, mul_comm]
    simp_rw [hcell_eq]
    exact hsum
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg h_c) q.toReal) hrpow_le
    (by positivity : 0 ≤ 1 / q.toReal)
  rw [← Real.rpow_mul (norm_nonneg h_c), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.one_rpow] at hle
  exact hle

private lemma lpOrbitIntegralCLM_dyadicCellStepLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ)
    (hu : ContinuousOn u (Set.Icc a b)) (m : ℕ) (c : Fin (2 ^ m) → ℚ) :
    lpOrbitIntegralCLM p hp1 hptop hab u hu
        (dyadicCellStepLp (ENNReal.conjExponent p) a b m c) =
      ∑ k : Fin (2 ^ m), (c k : ℝ) • ∫ t in dyadicCell a b m k.1, u t := by
  let h_c := dyadicCellStepLp (ENNReal.conjExponent p) a b m c
  rw [lpOrbitIntegralCLM_apply, setIntegral_Ioc_eq_sum_dyadicCell hab m
    (integrableOn_smul_orbit u hu h_c)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub := dyadicCell_subset_Ioc hab m k
  have hae_cell : ∀ᵐ t ∂volume.restrict (dyadicCell a b m k.1),
      h_c t • u t = (c k : ℝ) • u t := by
    have hcoe : ∀ᵐ t ∂volume.restrict (dyadicCell a b m k.1),
        h_c t = ∑ j : Fin (2 ^ m),
          (dyadicCell a b m j.1).indicator (fun _ ↦ (c j : ℝ)) t := by
      rw [← Measure.restrict_restrict_of_subset hsub]
      exact ae_restrict_of_ae (coeFn_dyadicCellStepLp m c)
    filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioc] with t ht htk
    rw [ht, Finset.sum_eq_single k]
    · rw [Set.indicator_of_mem htk]
    · intro j _ hjk
      have hdisj := pairwiseDisjoint_dyadicCell hab m (Finset.mem_coe.2 (Finset.mem_univ k))
        (Finset.mem_coe.2 (Finset.mem_univ j)) hjk.symm
      exact Set.indicator_of_notMem (Set.disjoint_left.1 hdisj htk) _
    · intro hk_not
      exact False.elim (hk_not (Finset.mem_univ k))
  rw [integral_congr_ae hae_cell, integral_smul]

/-- Vogt's lattice supremum representation on $L^p(\Omega, \mu; \mathbb{R})$: for $1 < p < \infty$
and any continuous positive curve $u : \mathbb{R} \to L^p(\Omega, \mu; \mathbb{R})$ on $[a, b]$,
the vector $L^p$ power-mean `lpTimePowerMean` is the least upper bound in
$L^p(\Omega, \mu; \mathbb{R})$ of the orbit integrals $Jh = \int_{I_{a,b}} h(t) u(t) \, dt$ as $h$
ranges over the positive unit ball of $L^{p'}((a, b]; \mathbb{R})$. -/
theorem isLUB_lpOrbitIntegralCLM_unitBall (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b))
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 ≤ u t) :
    IsLUB {y : Lp ℝ p μ |
        ∃ h : Lp ℝ (ENNReal.conjExponent p) (MeasureTheory.volume.restrict (Set.Ioc a b)),
          0 ≤ h ∧ ‖h‖ ≤ 1 ∧ y = lpOrbitIntegralCLM p hp1 hptop hab u hu h}
      (lpTimePowerMean p hp1 hptop hab u hu) := by
  set F := lpTimePowerMean p hp1 hptop hab u hu
  have hF_nonneg : 0 ≤ F := lpTimePowerMean_nonneg p hp1 hptop hab u hu
  refine ⟨?_, ?_⟩
  · rintro y ⟨h, -, hh_norm, rfl⟩
    calc
      lpOrbitIntegralCLM p hp1 hptop hab u hu h
        ≤ |lpOrbitIntegralCLM p hp1 hptop hab u hu h| := le_abs_self _
      _ ≤ ‖h‖ • F := abs_lpOrbitIntegralCLM_le p hp1 hptop hab u hu h
      _ ≤ (1 : ℝ) • F := smul_le_smul_of_nonneg_right hh_norm hF_nonneg
      _ = F := one_smul ℝ F
  · intro H hH
    have hH_bound : ∀ h : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioc a b)),
        0 ≤ h → ‖h‖ ≤ 1 → lpOrbitIntegralCLM p hp1 hptop hab u hu h ≤ H :=
      fun h hh0 hh1 ↦ hH ⟨h, hh0, hh1, rfl⟩
    have h0_le_H : 0 ≤ H := by
      have hz := hH_bound 0 le_rfl (by simp)
      rwa [map_zero] at hz
    rcases hab.eq_or_lt with rfl | hab_lt
    · have hF0 : F = 0 := by
        have h0 : ‖F‖ ^ p.toReal = 0 := by
          rw [norm_lpTimePowerMean_rpow p hp1 hptop (le_refl a) u hu]
          simp
        have hn : ‖F‖ = 0 := by
          contrapose! h0
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
            p.toReal).ne'
        exact norm_eq_zero.1 hn
      simpa [hF0] using h0_le_H
    · let q := ENNReal.conjExponent p
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hq0 : q ≠ 0 := (zero_lt_one.trans (conjExponent_one_lt hptop)).ne'
      have hqtop : q ≠ ⊤ := conjExponent_ne_top hp1
      have hpq : p.toReal.HolderConjugate q.toReal := holderConjugate_toReal hp1 hptop
      have hp_pos : 0 < p.toReal := toReal_pos_of_one_lt hp1 hptop
      set uAvg : ∀ m : ℕ, Fin (2 ^ m) → Lp ℝ p μ := fun m k ↦
        (dyadicStep a b m)⁻¹ • ∫ t in dyadicCell a b m k.1, u t
      set Gbar : ℕ → Lp ℝ p μ := fun m ↦
        lpFinitePowerMean p hp0 hptop (uAvg m) (dyadicStep_nonneg hab_lt.le m)
      have huAvg_nonneg : ∀ (m : ℕ) (k : Fin (2 ^ m)), 0 ≤ uAvg m k := by
        intro m k
        have hstep_pos : 0 < dyadicStep a b m := dyadicStep_pos hab_lt m
        refine smul_nonneg (inv_nonneg.2 hstep_pos.le) ?_
        refine integral_nonneg_of_ae ?_
        change ∀ᵐ t ∂volume.restrict (dyadicCell a b m k.1), 0 ≤ u t
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun t ht ↦ hu_pos t (dyadicCell_subset_Icc hab_lt.le m k ht)
      have hGbar_le_H : ∀ m : ℕ, Gbar m ≤ H := by
        intro m
        have hstep_pos : 0 < dyadicStep a b m := dyadicStep_pos hab_lt m
        let Adm : Set (Fin (2 ^ m) → ℚ) :=
          {c | (∀ k, 0 ≤ c k) ∧ ∑ k : Fin (2 ^ m), (c k : ℝ) ^ q.toReal * dyadicStep a b m ≤ 1}
        have h_each_c : ∀ c : Adm,
            (∑ k : Fin (2 ^ m), ((c.1 k : ℝ) * dyadicStep a b m) • uAvg m k) ≤ H := by
          intro c
          have hhc0 : 0 ≤ dyadicCellStepLp q a b m c.1 :=
            dyadicCellStepLp_nonneg m c.2.1
          have hhc1 : ‖dyadicCellStepLp q a b m c.1‖ ≤ 1 :=
            norm_dyadicCellStepLp_le_one hq0 hqtop hab_lt.le m c.2.1 c.2.2
          have hle := hH_bound (dyadicCellStepLp q a b m c.1) hhc0 hhc1
          rw [lpOrbitIntegralCLM_dyadicCellStepLp p hp1 hptop hab_lt.le u hu m c.1] at hle
          refine (le_of_eq ?_).trans hle
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [uAvg]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hstep_pos.ne', mul_one]
        have hae_adm : ∀ᵐ ω ∂μ, ∀ c : Adm,
            ∑ k : Fin (2 ^ m), (c.1 k : ℝ) * dyadicStep a b m * uAvg m k ω ≤ H ω := by
          rw [eventually_countable_forall]
          intro c
          have hle_ae := (Lp.coeFn_le _ H).2 (h_each_c c)
          have hsmul_ae : ∀ᵐ ω ∂μ, ∀ k : Fin (2 ^ m),
              (((c.1 k : ℝ) * dyadicStep a b m) • uAvg m k) ω =
                (c.1 k : ℝ) * dyadicStep a b m * uAvg m k ω := by
            rw [eventually_all]
            intro k
            exact Lp.coeFn_smul ((c.1 k : ℝ) * dyadicStep a b m) (uAvg m k)
          filter_upwards [hle_ae,
            Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin (2 ^ m)))
              (fun k ↦ ((c.1 k : ℝ) * dyadicStep a b m) • uAvg m k),
            hsmul_ae] with ω hω hsum hsmul
          calc
            ∑ k : Fin (2 ^ m), (c.1 k : ℝ) * dyadicStep a b m * uAvg m k ω
              = ∑ k : Fin (2 ^ m), (((c.1 k : ℝ) * dyadicStep a b m) • uAvg m k) ω :=
                Finset.sum_congr rfl fun k _ ↦ (hsmul k).symm
            _ = (∑ k : Fin (2 ^ m), ((c.1 k : ℝ) * dyadicStep a b m) • uAvg m k) ω :=
                hsum.symm
            _ ≤ H ω := hω
        have hae_uAvg_nonneg : ∀ᵐ ω ∂μ, ∀ k : Fin (2 ^ m), 0 ≤ uAvg m k ω := by
          rw [eventually_all]
          intro k
          exact (Lp.coeFn_nonneg (uAvg m k)).2 (huAvg_nonneg m k)
        rw [← Lp.coeFn_le]
        filter_upwards [coeFn_lpFinitePowerMean hp0 hptop (uAvg m) (dyadicStep_nonneg hab_lt.le m),
          hae_adm, hae_uAvg_nonneg] with ω hGbar_ω hadm_ω hv_ω
        rw [hGbar_ω]
        have heq : finitePowerMeanFun p (uAvg m) (dyadicStep a b m) ω =
            (∑ k : Fin (2 ^ m), uAvg m k ω ^ p.toReal * dyadicStep a b m) ^ (1 / p.toReal) := by
          unfold finitePowerMeanFun
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_of_nonneg (hv_ω k)]
        rw [heq]
        exact finite_power_mean_le_of_forall_rat hpq hstep_pos (fun k ↦ uAvg m k ω) hv_ω
          (fun c hc0 hc1 ↦ hadm_ω ⟨c, hc0, hc1⟩)
      have htend_diff : Tendsto (fun m ↦ Gbar m - dyadicSamplePowerMean p hptop hab_lt.le u m)
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hba_pos : 0 < b - a := sub_pos.2 hab_lt
        have hba_rpow_pos : 0 < (b - a) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hba_pos _
        set η := (ε / 2) / (b - a) ^ (1 / p.toReal)
        have hη_pos : 0 < η := div_pos (half_pos hε) hba_rpow_pos
        have huc : UniformContinuousOn u (Set.Icc a b) :=
          isCompact_Icc.uniformContinuousOn_of_continuous hu
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη_pos
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_dyadicStep_zero a b) δ hδ_pos
        refine ⟨M, fun m hm ↦ ?_⟩
        have hm_step : dyadicStep a b m < δ := by
          simpa [Real.dist_eq, abs_of_nonneg (dyadicStep_nonneg hab_lt.le m)] using hM m hm
        have hstep_pos : 0 < dyadicStep a b m := dyadicStep_pos hab_lt m
        have hk_diff : ∀ k : Fin (2 ^ m),
            ‖uAvg m k - u (dyadicPt a b m k.1)‖ ≤ η := by
          intro k
          have hsub := dyadicCell_subset_Ioc hab_lt.le m k
          have hu_int : IntegrableOn u (dyadicCell a b m k.1) volume :=
            (hu.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set hsub
          have hconst_int : IntegrableOn (fun _ ↦ u (dyadicPt a b m k.1))
              (dyadicCell a b m k.1) volume :=
            integrableOn_const (volume_dyadicCell_ne_top a b m k.1)
          have hrepr : uAvg m k - u (dyadicPt a b m k.1) =
              (dyadicStep a b m)⁻¹ •
                ∫ t in dyadicCell a b m k.1, (u t - u (dyadicPt a b m k.1)) := by
            dsimp [uAvg]
            rw [integral_sub hu_int hconst_int, smul_sub, setIntegral_const,
              volume_real_dyadicCell hab_lt.le m k.1, smul_smul,
              inv_mul_cancel₀ hstep_pos.ne', one_smul]
          rw [hrepr, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hstep_pos.le)]
          have hbound : ∀ᵐ t ∂volume.restrict (dyadicCell a b m k.1),
              ‖u t - u (dyadicPt a b m k.1)‖ ≤ η := by
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine Eventually.of_forall fun t ht ↦ ?_
            have ht_mem : t ∈ Set.Icc a b := dyadicCell_subset_Icc hab_lt.le m k ht
            have hk_mem : dyadicPt a b m k.1 ∈ Set.Icc a b :=
              dyadicPt_mem_Icc hab_lt.le m k.2.le
            have hdist : dist t (dyadicPt a b m k.1) < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
              have hle : t - dyadicPt a b m k.1 ≤ dyadicStep a b m := by
                have := ht.2
                linarith [dyadicPt_sub_self a b m k.1]
              exact hle.trans_lt hm_step
            simpa [dist_eq_norm] using (hδ _ ht_mem _ hk_mem hdist).le
          calc
            (dyadicStep a b m)⁻¹ *
                ‖∫ t in dyadicCell a b m k.1, (u t - u (dyadicPt a b m k.1))‖
              ≤ (dyadicStep a b m)⁻¹ *
                  (η * (volume.restrict (dyadicCell a b m k.1)).real Set.univ) :=
                mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const hbound)
                  (inv_nonneg.2 hstep_pos.le)
            _ = η := by
                rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real,
                  volume_real_dyadicCell hab_lt.le m k.1, mul_comm η, ← mul_assoc,
                  inv_mul_cancel₀ hstep_pos.ne', one_mul]
        have hrpow_le : ‖Gbar m - dyadicSamplePowerMean p hptop hab_lt.le u m‖ ^ p.toReal ≤
            η ^ p.toReal * (b - a) := by
          refine (norm_lpFinitePowerMean_sub_rpow_le hptop (uAvg m)
            (fun k ↦ u (dyadicPt a b m k.1)) (dyadicStep_nonneg hab_lt.le m)).trans ?_
          calc
            ∑ k : Fin (2 ^ m),
                ‖uAvg m k - u (dyadicPt a b m k.1)‖ ^ p.toReal * dyadicStep a b m
              ≤ ∑ _k : Fin (2 ^ m), η ^ p.toReal * dyadicStep a b m := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (norm_nonneg _) (hk_diff k) hp_pos.le)
                  hstep_pos.le
            _ = η ^ p.toReal * (b - a) := by
                rw [← Finset.mul_sum, sum_dyadicStep]
        rw [dist_zero_right]
        have hnorm_le := Real.rpow_le_rpow
          (Real.rpow_nonneg (norm_nonneg _) _) hrpow_le (by positivity : 0 ≤ 1 / p.toReal)
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (Real.rpow_nonneg hη_pos.le _) hba_pos.le,
          ← Real.rpow_mul hη_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hnorm_le
        have hη_eq : η * (b - a) ^ (1 / p.toReal) = ε / 2 :=
          div_mul_cancel₀ (ε / 2) hba_rpow_pos.ne'
        linarith
      have htend_Gbar : Tendsto Gbar atTop (𝓝 F) := by
        simpa only [sub_add_cancel, zero_add] using
          htend_diff.add (tendsto_dyadicSamplePowerMean p hp1 hptop hab_lt.le u hu)
      exact le_of_tendsto' htend_Gbar hGbar_le_H

/-- Norm-integral consequence of Vogt's lemma: if $u(t) \ge 0$ on $[a, b]$ and every positive
unit-norm functional $h \in L^{p'}((a, b])$ satisfies $Jh \le H$ for some $H \in L^p(\Omega)_+$,
then $\int_{(a, b]} \|u(t)\|_p^p \, dt \le \|H\|_p^p$. -/
theorem integral_norm_rpow_le_of_forall_lpOrbitIntegral_le
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → Lp ℝ p μ) (hu : ContinuousOn u (Set.Icc a b))
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 ≤ u t)
    {H : Lp ℝ p μ}
    (hH_bound : ∀ h : Lp ℝ (ENNReal.conjExponent p) (MeasureTheory.volume.restrict (Set.Ioc a b)),
      0 ≤ h → ‖h‖ ≤ 1 → lpOrbitIntegralCLM p hp1 hptop hab u hu h ≤ H) :
    ∫ t in Set.Ioc a b, ‖u t‖ ^ p.toReal ≤ ‖H‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := toReal_pos_of_one_lt hp1 hptop
  set F := lpTimePowerMean p hp1 hptop hab u hu
  have hF_nonneg : 0 ≤ F := lpTimePowerMean_nonneg p hp1 hptop hab u hu
  have hF_le_H : F ≤ H :=
    (isLUB_lpOrbitIntegralCLM_unitBall p hp1 hptop hab u hu hu_pos).2 fun _ ⟨h, hh0, hh1, hy⟩ ↦
      hy ▸ hH_bound h hh0 hh1
  have hH_nonneg : 0 ≤ H := hF_nonneg.trans hF_le_H
  have hnorm_le : ‖F‖ ≤ ‖H‖ := by
    apply HasSolidNorm.solid
    rwa [abs_of_nonneg hF_nonneg, abs_of_nonneg hH_nonneg]
  rw [← norm_lpTimePowerMean_rpow p hp1 hptop hab u hu]
  exact Real.rpow_le_rpow (norm_nonneg F) hnorm_le hp_pos.le

end VogtLemma

end Papers.arxiv_2608_15038

end
