module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18271.Recurrence
public import Papers.arxiv_2609_18271.CyclotomicLocalRing
public import Papers.arxiv_2609_18271.QuarterRange
public import Papers.arxiv_2609_18271.EndpointAlgebraic
public import Papers.arxiv_2609_18271.QRecurrence
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.NumberTheory.MultipleZeta.KanekoZagierRing
public import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Papers.arxiv_2609_18271.ClassicalLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic and Analytic Root-of-Unity Limits and Main Theorems

Formalization of Section 1 (`thm:main`), Section 4.3 (`eq:q-half-reduction` and the sine estimate
with dominated convergence), and Section 5 (`prop:odd-weights`) of Henrik Bachmann,
*A $q$-recurrence for a finite Apéry limit* (`arXiv:2609.18271`), under standard Lean axioms.

## Main declarations

- `qFiniteLimitOddKZ`, `qFiniteLimitKZ`: the algebraic limit families
  $(\mathcal{E}_p^{(w)} \bmod (1 - q_p))_p$ and $(\mathcal{E}_p \bmod (1 - q_p))_p$ in
  `MultipleZeta.KanekoZagierRing`.
- `cyclotomicMod_qFiniteLimitOdd_eq`, `qFiniteLimitOdd_sub_mem_oneSubQ_ideal`,
  `cyclotomicMod_qFiniteLimit_eq`, `qFiniteLimit_sub_mem_oneSubQ_ideal`: pointwise congruences
  modulo $(1 - q_p)$ in $\mathcal{O}_p$ and $\mathbb{Z}/p\mathbb{Z}$.
- `qFiniteLimitOddKZ_eq`, `qFiniteLimitKZ_eq_bernoulliKZ`,
  `qFiniteLimitKZ_eq_aperyEndpointRatioKZ`: algebraic limit identities in $\mathcal{A}$.
- `norm_qInt_qRoot_eq_sin_div_sin`, `two_mul_div_pi_le_norm_qInt_qRoot`,
  `norm_qAltOddSum_term_le`: sine evaluation and lower bound $|[j]_{q_N}| \ge 2j/\pi$.
- `atTop_inf_odd_neBot`, `tendsto_qFiniteLimitOdd_atTop`, `tendsto_qFiniteLimitOdd`,
  `tendsto_qFiniteLimit`: analytic limits as odd $N \to \infty$ via dominated convergence.
- `proposition_odd_weights`, `main_theorem`: the combined general odd-weight proposition and
  main theorem of the paper.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

/-! ### Algebraic limits in $\mathcal{O}_p / (1 - q_p)$ and $\mathcal{A}$ -/

/-- The algebraic limit family $(\mathcal{E}_p^{(w)} \bmod (1 - q_p))_p$ in $\mathcal{A}$. -/
noncomputable def qFiniteLimitOddKZ (w : ℕ) : MultipleZeta.KanekoZagierRing :=
  MultipleZeta.mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    cyclotomicMod p.1 (qFiniteLimitOdd w p.1)

/-- Definitional equation for `qFiniteLimitOddKZ`. -/
theorem qFiniteLimitOddKZ_def (w : ℕ) :
    qFiniteLimitOddKZ w = MultipleZeta.mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      cyclotomicMod p.1 (qFiniteLimitOdd w p.1) := by rfl

/-- The weight-$3$ algebraic limit family $(\mathcal{E}_p \bmod (1 - q_p))_p$ in $\mathcal{A}$. -/
noncomputable def qFiniteLimitKZ : MultipleZeta.KanekoZagierRing := qFiniteLimitOddKZ 3

/-- Definitional equation for `qFiniteLimitKZ`. -/
theorem qFiniteLimitKZ_def : qFiniteLimitKZ = qFiniteLimitOddKZ 3 := by rfl

private lemma zmod_natCast_ne_zero {p : ℕ} [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt h0 hlt)

private lemma isPIntegral_oddWeightLimit {p w : ℕ} [Fact p.Prime]
    (hw : Odd w) (hw3 : 3 ≤ w) (hpw : w < p) :
    IsPIntegral p ((1 - (2 : ℚ) ^ (1 - (w : ℤ))) * (bernoulli (p - w) / (w : ℚ))) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpw2 : w + 2 ≤ p := by rcases hw with ⟨a, ha⟩; rcases hp_odd with ⟨b, hb⟩; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using zmod_natCast_ne_zero (p := p) 2 (by omega) (by omega)
  have h2int : IsPIntegral p (2 : ℚ) := by
    simpa only [Nat.cast_ofNat] using isPIntegral_natCast (p := p) 2
  have h1int : IsPIntegral p (1 : ℚ) := by
    simpa only [Nat.cast_one] using isPIntegral_natCast (p := p) 1
  have hpow_eq : (2 : ℚ) ^ (1 - (w : ℤ)) = ((2 : ℚ) ^ (w - 1))⁻¹ := by
    rw [show (1 - (w : ℤ)) = -((w - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have h2pow_int : IsPIntegral p ((2 : ℚ) ^ (1 - (w : ℤ))) := by
    rw [hpow_eq]
    refine isPIntegral_inv (isPIntegral_pow h2int (w - 1)) ?_
    rw [ratCast_zmod_pow h2int (w - 1), Rat.cast_ofNat]
    exact pow_ne_zero _ h2ne
  have hB : IsPIntegral p (bernoulli (p - w)) :=
    (isPIntegral_def p _).mpr (MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega))
  have hBw : IsPIntegral p (bernoulli (p - w) / (w : ℚ)) :=
    isPIntegral_div_natCast hB (Nat.not_dvd_of_pos_of_lt (by omega) hpw)
  exact isPIntegral_mul (isPIntegral_sub h1int h2pow_int) hBw

/-- For odd `w ≥ 3` and prime `p > w`, the rational value $(1 - 2^{1 - w}) B_{p - w} / w$
belongs to the cyclotomic local ring $\mathcal{O}_p$. -/
theorem oddWeightLimit_mem_cyclotomicLocalRing {p w : ℕ} [Fact p.Prime]
    (hw : Odd w) (hw3 : 3 ≤ w) (hpw : w < p) :
    (((1 - (2 : ℚ) ^ (1 - (w : ℤ))) * (bernoulli (p - w) / (w : ℚ)) : ℚ) : ℂ) ∈
      cyclotomicLocalRing p :=
  ratCast_mem_cyclotomicLocalRing
    ((isPIntegral_def p _).mp (isPIntegral_oddWeightLimit hw hw3 hpw))

/-- For every odd `w ≥ 3` and prime `p > w`,
$\mathcal{E}_p^{(w)} \equiv (1 - 2^{1 - w}) B_{p - w} / w \pmod{1 - q_p}$ in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem cyclotomicMod_qFiniteLimitOdd_eq {p w : ℕ} [Fact p.Prime]
    (hw : Odd w) (hw3 : 3 ≤ w) (hpw : w < p) :
    cyclotomicMod p (qFiniteLimitOdd w p) =
      (1 - ((2 : ZMod p) ^ (w - 1))⁻¹) * ((bernoulli (p - w) : ZMod p) / (w : ZMod p)) := by
  rw [cyclotomicMod_qFiniteLimitOdd, altOddSum_half_zmod hw hw3 hpw]

/-- Ideal-membership form in $\mathcal{O}_p$: for odd `w ≥ 3` and prime `p > w`,
$\mathcal{E}_p^{(w)} - (1 - 2^{1 - w}) B_{p - w} / w \in (1 - q_p) \mathcal{O}_p$. -/
theorem qFiniteLimitOdd_sub_mem_oneSubQ_ideal {p w : ℕ} [Fact p.Prime]
    (hw : Odd w) (hw3 : 3 ≤ w) (hpw : w < p) :
    (⟨qFiniteLimitOdd w p, qFiniteLimitOdd_mem_cyclotomicLocalRing w⟩ : cyclotomicLocalRing p) -
      ⟨(((1 - (2 : ℚ) ^ (1 - (w : ℤ))) * (bernoulli (p - w) / (w : ℚ)) : ℚ) : ℂ),
        oddWeightLimit_mem_cyclotomicLocalRing hw hw3 hpw⟩ ∈
      Ideal.span {oneSubQLocalGen p} := by
  refine (cyclotomicMod_eq_iff_sub_mem_span (qFiniteLimitOdd_mem_cyclotomicLocalRing w)
    (oddWeightLimit_mem_cyclotomicLocalRing hw hw3 hpw)).mp ?_
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpw2 : w + 2 ≤ p := by rcases hw with ⟨a, ha⟩; rcases hp_odd with ⟨b, hb⟩; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using zmod_natCast_ne_zero (p := p) 2 (by omega) (by omega)
  have hwne : (w : ZMod p) ≠ 0 := zmod_natCast_ne_zero w (by omega) hpw
  have h2int : IsPIntegral p (2 : ℚ) := by
    simpa only [Nat.cast_ofNat] using isPIntegral_natCast (p := p) 2
  have h1int : IsPIntegral p (1 : ℚ) := by
    simpa only [Nat.cast_one] using isPIntegral_natCast (p := p) 1
  have hpow_eq : (2 : ℚ) ^ (1 - (w : ℤ)) = ((2 : ℚ) ^ (w - 1))⁻¹ := by
    rw [show (1 - (w : ℤ)) = -((w - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have h2pow_ne : (((2 : ℚ) ^ (w - 1) : ℚ) : ZMod p) ≠ 0 := by
    rw [ratCast_zmod_pow h2int (w - 1), Rat.cast_ofNat]; exact pow_ne_zero _ h2ne
  have h2pow_int : IsPIntegral p ((2 : ℚ) ^ (1 - (w : ℤ))) := by
    rw [hpow_eq]; exact isPIntegral_inv (isPIntegral_pow h2int (w - 1)) h2pow_ne
  have hB : IsPIntegral p (bernoulli (p - w)) :=
    (isPIntegral_def p _).mpr (MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega))
  have hBw : IsPIntegral p (bernoulli (p - w) / (w : ℚ)) :=
    isPIntegral_div_natCast hB (Nat.not_dvd_of_pos_of_lt (by omega) hpw)
  rw [cyclotomicMod_qFiniteLimitOdd_eq hw hw3 hpw,
    cyclotomicMod_ratCast ((isPIntegral_def p _).mp (isPIntegral_oddWeightLimit hw hw3 hpw)),
    ratCast_zmod_mul (isPIntegral_sub h1int h2pow_int) hBw,
    ratCast_zmod_sub h1int h2pow_int,
    ratCast_zmod_div hB (isPIntegral_natCast w) (by simpa only [Rat.cast_natCast] using hwne),
    hpow_eq, ratCast_zmod_inv (isPIntegral_pow h2int (w - 1)) h2pow_ne,
    ratCast_zmod_pow h2int (w - 1), Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]

private lemma isPIntegral_quarterBernoulli {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    IsPIntegral p ((1 / 4 : ℚ) * bernoulli (p - 3)) := by
  have h1int : IsPIntegral p (1 : ℚ) := by
    simpa only [Nat.cast_one] using isPIntegral_natCast (p := p) 1
  have h4nd : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h14 : IsPIntegral p (1 / 4 : ℚ) := by
    simpa only [Nat.cast_ofNat] using isPIntegral_div_natCast (n := 4) h1int h4nd
  have hB : IsPIntegral p (bernoulli (p - 3)) :=
    (isPIntegral_def p _).mpr (MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega))
  exact isPIntegral_mul h14 hB

/-- For every prime `p ≥ 7`, the rational value $\frac{1}{4} B_{p - 3}$ belongs to
$\mathcal{O}_p$. -/
theorem quarterBernoulli_mem_cyclotomicLocalRing {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ((((1 / 4 : ℚ) * bernoulli (p - 3) : ℚ) : ℂ)) ∈ cyclotomicLocalRing p :=
  ratCast_mem_cyclotomicLocalRing ((isPIntegral_def p _).mp (isPIntegral_quarterBernoulli hp))

/-- For every prime `p ≥ 7`, $\mathcal{E}_p \equiv \frac{1}{4} B_{p - 3} \pmod{1 - q_p}$ in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem cyclotomicMod_qFiniteLimit_eq {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    cyclotomicMod p (qFiniteLimit p) = (4 : ZMod p)⁻¹ * (bernoulli (p - 3) : ZMod p) := by
  rw [cyclotomicMod_qFiniteLimit, altCubicSum_half_zmod hp]

/-- Ideal-membership form in $\mathcal{O}_p$: for every prime `p ≥ 7`,
$\mathcal{E}_p - \frac{1}{4} B_{p - 3} \in (1 - q_p) \mathcal{O}_p$. -/
theorem qFiniteLimit_sub_mem_oneSubQ_ideal {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (⟨qFiniteLimit p, qFiniteLimit_mem_cyclotomicLocalRing⟩ : cyclotomicLocalRing p) -
      ⟨(((1 / 4 : ℚ) * bernoulli (p - 3) : ℚ) : ℂ),
        quarterBernoulli_mem_cyclotomicLocalRing hp⟩ ∈
      Ideal.span {oneSubQLocalGen p} := by
  refine (cyclotomicMod_eq_iff_sub_mem_span qFiniteLimit_mem_cyclotomicLocalRing
    (quarterBernoulli_mem_cyclotomicLocalRing hp)).mp ?_
  have h1int : IsPIntegral p (1 : ℚ) := by
    simpa only [Nat.cast_one] using isPIntegral_natCast (p := p) 1
  have h4int : IsPIntegral p (4 : ℚ) := by
    simpa only [Nat.cast_ofNat] using isPIntegral_natCast (p := p) 4
  have h4ne : (4 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using zmod_natCast_ne_zero (p := p) 4 (by omega) (by omega)
  have h14 : IsPIntegral p (1 / 4 : ℚ) :=
    isPIntegral_div h1int h4int (by simpa only [Rat.cast_ofNat] using h4ne)
  have hB : IsPIntegral p (bernoulli (p - 3)) :=
    (isPIntegral_def p _).mpr (MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega))
  rw [cyclotomicMod_qFiniteLimit_eq hp,
    cyclotomicMod_ratCast ((isPIntegral_def p _).mp (isPIntegral_quarterBernoulli hp)),
    ratCast_zmod_mul h14 hB,
    ratCast_zmod_div h1int h4int (by simpa only [Rat.cast_ofNat] using h4ne),
    Rat.cast_one, Rat.cast_ofNat, one_div]

/-- Algebraic limit in $\mathcal{A}$ for every odd weight `w ≥ 3`:
$(\mathcal{E}_p^{(w)} \bmod (1 - q_p))_p = (1 - 2^{1 - w}) Z(w)$. -/
theorem qFiniteLimitOddKZ_eq {w : ℕ} (hw : Odd w) (hw3 : 3 ≤ w) :
    qFiniteLimitOddKZ w =
      MultipleZeta.ratToKanekoZagierRingHom (1 - (2 : ℚ) ^ (1 - (w : ℤ))) *
        MultipleZeta.bernoulliKanekoZagier w := by
  have hpow : (2 : ℚ) ^ (1 - (w : ℤ)) = ((2 ^ (w - 1) : ℕ) : ℚ)⁻¹ := by
    rw [show (1 - (w : ℤ)) = -((w - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      Nat.cast_pow, Nat.cast_ofNat]
  have h2ne : 2 ^ (w - 1) ≠ 0 := by positivity
  rw [qFiniteLimitOddKZ_def, MultipleZeta.bernoulliKanekoZagier_def, hpow, map_sub, map_one,
    ← MultipleZeta.algebraMap_rat_eq_ratToKanekoZagierRingHom,
    MultipleZeta.algebraMap_rat_inv_natCast_kanekoZagierRing h2ne,
    ← map_one MultipleZeta.mkKanekoZagier, ← map_sub, ← map_mul]
  refine MultipleZeta.mkKanekoZagier_eq_of_forall_gt w fun p hp ↦ ?_
  let : Fact p.1.Prime := ⟨p.2⟩
  change cyclotomicMod p.1 (qFiniteLimitOdd w p.1) =
    (1 - ((2 ^ (w - 1) : ℕ) : ZMod p.1)⁻¹) *
      ((bernoulli (p.1 - w) : ZMod p.1) / (w : ZMod p.1))
  rw [cyclotomicMod_qFiniteLimitOdd_eq hw hw3 hp, Nat.cast_pow, Nat.cast_ofNat]

/-- Weight-$3$ algebraic limit in $\mathcal{A}$:
$(\mathcal{E}_p \bmod (1 - q_p))_p = \frac{3}{4} Z(3)$. -/
theorem qFiniteLimitKZ_eq_bernoulliKZ :
    qFiniteLimitKZ =
      MultipleZeta.ratToKanekoZagierRingHom (3 / 4) * MultipleZeta.bernoulliKanekoZagier 3 := by
  rw [qFiniteLimitKZ_def, qFiniteLimitOddKZ_eq (by decide) (by omega)]
  have hcoeff : (1 - (2 : ℚ) ^ (1 - ((3 : ℕ) : ℤ))) = (3 / 4 : ℚ) := by norm_num
  rw [hcoeff]

/-- Comparison of algebraic limits in $\mathcal{A}$:
$(\mathcal{E}_p \bmod (1 - q_p))_p = \frac{63}{8} (C_{p - 1} / A_{p - 1})_p$. -/
theorem qFiniteLimitKZ_eq_aperyEndpointRatioKZ :
    qFiniteLimitKZ = MultipleZeta.ratToKanekoZagierRingHom (63 / 8) * aperyEndpointRatioKZ := by
  rw [qFiniteLimitKZ_eq_bernoulliKZ, tasaka_conjecture, ← mul_assoc, ← map_mul]
  norm_num

/-! ### Sine estimate and analytic limits via dominated convergence -/

private lemma norm_one_sub_exp_two_mul_I {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    ‖1 - Complex.exp (2 * (θ : ℂ) * Complex.I)‖ = 2 * Real.sin θ := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have h2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsin : (-2 : ℂ) * Complex.I * Complex.sin (θ : ℂ) =
      Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.sin]
    have hI : (-2 : ℂ) * Complex.I * Complex.I = 2 := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    calc (-2 : ℂ) * Complex.I *
          ((Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.I / 2)
        = ((-2 : ℂ) * Complex.I * Complex.I) / 2 *
            (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [hI]; ring
  have hid : 1 - Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * ((-2 : ℂ) * Complex.I * Complex.sin (θ : ℂ)) := by
    rw [hsin, mul_sub, h1, h2]
  rw [hid, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)]
  norm_num

/-- Exact sine formula for $|[j]_{q_N}|$: for `N ≥ 3` and `1 ≤ j ≤ (N - 1) / 2`,
$|[j]_{q_N}| = \sin(\pi j / N) / \sin(\pi / N)$. -/
theorem norm_qInt_qRoot_eq_sin_div_sin {N j : ℕ} (hN : 3 ≤ N) (hj1 : 1 ≤ j)
    (hj : j ≤ halfIndex N) :
    ‖QAnalogue.qInt (qRoot N) j‖ =
      Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
  have h2j : 2 * j < N := by rw [halfIndex_def] at hj; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have h1pi : Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have h1lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    nlinarith [Real.pi_pos]
  have h2 : 0 ≤ Real.pi * (j : ℝ) / (N : ℝ) := by positivity
  have h2pi : Real.pi * (j : ℝ) / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j ≤ N)
    nlinarith [Real.pi_pos]
  have hnorm1 : ‖1 - qRoot N‖ = 2 * Real.sin (Real.pi / (N : ℝ)) := by
    rw [show qRoot N = Complex.exp (2 * ((Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) by
      rw [qRoot_def]; congr 1; push_cast; ring]
    exact norm_one_sub_exp_two_mul_I (le_of_lt h1) (le_of_lt h1pi)
  have hnormj : ‖1 - (qRoot N) ^ j‖ = 2 * Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) := by
    rw [show (qRoot N) ^ j =
        Complex.exp (2 * ((Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) by
      rw [qRoot_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    exact norm_one_sub_exp_two_mul_I h2 h2pi
  have hmul := congrArg norm (QAnalogue.one_sub_mul_qInt (qRoot N) j)
  rw [norm_mul, hnorm1, hnormj] at hmul
  have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi h1 h1pi
  exact eq_div_of_mul_eq (ne_of_gt hsin_pos) (by linarith)

/-- Sine lower bound on $q$-integers at roots of unity: for `N ≥ 3` and `1 ≤ j ≤ (N - 1) / 2`,
$2j / \pi \le |[j]_{q_N}|$. -/
theorem two_mul_div_pi_le_norm_qInt_qRoot {N j : ℕ} (hN : 3 ≤ N) (hj1 : 1 ≤ j)
    (hj : j ≤ halfIndex N) :
    2 * (j : ℝ) / Real.pi ≤ ‖QAnalogue.qInt (qRoot N) j‖ := by
  rw [norm_qInt_qRoot_eq_sin_div_sin hN hj1 hj]
  have h2j : 2 * j ≤ N := by rw [halfIndex_def] at hj; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have harg_le : Real.pi * (j : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hNpos (by positivity : (0 : ℝ) < 2)]
    have h2jr : 2 * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2j
    nlinarith [Real.pi_pos]
  have hnum : 2 * (j : ℝ) / (N : ℝ) ≤ Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) := by
    have h := Real.mul_le_sin (by positivity) harg_le
    have hsimp : 2 / Real.pi * (Real.pi * (j : ℝ) / (N : ℝ)) = 2 * (j : ℝ) / (N : ℝ) := by
      field_simp [Real.pi_ne_zero, hNne]
    rwa [hsimp] at h
  have h1 : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have h1pi : Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have h1lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) := Real.sin_pos_of_pos_of_lt_pi h1 h1pi
  have hden : Real.sin (Real.pi / (N : ℝ)) ≤ Real.pi / (N : ℝ) := Real.sin_le (le_of_lt h1)
  have hstep1 : 2 * (j : ℝ) / Real.pi = (2 * (j : ℝ) / (N : ℝ)) / (Real.pi / (N : ℝ)) := by
    field_simp [Real.pi_ne_zero, hNne]
  rw [hstep1]
  exact div_le_div₀ ((by positivity : 0 ≤ 2 * (j : ℝ) / (N : ℝ)).trans hnum) hnum hsin_pos hden

/-- Uniform term bound for the truncated $q$-alternating sum: for `N ≥ 3` and
`1 ≤ j ≤ (N - 1) / 2`, $|(-1)^{j - 1} q_N^{2j} / [j]_{q_N}^w| \le (\pi / (2j))^w$. -/
theorem norm_qAltOddSum_term_le {w N j : ℕ} (hN : 3 ≤ N) (hj1 : 1 ≤ j)
    (hj : j ≤ halfIndex N) :
    ‖(-1 : ℂ) ^ (j - 1) * (qRoot N) ^ (2 * j) / (QAnalogue.qInt (qRoot N) j) ^ w‖ ≤
      (Real.pi / (2 * (j : ℝ))) ^ w := by
  have hqnorm : ‖qRoot N‖ = 1 := by
    rw [qRoot_def,
      show 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) =
        ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow, hqnorm,
    one_pow, one_mul, one_div, ← inv_pow]
  have hlow := two_mul_div_pi_le_norm_qInt_qRoot hN hj1 hj
  have hpos : 0 < 2 * (j : ℝ) / Real.pi := by positivity
  have hinv : ‖QAnalogue.qInt (qRoot N) j‖⁻¹ ≤ Real.pi / (2 * (j : ℝ)) := by
    have h := inv_anti₀ hpos hlow
    rwa [inv_div] at h
  exact pow_le_pow_left₀ (by positivity) hinv w

/-- The filter of odd natural numbers tending to infinity is nontrivial (`NeBot`). -/
theorem atTop_inf_odd_neBot : Filter.NeBot (Filter.atTop ⊓ Filter.principal {N : ℕ | Odd N}) := by
  refine Filter.inf_principal_neBot_iff.mpr fun s hs ↦ ?_
  rcases Filter.mem_atTop_sets.mp hs with ⟨M, hM⟩
  exact ⟨2 * M + 1, hM (2 * M + 1) (by omega), ⟨M, rfl⟩⟩

private lemma tendsto_qRoot_one : Filter.Tendsto qRoot Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹) Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    rw [Complex.ofReal_zero] at hcomp
    exact hcomp.congr fun N ↦ by simp
  have harg : Filter.Tendsto (fun N : ℕ ↦ 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hexp := (Complex.continuous_exp.tendsto 0).comp harg
  rw [Complex.exp_zero] at hexp
  exact hexp.congr fun N ↦ (qRoot_def N).symm

private lemma tendsto_qInt_qRoot (j : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ QAnalogue.qInt (qRoot N) j) Filter.atTop (nhds (j : ℂ)) := by
  induction j with
  | zero =>
    simpa only [QAnalogue.qInt_zero, Nat.cast_zero] using tendsto_const_nhds
  | succ j ih =>
    simpa only [QAnalogue.qInt_succ, Nat.cast_add, Nat.cast_one, one_pow] using
      ih.add (tendsto_qRoot_one.pow j)

private lemma qFiniteLimitOdd_eq_tsum (w N : ℕ) :
    qFiniteLimitOdd w N =
      ∑' n : ℕ, if n + 1 ≤ halfIndex N then
        (-1 : ℂ) ^ n * (qRoot N) ^ (2 * (n + 1)) / (QAnalogue.qInt (qRoot N) (n + 1)) ^ w
      else 0 := by
  rw [tsum_eq_sum (s := Finset.range (halfIndex N)) fun n hn ↦ by
    rw [Finset.mem_range] at hn
    exact ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim]
  rw [qFiniteLimitOdd_def, qAltOddSum_def]
  refine Finset.sum_nbij (fun j ↦ j - 1)
    (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
    (fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab; omega)
    (fun n hn ↦ ⟨n + 1, by
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega, by simp⟩)
    fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hj1 : j - 1 + 1 = j := by omega
  rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, hj1]

/-- Analytic limit of $\mathcal{E}_N^{(w)}$ along all natural numbers `N → ∞` for `w ≥ 2`:
$\lim_{N \to \infty} \mathcal{E}_N^{(w)} = (1 - 2^{1 - w}) \zeta(w)$. -/
theorem tendsto_qFiniteLimitOdd_atTop {w : ℕ} (hw : 2 ≤ w) :
    Filter.Tendsto (fun N ↦ qFiniteLimitOdd w N) Filter.atTop
      (nhds ((1 - (2 : ℂ) ^ (1 - (w : ℂ))) * riemannZeta (w : ℂ))) := by
  let F : ℕ → ℕ → ℂ := fun N n ↦
    if n + 1 ≤ halfIndex N then
      (-1 : ℂ) ^ n * (qRoot N) ^ (2 * (n + 1)) / (QAnalogue.qInt (qRoot N) (n + 1)) ^ w
    else 0
  let g : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ w
  let bound : ℕ → ℝ := fun n ↦ (Real.pi / (2 * ((n : ℝ) + 1))) ^ w
  have hbound_sum : Summable bound := by
    have hp : Summable fun k : ℕ ↦ ((k : ℝ) ^ w)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by omega)
    have hshift : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ w)⁻¹ :=
      (summable_nat_add_iff 1).mpr hp
    refine (hshift.mul_left ((Real.pi / 2) ^ w)).congr fun n ↦ ?_
    simp only [bound, Nat.cast_add, Nat.cast_one]
    rw [div_pow, div_pow, mul_pow, ← div_eq_mul_inv, div_div]
  have hlim : ∀ n : ℕ, Filter.Tendsto (fun N ↦ F N n) Filter.atTop (nhds (g n)) := fun n ↦ by
    have hnum : Filter.Tendsto (fun N ↦ (-1 : ℂ) ^ n * (qRoot N) ^ (2 * (n + 1))) Filter.atTop
        (nhds ((-1 : ℂ) ^ n)) := by
      simpa using (tendsto_qRoot_one.pow (2 * (n + 1))).const_mul ((-1 : ℂ) ^ n)
    have hden : Filter.Tendsto (fun N ↦ (QAnalogue.qInt (qRoot N) (n + 1)) ^ w) Filter.atTop
        (nhds (((n + 1 : ℕ) : ℂ) ^ w)) := (tendsto_qInt_qRoot (n + 1)).pow w
    have hden0 : ((n + 1 : ℕ) : ℂ) ^ w ≠ 0 :=
      pow_ne_zero w (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hdiv : Filter.Tendsto
        (fun N ↦ (-1 : ℂ) ^ n * (qRoot N) ^ (2 * (n + 1)) /
          (QAnalogue.qInt (qRoot N) (n + 1)) ^ w)
        Filter.atTop (nhds (g n)) := by
      have h := hnum.div hden hden0
      rw [Nat.cast_add, Nat.cast_one] at h
      exact h.congr fun _ ↦ rfl
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * (n + 1) + 1)] with N hN
    have hle : n + 1 ≤ halfIndex N := by rw [halfIndex_def]; omega
    simp only [F, hle, ↓reduceIte]
  have hdom : ∀ᶠ N in Filter.atTop, ∀ n : ℕ, ‖F N n‖ ≤ bound n := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN n
    by_cases hle : n + 1 ≤ halfIndex N
    · simp only [F, hle, ↓reduceIte, bound]
      have h := norm_qAltOddSum_term_le (w := w) hN (by omega) hle
      simpa [Nat.cast_add, Nat.cast_one] using h
    · simp only [F, hle, ↓reduceIte, norm_zero, bound]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence hbound_sum hlim hdom
  rw [tsum_altOdd_eq_riemannZeta hw] at ht
  exact ht.congr fun N ↦ (qFiniteLimitOdd_eq_tsum w N).symm

/-- Analytic limit of $\mathcal{E}_N^{(w)}$ along odd integers `N → ∞` for `w ≥ 2`:
$\lim_{N \to \infty,\, N\text{ odd}} \mathcal{E}_N^{(w)} = (1 - 2^{1 - w}) \zeta(w)$. -/
theorem tendsto_qFiniteLimitOdd {w : ℕ} (hw : 2 ≤ w) :
    Filter.Tendsto (fun N ↦ qFiniteLimitOdd w N)
      (Filter.atTop ⊓ Filter.principal {N : ℕ | Odd N})
      (nhds ((1 - (2 : ℂ) ^ (1 - (w : ℂ))) * riemannZeta (w : ℂ))) :=
  (tendsto_qFiniteLimitOdd_atTop hw).mono_left inf_le_left

/-- Analytic limit of $\mathcal{E}_N$ along odd integers `N → ∞`:
$\lim_{N \to \infty,\, N\text{ odd}} \mathcal{E}_N = \frac{3}{4} \zeta(3)$. -/
theorem tendsto_qFiniteLimit :
    Filter.Tendsto qFiniteLimit (Filter.atTop ⊓ Filter.principal {N : ℕ | Odd N})
      (nhds ((3 / 4 : ℂ) * riemannZeta 3)) := by
  have h := tendsto_qFiniteLimitOdd (w := 3) (by omega)
  have hlim : (1 - (2 : ℂ) ^ (1 - ((3 : ℕ) : ℂ))) * riemannZeta ((3 : ℕ) : ℂ) =
      (3 / 4 : ℂ) * riemannZeta 3 := by
    rw [show (1 : ℂ) - ((3 : ℕ) : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
      Nat.cast_ofNat]
    norm_num
  rw [hlim] at h
  exact h.congr fun N ↦ (qFiniteLimit_def N).symm

/-! ### Headline theorems -/

/-- General odd-weight root-of-unity limits for every odd `w ≥ 3`:
(i) for prime `p ≥ 11`, the diagonal $q$-family $U_r^{(r,w)}(q_p)$ at
$r = \lfloor(p + 1) / 4\rfloor$ has nonzero second coordinate and ratio $E_{(p-1)/2}^{(w)}(q_p)$;
(ii) for prime `p > w`, $\mathcal{E}_p^{(w)} \in \mathcal{O}_p$ reduces modulo $(1 - q_p)$ to
$(1 - 2^{1 - w}) B_{p - w} / w$, and the algebraic limit in $\mathcal{A}$ is
$(1 - 2^{1 - w}) Z(w)$;
(iii) the analytic limit along odd `N → ∞` is $(1 - 2^{1 - w}) \zeta(w)$. -/
theorem proposition_odd_weights {w : ℕ} (hw : Odd w) (hw3 : 3 ≤ w) :
    (∀ (p : ℕ) [Fact p.Prime], 11 ≤ p →
      (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).2 ≠ 0 ∧
      (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).1 /
        (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).2 =
        qAltOddSum w (qRoot p) (halfIndex p)) ∧
    ((∀ (p : ℕ) [Fact p.Prime], w < p →
      qFiniteLimitOdd w p ∈ cyclotomicLocalRing p ∧
      cyclotomicMod p (qFiniteLimitOdd w p) =
        (1 - ((2 : ZMod p) ^ (w - 1))⁻¹) * ((bernoulli (p - w) : ZMod p) / (w : ZMod p))) ∧
     qFiniteLimitOddKZ w =
      MultipleZeta.ratToKanekoZagierRingHom (1 - (2 : ℚ) ^ (1 - (w : ℤ))) *
        MultipleZeta.bernoulliKanekoZagier w) ∧
    Filter.Tendsto (fun N ↦ qFiniteLimitOdd w N)
      (Filter.atTop ⊓ Filter.principal {N : ℕ | Odd N})
      (nhds ((1 - (2 : ℂ) ^ (1 - (w : ℂ))) * riemannZeta (w : ℂ))) :=
  ⟨fun _ _ hp ↦ qOddPair_quarter_root_of_unity hp w,
   ⟨fun _ _ hpw ↦ ⟨qFiniteLimitOdd_mem_cyclotomicLocalRing w,
      cyclotomicMod_qFiniteLimitOdd_eq hw hw3 hpw⟩,
    qFiniteLimitOddKZ_eq hw hw3⟩,
   tendsto_qFiniteLimitOdd (by omega)⟩

/-- Main theorem on the finite Apéry limit:
(i) for every prime `p ≥ 11`, $A_{p - 1} \equiv -3p \pmod{p^2}$,
$C_{p - 1} \equiv -\frac{2p}{21} B_{p - 3} \pmod{p^2}$, $\mathcal{E}_p \in \mathcal{O}_p$, and
$\mathcal{E}_p \equiv \frac{1}{4} B_{p - 3} \pmod{1 - q_p}$, with algebraic limit
$(\mathcal{E}_p \bmod (1 - q_p))_p = \frac{63}{8} (C_{p - 1} / A_{p - 1})_p = \frac{3}{4} Z(3)$
in $\mathcal{A}$;
(ii) the analytic limit along odd `N → ∞` is $\frac{3}{4} \zeta(3)$. -/
theorem main_theorem :
    ((∀ (p : ℕ) [Fact p.Prime], 11 ≤ p →
      IsPIntegral p ((seqA (p - 1) - (-3 * (p : ℚ))) / (p : ℚ) ^ 2) ∧
      IsPIntegral p ((seqC (p - 1) - (-(2 * (p : ℚ) / 21) * bernoulli (p - 3))) / (p : ℚ) ^ 2) ∧
      qFiniteLimit p ∈ cyclotomicLocalRing p ∧
      cyclotomicMod p (qFiniteLimit p) = (4 : ZMod p)⁻¹ * (bernoulli (p - 3) : ZMod p)) ∧
     (qFiniteLimitKZ = MultipleZeta.ratToKanekoZagierRingHom (63 / 8) * aperyEndpointRatioKZ ∧
      MultipleZeta.ratToKanekoZagierRingHom (63 / 8) * aperyEndpointRatioKZ =
        MultipleZeta.ratToKanekoZagierRingHom (3 / 4) * MultipleZeta.bernoulliKanekoZagier 3)) ∧
    Filter.Tendsto qFiniteLimit (Filter.atTop ⊓ Filter.principal {N : ℕ | Odd N})
      (nhds ((3 / 4 : ℂ) * riemannZeta 3)) :=
  ⟨⟨fun _ _ hp ↦ ⟨seqA_pred_mod_prime_sq (by omega), seqC_pred_mod_prime_sq hp,
      qFiniteLimit_mem_cyclotomicLocalRing, cyclotomicMod_qFiniteLimit_eq (by omega)⟩,
    ⟨qFiniteLimitKZ_eq_aperyEndpointRatioKZ,
      qFiniteLimitKZ_eq_aperyEndpointRatioKZ.symm.trans qFiniteLimitKZ_eq_bernoulliKZ⟩⟩,
   tendsto_qFiniteLimit⟩

end Papers.arxiv_2609_18271
