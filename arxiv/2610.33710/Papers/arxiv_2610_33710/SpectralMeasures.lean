module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.NiceRecurrence.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.ProductMeasure

/-!
# Tail Divisibility, Alternating-Interval Spectral Measures, and Valuation Covers

This module formalizes the arithmetic divisibility infrastructure, the Cantor-type continuous
spectral measure construction on `UnitAddCircle`, the dyadic recurrence boundary example, and the
prime-valuation finite cover lemma under standard Lean axioms:

1. **Set greatest common divisors and tail divisibility**: greatest common divisor `natSetGcd` of
   sets of positive integers, universal divisibility characterization `dvd_natSetGcd_iff`, and the
   asymptotic tail-divisibility predicate `HasTailGcdAtTop`.
2. **Bohr recurrence and finite torus rotation separation**: Bohr recurrence `IsBohrRecurrent` on
   `UnitAddCircle` and its negation `not_isBohrRecurrent_iff` expressing uniform separation from `1`
   along finitely many circle rotations.
3. **Alternating-interval continuous spectral measures**: partitioning any infinite subset
   $E \subseteq \mathbb{N}_{> 0}$ satisfying `HasTailGcdAtTop E` into two infinite subsets
   $E = C_0 \sqcup C_1$ equipped with atomless (`NullSingletonClass`) probability measures
   $\nu_0, \nu_1$ on `UnitAddCircle` whose Fourier differences satisfy
   $\sum_{r \in C_\varepsilon \cup \{1\}} \sup_{t \in \mathrm{supp}(\nu_\varepsilon)}
   |\mathrm{e}(r t) - 1|^2 < \eta$, together with unit complex sequences $\lambda_{\varepsilon, k}
   \neq 1$ tending to $1$ and uniformly approximating $1$ along $C_\varepsilon \cup \{1\}$.
4. **Dyadic block recurrence boundary**: proof that $R_* = \bigcup_{k \ge 1} \{j 2^k : 1 \le j \le
   k\}$ (`dyadicBlockSet`) satisfies `HasTailGcdAtTop` yet is a set of measurable recurrence (and
   hence Bohr recurrent).
5. **Prime-valuation finite cover**: decomposing any infinite subset $R \subseteq \mathbb{N}_{> 0}$
   with finite bounded-valuation truncations along distinct primes $p_1, \ldots, p_d$ into a finite
   set and at most $d$ infinite subsets each satisfying `HasTailGcdAtTop`.

## Main declarations

- `Papers.arxiv_2610_33710.natSetGcd`,
  `Papers.arxiv_2610_33710.natSetGcd_commonDivisors_nonempty`,
  `Papers.arxiv_2610_33710.natSetGcd_commonDivisors_bddAbove`,
  `Papers.arxiv_2610_33710.natSetGcd_pos`, `Papers.arxiv_2610_33710.natSetGcd_dvd`,
  `Papers.arxiv_2610_33710.dvd_natSetGcd_iff`, `Papers.arxiv_2610_33710.natSetGcd_le_of_subset`.
- `Papers.arxiv_2610_33710.HasTailGcdAtTop`,
  `Papers.arxiv_2610_33710.HasTailGcdAtTop.inter_Ici`.
- `Papers.arxiv_2610_33710.IsBohrRecurrent`,
  `Papers.arxiv_2610_33710.not_isBohrRecurrent_iff`.
- `Papers.arxiv_2610_33710.exists_partition_and_spectral_measures`.
- `Papers.arxiv_2610_33710.dyadicBlockSet`,
  `Papers.arxiv_2610_33710.isRecurrenceSet_dyadicBlockSet`,
  `Papers.arxiv_2610_33710.hasTailGcdAtTop_dyadicBlockSet`,
  `Papers.arxiv_2610_33710.isBohrRecurrent_dyadicBlockSet`.
- `Papers.arxiv_2610_33710.padicValNat_eq_sSup_dvd`,
  `Papers.arxiv_2610_33710.exists_tailGcd_cover_of_padicValNat_finite`.

## Source correspondence

- `main2.tex`:
  - Introduction, `\eqref{eq:tail-gcd}`, and `\eqref{eq:rotation-separation}`:
    `natSetGcd`, `HasTailGcdAtTop`, `IsBohrRecurrent`, `not_isBohrRecurrent_iff`.
  - Section `\label{sec:arithmetic}`, and
    `\eqref{eq:uniform-approximation}`: `exists_partition_and_spectral_measures`.
  - `\label{rem:recurrence-boundary}`: `dyadicBlockSet`, `isRecurrenceSet_dyadicBlockSet`,
    `hasTailGcdAtTop_dyadicBlockSet`, `isBohrRecurrent_dyadicBlockSet`.
  - Section `\label{sec:applications}`, `\label{lem:valuation-cover}`:
    `padicValNat_eq_sSup_dvd`, `exists_tailGcd_cover_of_padicValNat_finite`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory PaperLib Set
open scoped ENNReal Topology

namespace Papers.arxiv_2610_33710

/-! ### 1. Set greatest common divisors and the tail-divisibility condition -/

section TailGcd

/-- The greatest common divisor of a subset $H \subseteq \mathbb{N}$, defined as the supremum of all
natural numbers dividing every element of $H$. When $H$ contains at least one positive integer, this
is the greatest positive integer dividing every member of $H$. -/
@[expose] noncomputable def natSetGcd (H : Set ℕ) : ℕ :=
  sSup {d : ℕ | ∀ r ∈ H, d ∣ r}

/-- Definitional expansion of `natSetGcd`. -/
theorem natSetGcd_def (H : Set ℕ) :
    natSetGcd H = sSup {d : ℕ | ∀ r ∈ H, d ∣ r} :=
  rfl

/-- The set of common divisors of any $H \subseteq \mathbb{N}$ is nonempty because $1$ divides every
natural number. -/
theorem natSetGcd_commonDivisors_nonempty (H : Set ℕ) :
    {d : ℕ | ∀ r ∈ H, d ∣ r}.Nonempty :=
  ⟨1, fun r _ ↦ one_dvd r⟩

/-- Whenever $H \subseteq \mathbb{N}$ contains at least one positive integer, its set of common
divisors is bounded above. -/
theorem natSetGcd_commonDivisors_bddAbove {H : Set ℕ} (hpos : ∃ r₀ ∈ H, 0 < r₀) :
    BddAbove {d : ℕ | ∀ r ∈ H, d ∣ r} := by
  rcases hpos with ⟨r₀, hr₀, hr₀_pos⟩
  exact ⟨r₀, fun d hd ↦ Nat.le_of_dvd hr₀_pos (hd r₀ hr₀)⟩

/-- Whenever $H \subseteq \mathbb{N}$ contains at least one positive integer, `natSetGcd H` is
strictly positive. -/
theorem natSetGcd_pos {H : Set ℕ} (hpos : ∃ r₀ ∈ H, 0 < r₀) :
    0 < natSetGcd H := by
  have h1 : 1 ≤ natSetGcd H :=
    le_csSup (natSetGcd_commonDivisors_bddAbove hpos) (fun r _ ↦ one_dvd r)
  omega

/-- Whenever $H \subseteq \mathbb{N}$ contains at least one positive integer, `natSetGcd H` divides
every member of $H$. -/
theorem natSetGcd_dvd {H : Set ℕ} (hpos : ∃ r₀ ∈ H, 0 < r₀) :
    ∀ r ∈ H, natSetGcd H ∣ r :=
  Nat.sSup_mem (natSetGcd_commonDivisors_nonempty H) (natSetGcd_commonDivisors_bddAbove hpos)

/-- Universal property of `natSetGcd`: when $H$ contains a positive integer, a natural number $d$
divides `natSetGcd H` if and only if $d$ divides every member of $H$. -/
theorem dvd_natSetGcd_iff {H : Set ℕ} (hpos : ∃ r₀ ∈ H, 0 < r₀) {d : ℕ} :
    d ∣ natSetGcd H ↔ ∀ r ∈ H, d ∣ r := by
  refine ⟨fun hd r hr ↦ hd.trans (natSetGcd_dvd hpos r hr), fun hd ↦ ?_⟩
  rcases hpos with ⟨r₀, hr₀, hr₀_pos⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (hd r₀ hr₀) hr₀_pos
  have hgcd_pos : 0 < natSetGcd H := natSetGcd_pos ⟨r₀, hr₀, hr₀_pos⟩
  let L : ℕ := Nat.lcm d (natSetGcd H)
  have hL_mem : L ∈ {k : ℕ | ∀ r ∈ H, k ∣ r} :=
    fun r hr ↦ Nat.lcm_dvd (hd r hr) (natSetGcd_dvd ⟨r₀, hr₀, hr₀_pos⟩ r hr)
  have hL_le : L ≤ natSetGcd H :=
    le_csSup (natSetGcd_commonDivisors_bddAbove ⟨r₀, hr₀, hr₀_pos⟩) hL_mem
  have hgcd_le : natSetGcd H ≤ L :=
    Nat.le_of_dvd (Nat.lcm_pos hd_pos hgcd_pos) (Nat.dvd_lcm_right d (natSetGcd H))
  exact (le_antisymm hL_le hgcd_le) ▸ Nat.dvd_lcm_left d (natSetGcd H)

/-- Antitone property of `natSetGcd` under set inclusion when the smaller set contains a positive
integer. -/
theorem natSetGcd_le_of_subset {H₁ H₂ : Set ℕ} (hsub : H₁ ⊆ H₂) (hpos : ∃ r₀ ∈ H₁, 0 < r₀) :
    natSetGcd H₂ ≤ natSetGcd H₁ := by
  rcases hpos with ⟨r₀, hr₀, hr₀_pos⟩
  exact le_csSup (natSetGcd_commonDivisors_bddAbove ⟨r₀, hr₀, hr₀_pos⟩)
    (fun r hr ↦ natSetGcd_dvd ⟨r₀, hsub hr₀, hr₀_pos⟩ r (hsub hr))

/-- Asymptotic tail-divisibility condition $\lim_{N \to \infty} \gcd \{r \in E : r \ge N\} =
\infty$. -/
@[expose] def HasTailGcdAtTop (E : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ ↦ natSetGcd {r ∈ E | N ≤ r}) atTop atTop

/-- Definitional expansion of `HasTailGcdAtTop`. -/
theorem hasTailGcdAtTop_def (E : Set ℕ) :
    HasTailGcdAtTop E = Tendsto (fun N : ℕ ↦ natSetGcd {r ∈ E | N ≤ r}) atTop atTop :=
  rfl

/-- Explicit quantifier characterization of `HasTailGcdAtTop`. -/
@[simp, grind =]
theorem hasTailGcdAtTop_iff {E : Set ℕ} :
    HasTailGcdAtTop E ↔ ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ natSetGcd {r ∈ E | N ≤ r} :=
  tendsto_atTop_atTop

/-- Intersecting a set $E \subseteq \mathbb{N}$ with a ray $[L, \infty)$ preserves
`HasTailGcdAtTop`. -/
theorem HasTailGcdAtTop.inter_Ici {E : Set ℕ} (h : HasTailGcdAtTop E) (L : ℕ) :
    HasTailGcdAtTop {r ∈ E | L ≤ r} := by
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop L] with N hLN
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hrE, hNr⟩ ↦ ⟨⟨hrE, hLN.trans hNr⟩, hNr⟩, fun ⟨⟨hrE, _⟩, hNr⟩ ↦ ⟨hrE, hNr⟩⟩

private lemma exists_pos_mem_tail_of_infinite {E : Set ℕ} (hE_inf : E.Infinite) (N : ℕ) :
    ∃ r₀ ∈ {r ∈ E | N ≤ r}, 0 < r₀ := by
  obtain ⟨r₀, hr₀E, hr₀_not_lt⟩ := (hE_inf.sdiff (Set.finite_lt_nat (max N 1))).nonempty
  rw [Set.mem_ofPred_eq, not_lt, max_le_iff] at hr₀_not_lt
  exact ⟨r₀, ⟨hr₀E, hr₀_not_lt.1⟩, hr₀_not_lt.2⟩

end TailGcd

/-! ### 2. Bohr recurrence and uniform separation by circle rotations -/

section BohrRecurrence

/-- A subset $R \subseteq \mathbb{N}$ is *Bohr recurrent* if for every $m \ge 1$, every tuple of
points $\alpha_1, \ldots, \alpha_m \in \mathbb{R}/\mathbb{Z}$, and every $\varepsilon > 0$, there
exists $r \in R$ such that $|\mathrm{e}(r \alpha_a) - 1| < \varepsilon$ for all $1 \le a \le m$. -/
@[expose] def IsBohrRecurrent (R : Set ℕ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → UnitAddCircle) (ε : ℝ), 0 < ε →
    ∃ r ∈ R, ∀ a : Fin m, ‖fourier (r : ℤ) (α a) - 1‖ < ε

/-- Definitional expansion of `IsBohrRecurrent`. -/
theorem isBohrRecurrent_def (R : Set ℕ) :
    IsBohrRecurrent R =
      ∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → UnitAddCircle) (ε : ℝ), 0 < ε →
        ∃ r ∈ R, ∀ a : Fin m, ‖fourier (r : ℤ) (α a) - 1‖ < ε :=
  rfl

/-- Logical characterization of `IsBohrRecurrent`. -/
@[simp, grind =]
theorem isBohrRecurrent_iff {R : Set ℕ} :
    IsBohrRecurrent R ↔
      ∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → UnitAddCircle) (ε : ℝ), 0 < ε →
        ∃ r ∈ R, ∀ a : Fin m, ‖fourier (r : ℤ) (α a) - 1‖ < ε :=
  Iff.rfl

/-- Negation of `IsBohrRecurrent`: $R$ fails to be Bohr recurrent if and only if there exist
$m \ge 1$, $\alpha_1, \ldots, \alpha_m \in \mathbb{R}/\mathbb{Z}$, and $\delta > 0$ such that
$\max_{1 \le a \le m} |\mathrm{e}(r \alpha_a) - 1| \ge \delta$ for all $r \in R$. -/
theorem not_isBohrRecurrent_iff {R : Set ℕ} :
    ¬ IsBohrRecurrent R ↔
      ∃ (m : ℕ), 1 ≤ m ∧ ∃ (α : Fin m → UnitAddCircle) (δ : ℝ), 0 < δ ∧
        ∀ r ∈ R, ∃ a : Fin m, δ ≤ ‖fourier (r : ℤ) (α a) - 1‖ := by
  unfold IsBohrRecurrent
  push Not
  rfl

end BohrRecurrence

/-! ### 3. Alternating-interval continuous Cantor spectral measures -/

section SpectralMeasures

private lemma norm_fourier_one_coe_sub_one_le (u : ℝ) :
    ‖fourier 1 (u : UnitAddCircle) - 1‖ ≤ 2 * Real.pi * |u| := by
  rw [fourier_coe_apply]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (u : ℂ) / (1 : ℝ) =
        Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp]
  calc
    ‖Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) - 1‖
        ≤ ‖2 * Real.pi * u‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |u| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]

private lemma fourier_natCast_eq_pow (r : ℕ) (t : UnitAddCircle) :
    fourier (r : ℤ) t = fourier 1 t ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private lemma fourier_natCast_coe (r : ℕ) (u : ℝ) :
    fourier (r : ℤ) (u : UnitAddCircle) = fourier 1 (((r : ℝ) * u : ℝ) : UnitAddCircle) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma coe_intCast_add_unitAddCircle (q : ℤ) (u : ℝ) :
    (((q : ℝ) + u : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
  rw [QuotientAddGroup.eq]
  refine ⟨-q, ?_⟩
  simp [zsmul_eq_mul]

private lemma tsum_four_inv : (∑' t : ℕ, ((4 : ℝ)⁻¹) ^ t) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma inv_mul_four_thirds_le_two_div {x : ℝ} (hx : 0 < x) :
    x⁻¹ * (4 / 3) ≤ 2 / x := by
  calc
    x⁻¹ * (4 / 3) ≤ x⁻¹ * 2 := mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hx.le)
    _ = 2 / x := by ring

private lemma infinitePi_uniformBoolMeasure_singleton (a : ℕ → Bool) :
    Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure) {a} = 0 := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure)
  have hbound : ∀ M : ℕ, P {a} ≤ ((2 : ℝ≥0∞)⁻¹) ^ M := by
    intro M
    have hsub : {a} ⊆ (Finset.range M : Set ℕ).pi (fun i ↦ {a i}) := by
      intro ω hω i _
      rw [mem_singleton_iff.mp hω]
      exact mem_singleton _
    calc
      P {a} ≤ P ((Finset.range M : Set ℕ).pi (fun i ↦ {a i})) := measure_mono hsub
      _ = ∏ i ∈ Finset.range M, MeasureTheory.uniformBoolMeasure {a i} :=
          Measure.infinitePi_pi _ (fun i _ ↦ MeasurableSet.singleton (a i))
      _ = ∏ _i ∈ Finset.range M, (2 : ℝ≥0∞)⁻¹ :=
          Finset.prod_congr rfl fun i _ ↦ MeasureTheory.uniformBoolMeasure_singleton (a i)
      _ = ((2 : ℝ≥0∞)⁻¹) ^ M := by simp
  have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; norm_num
  have htend : Tendsto (fun M : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ M) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hbound)

private lemma bddAbove_fourier_sq_support (μ : Measure UnitAddCircle) (r : ℕ) :
    BddAbove ((fun t : UnitAddCircle ↦ ‖fourier (r : ℤ) t - 1‖ ^ 2) '' μ.support) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨t, -, rfl⟩
  have hle : ‖fourier (r : ℤ) t - 1‖ ≤ 2 := calc
    ‖fourier (r : ℤ) t - 1‖ ≤ ‖fourier (r : ℤ) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by simp [Circle.norm_coe]
    _ = 2 := by norm_num
  nlinarith [norm_nonneg (fourier (r : ℤ) t - 1)]

private lemma tsum_ofReal_integral_lt_of_tsum_sSup_lt (ν : Measure UnitAddCircle)
    [IsProbabilityMeasure ν] {Q : Set ℕ} {η : ℝ} (hη : 0 < η)
    (hsum : Summable (fun r : Q ↦
      sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) '' ν.support)))
    (hlt : (∑' r : Q,
      sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) '' ν.support)) < η) :
    (∑' r : Q, ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν)) <
      ENNReal.ofReal η := by
  let g : Q → ℝ := fun r ↦
    sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) '' ν.support)
  have hsupp_ne : ν.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hg_nonneg : ∀ r : Q, 0 ≤ g r := by
    intro r
    obtain ⟨t₀, ht₀⟩ := hsupp_ne
    exact (sq_nonneg _).trans (le_csSup (bddAbove_fourier_sq_support ν r.1) ⟨t₀, ht₀, rfl⟩)
  have hint_le : ∀ r : Q, (∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν) ≤ g r := by
    intro r
    let f : UnitAddCircle → ℝ := fun t ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2
    have hf_cont : Continuous f :=
      (((fourier (r.1 : ℤ)).continuous.sub continuous_const).norm).pow 2
    have hf_int : Integrable f ν :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hae : f ≤ᶠ[ae ν] fun _ ↦ g r := by
      filter_upwards [Measure.support_mem_ae (μ := ν)] with t ht
      exact le_csSup (bddAbove_fourier_sq_support ν r.1) ⟨t, ht, rfl⟩
    calc
      (∫ t : UnitAddCircle, f t ∂ν) ≤ ∫ _t : UnitAddCircle, g r ∂ν :=
          integral_mono_ae hf_int (integrable_const (g r)) hae
      _ = g r := by simp
  calc
    (∑' r : Q, ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν))
        ≤ ∑' r : Q, ENNReal.ofReal (g r) :=
          tsum_le_tsum fun r ↦ ENNReal.ofReal_le_ofReal (hint_le r)
    _ = ENNReal.ofReal (∑' r : Q, g r) :=
          (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hsum).symm
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr hlt

private def parityIdx (ε : Fin 2) (m : ℕ) : ℕ :=
  2 * m + (2 - ε.val)

private lemma parityIdx_ge_one_add_two_mul (ε : Fin 2) (m : ℕ) :
    1 + 2 * m ≤ parityIdx ε m := by
  have := ε.isLt
  simp only [parityIdx]
  omega

private lemma parityIdx_add (ε : Fin 2) (a b : ℕ) :
    parityIdx ε (b + a) = parityIdx ε a + 2 * b := by
  simp only [parityIdx]
  omega

private lemma parityIdx_shift (ε : Fin 2) (k s : ℕ) :
    parityIdx ε (s + (k + ε.val)) = 2 * k + ε.val + 2 + 2 * s := by
  have := ε.isLt
  simp only [parityIdx]
  omega

section CantorFromSeq

private noncomputable def cantorTerm (D : ℕ → ℕ) (ε : Fin 2) (ω : ℕ → Bool) (m : ℕ) : ℝ :=
  if ω m then (D (parityIdx ε m) : ℝ)⁻¹ else 0

private noncomputable def cantorSeries (D : ℕ → ℕ) (ε : Fin 2) (ω : ℕ → Bool) : ℝ :=
  ∑' m : ℕ, cantorTerm D ε ω m

private noncomputable def cantorMap (D : ℕ → ℕ) (ε : Fin 2) (ω : ℕ → Bool) : UnitAddCircle :=
  (cantorSeries D ε ω : UnitAddCircle)

private noncomputable def spectralMeas (D : ℕ → ℕ) (ε : Fin 2) : Measure UnitAddCircle :=
  (Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure)).map (cantorMap D ε)

private noncomputable def partSet (E : Set ℕ) (N : ℕ → ℕ) (ε : Fin 2) : Set ℕ :=
  E ∩ ⋃ k : ℕ, Set.Ico (N (2 * k + ε.val)) (N (2 * k + ε.val + 1))

private noncomputable def unifApproxSeq (D : ℕ → ℕ) (ε : Fin 2) (k : ℕ) : ℂ :=
  fourier 1 ((1 / (D (2 * (k + 1) + ε.val) : ℝ) : ℝ) : UnitAddCircle)

private lemma pow_four_mul_le_of_step {D : ℕ → ℕ} (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1))
    (a t : ℕ) : 4 ^ t * D a ≤ D (a + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      4 ^ (t + 1) * D a = 4 * (4 ^ t * D a) := by ring
      _ ≤ 4 * D (a + t) := Nat.mul_le_mul_left 4 ih
      _ ≤ D (a + t + 1) := hD_four (a + t)

private lemma cantorTerm_nonneg {D : ℕ → ℕ} (hD_pos : ∀ j : ℕ, 0 < D j) (ε : Fin 2)
    (ω : ℕ → Bool) (m : ℕ) : 0 ≤ cantorTerm D ε ω m := by
  dsimp only [cantorTerm]
  split_ifs
  · have := hD_pos (parityIdx ε m)
    positivity
  · exact le_rfl

private lemma cantorTerm_le {D : ℕ → ℕ} (hD_pos : ∀ j : ℕ, 0 < D j)
    (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1)) (ε : Fin 2) (ω : ℕ → Bool) (m : ℕ) :
    cantorTerm D ε ω m ≤ (D 1 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ m := by
  have hD1_pos : 0 < D 1 := hD_pos 1
  dsimp only [cantorTerm]
  split_ifs
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (parityIdx_ge_one_add_two_mul ε m)
    have hpow : 4 ^ m * D 1 ≤ D (parityIdx ε m) := calc
      4 ^ m * D 1 ≤ 4 ^ (2 * m + t) * D 1 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ D (1 + (2 * m + t)) := pow_four_mul_le_of_step hD_four 1 (2 * m + t)
      _ = D (parityIdx ε m) := by rw [← add_assoc, ← ht]
    have hpow_real : (4 : ℝ) ^ m * (D 1 : ℝ) ≤ (D (parityIdx ε m) : ℝ) := by exact_mod_cast hpow
    calc
      (D (parityIdx ε m) : ℝ)⁻¹ ≤ ((4 : ℝ) ^ m * (D 1 : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) hpow_real
      _ = (D 1 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ m := by rw [mul_inv, inv_pow, mul_comm]
  · positivity

private lemma summable_cantorTerm {D : ℕ → ℕ} (hD_pos : ∀ j : ℕ, 0 < D j)
    (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1)) (ε : Fin 2) (ω : ℕ → Bool) :
    Summable (cantorTerm D ε ω) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg hD_pos ε ω) (cantorTerm_le hD_pos hD_four ε ω)
    ((summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _)

private lemma cantorSeries_nonneg {D : ℕ → ℕ} (hD_pos : ∀ j : ℕ, 0 < D j) (ε : Fin 2)
    (ω : ℕ → Bool) : 0 ≤ cantorSeries D ε ω :=
  tsum_nonneg (cantorTerm_nonneg hD_pos ε ω)

private lemma cantorSeries_le_two_div_D1 {D : ℕ → ℕ} (hD_pos : ∀ j : ℕ, 0 < D j)
    (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1)) (ε : Fin 2) (ω : ℕ → Bool) :
    cantorSeries D ε ω ≤ 2 / (D 1 : ℝ) := by
  have hD1_pos : (0 : ℝ) < D 1 := by
    have := hD_pos 1
    positivity
  have hmaj : Summable (fun m : ℕ ↦ (D 1 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _
  calc
    cantorSeries D ε ω ≤ ∑' m : ℕ, (D 1 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ m :=
        (summable_cantorTerm hD_pos hD_four ε ω).tsum_le_tsum
          (cantorTerm_le hD_pos hD_four ε ω) hmaj
    _ = (D 1 : ℝ)⁻¹ * ∑' m : ℕ, ((4 : ℝ)⁻¹) ^ m := tsum_mul_left
    _ = (D 1 : ℝ)⁻¹ * (4 / 3) := by rw [tsum_four_inv]
    _ ≤ 2 / (D 1 : ℝ) := inv_mul_four_thirds_le_two_div hD1_pos

private lemma continuous_cantorMap {D : ℕ → ℕ} (hD_pos : ∀ j : ℕ, 0 < D j)
    (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1)) (ε : Fin 2) :
    Continuous (cantorMap D ε) := by
  refine continuous_quotient_mk'.comp ?_
  have hmaj : Summable (fun m : ℕ ↦ (D 1 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _
  refine continuous_tsum
    (fun m ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (D (parityIdx ε m) : ℝ)⁻¹ else 0)).comp (continuous_apply m))
    hmaj (fun m ω ↦ ?_)
  rw [Real.norm_of_nonneg (cantorTerm_nonneg hD_pos ε ω m)]
  exact cantorTerm_le hD_pos hD_four ε ω m

private lemma injective_cantorMap {D : ℕ → ℕ} (hD0 : D 0 = 1) (hD_pos : ∀ j : ℕ, 0 < D j)
    (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1)) (ε : Fin 2) :
    Function.Injective (cantorMap D ε) := by
  classical
  have hD1_ge : (4 : ℝ) ≤ (D 1 : ℝ) := by
    have h := hD_four 0
    rw [hD0] at h
    exact_mod_cast h
  have hΘ_half : ∀ ω : ℕ → Bool, cantorSeries D ε ω ≤ 1 / 2 := fun ω ↦ calc
    cantorSeries D ε ω ≤ 2 / (D 1 : ℝ) := cantorSeries_le_two_div_D1 hD_pos hD_four ε ω
    _ ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD1_ge
    _ = 1 / 2 := by norm_num
  intro ω ω' h_eq
  by_contra hne
  have hex : ∃ m : ℕ, ω m ≠ ω' m := Function.ne_iff.mp hne
  let m₀ : ℕ := Nat.find hex
  have hm₀_ne : ω m₀ ≠ ω' m₀ := Nat.find_spec hex
  have hm₀_lt : ∀ m < m₀, ω m = ω' m := fun m hm ↦ not_not.mp (Nat.find_min hex hm)
  let diff : ℕ → ℝ := fun m ↦ cantorTerm D ε ω m - cantorTerm D ε ω' m
  have hdiff_sum : Summable diff :=
    (summable_cantorTerm hD_pos hD_four ε ω).sub (summable_cantorTerm hD_pos hD_four ε ω')
  have hΘ_sub :
      cantorSeries D ε ω - cantorSeries D ε ω' = diff m₀ + ∑' t : ℕ, diff (t + (m₀ + 1)) := by
    change (∑' m : ℕ, _) - (∑' m : ℕ, _) = _
    rw [← (summable_cantorTerm hD_pos hD_four ε ω).tsum_sub
      (summable_cantorTerm hD_pos hD_four ε ω'),
      ← hdiff_sum.sum_add_tsum_nat_add (m₀ + 1), Finset.sum_range_succ]
    have hzero : ∑ m ∈ Finset.range m₀, diff m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [diff, cantorTerm, hm₀_lt m (Finset.mem_range.mp hm)]
    rw [hzero, zero_add]
  have hposD0 : (0 : ℝ) < D (parityIdx ε m₀) := by
    have := hD_pos (parityIdx ε m₀)
    positivity
  have hdiff_m0_abs : |diff m₀| = (D (parityIdx ε m₀) : ℝ)⁻¹ := by
    dsimp only [diff, cantorTerm]
    cases h1 : ω m₀ <;> cases h2 : ω' m₀
    · exact False.elim (hm₀_ne (h1.trans h2.symm))
    · simp [abs_of_pos (inv_pos.mpr hposD0)]
    · simp [abs_of_pos (inv_pos.mpr hposD0)]
    · exact False.elim (hm₀_ne (h1.trans h2.symm))
  have htail_le : ∀ t : ℕ,
      ‖diff (t + (m₀ + 1))‖ ≤ (16 * (D (parityIdx ε m₀) : ℝ))⁻¹ * ((4 : ℝ)⁻¹) ^ t := by
    intro t
    rw [Real.norm_eq_abs]
    have hidx : parityIdx ε (t + (m₀ + 1)) = parityIdx ε m₀ + (2 + 2 * t) := by
      have := parityIdx_add ε m₀ (t + 1)
      rw [show t + (m₀ + 1) = (t + 1) + m₀ by omega, this]
      omega
    have hD_step : 16 * 4 ^ t * D (parityIdx ε m₀) ≤ D (parityIdx ε (t + (m₀ + 1))) := by
      rw [hidx]
      calc
        16 * 4 ^ t * D (parityIdx ε m₀) ≤ 4 ^ (2 + 2 * t) * D (parityIdx ε m₀) := by
          refine Nat.mul_le_mul_right _ ?_
          calc
            16 * 4 ^ t = 4 ^ (2 + t) := by ring
            _ ≤ 4 ^ (2 + 2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ D (parityIdx ε m₀ + (2 + 2 * t)) :=
          pow_four_mul_le_of_step hD_four (parityIdx ε m₀) (2 + 2 * t)
    have hD_real :
        (16 : ℝ) * (4 : ℝ) ^ t * (D (parityIdx ε m₀) : ℝ) ≤
          (D (parityIdx ε (t + (m₀ + 1))) : ℝ) := by exact_mod_cast hD_step
    have hpos_t : (0 : ℝ) < D (parityIdx ε (t + (m₀ + 1))) := by
      have := hD_pos (parityIdx ε (t + (m₀ + 1)))
      positivity
    have habs : |diff (t + (m₀ + 1))| ≤ (D (parityIdx ε (t + (m₀ + 1))) : ℝ)⁻¹ := by
      dsimp only [diff, cantorTerm]
      cases ω (t + (m₀ + 1)) <;> cases ω' (t + (m₀ + 1)) <;>
        simp [(inv_pos.mpr hpos_t).le]
    calc
      |diff (t + (m₀ + 1))| ≤ (D (parityIdx ε (t + (m₀ + 1))) : ℝ)⁻¹ := habs
      _ ≤ ((16 : ℝ) * (4 : ℝ) ^ t * (D (parityIdx ε m₀) : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) hD_real
      _ = (16 * (D (parityIdx ε m₀) : ℝ))⁻¹ * ((4 : ℝ)⁻¹) ^ t := by
          rw [mul_right_comm, mul_inv, inv_pow]
  have htail_maj :
      Summable (fun t : ℕ ↦ (16 * (D (parityIdx ε m₀) : ℝ))⁻¹ * ((4 : ℝ)⁻¹) ^ t) :=
    (summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _
  have htail_norm_sum : Summable (fun t : ℕ ↦ ‖diff (t + (m₀ + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le htail_maj
  have htail_abs :
      |∑' t : ℕ, diff (t + (m₀ + 1))| ≤ (12 * (D (parityIdx ε m₀) : ℝ))⁻¹ := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∑' t : ℕ, diff (t + (m₀ + 1))‖
          ≤ ∑' t : ℕ, ‖diff (t + (m₀ + 1))‖ := norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' t : ℕ, (16 * (D (parityIdx ε m₀) : ℝ))⁻¹ * ((4 : ℝ)⁻¹) ^ t :=
          htail_norm_sum.tsum_le_tsum htail_le htail_maj
      _ = (16 * (D (parityIdx ε m₀) : ℝ))⁻¹ * ∑' t : ℕ, ((4 : ℝ)⁻¹) ^ t := tsum_mul_left
      _ = (16 * (D (parityIdx ε m₀) : ℝ))⁻¹ * (4 / 3) := by rw [tsum_four_inv]
      _ = (12 * (D (parityIdx ε m₀) : ℝ))⁻¹ := by ring
  have hdiff_pos : 0 < |cantorSeries D ε ω - cantorSeries D ε ω'| := by
    rw [hΘ_sub]
    have htri : |diff m₀| ≤ |diff m₀ + ∑' t : ℕ, diff (t + (m₀ + 1))| +
        |∑' t : ℕ, diff (t + (m₀ + 1))| := by
      simpa using abs_add_le (diff m₀ + ∑' t : ℕ, diff (t + (m₀ + 1)))
        (-(∑' t : ℕ, diff (t + (m₀ + 1))))
    have hinv_lt : (12 * (D (parityIdx ε m₀) : ℝ))⁻¹ < (D (parityIdx ε m₀) : ℝ)⁻¹ :=
      inv_strictAnti₀ hposD0 (by linarith)
    linarith [hdiff_m0_abs, htail_abs, htri]
  have hdiff_lt_one : |cantorSeries D ε ω - cantorSeries D ε ω'| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [cantorSeries_nonneg hD_pos ε ω, hΘ_half ω,
      cantorSeries_nonneg hD_pos ε ω', hΘ_half ω']
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq.mp h_eq
  simp only [zsmul_eq_mul, mul_one] at hz
  have habs_z : |(z : ℝ)| = |cantorSeries D ε ω - cantorSeries D ε ω'| := by
    have hsub : cantorSeries D ε ω - cantorSeries D ε ω' = -(z : ℝ) := by linarith
    rw [hsub, abs_neg]
  have hz_pos : (0 : ℤ) < |z| := by exact_mod_cast (habs_z ▸ hdiff_pos)
  have hz_lt : |z| < (1 : ℤ) := by exact_mod_cast (habs_z ▸ hdiff_lt_one)
  omega

private lemma isProbabilityMeasure_spectralMeas (D : ℕ → ℕ) (ε : Fin 2) :
    IsProbabilityMeasure (spectralMeas D ε) := by
  unfold spectralMeas
  infer_instance

private lemma nullSingletonClass_spectralMeas {D : ℕ → ℕ} (hD0 : D 0 = 1)
    (hD_pos : ∀ j : ℕ, 0 < D j) (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1)) (ε : Fin 2) :
    NullSingletonClass (spectralMeas D ε) := by
  refine ⟨fun t ↦ ?_⟩
  rw [spectralMeas, Measure.map_apply (continuous_cantorMap hD_pos hD_four ε).measurable
    (MeasurableSet.singleton t)]
  by_cases hmem : ∃ ω : ℕ → Bool, cantorMap D ε ω = t
  · rcases hmem with ⟨ω₀, rfl⟩
    have hpre : cantorMap D ε ⁻¹' {cantorMap D ε ω₀} = {ω₀} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ injective_cantorMap hD0 hD_pos hD_four ε h, fun h ↦ h ▸ rfl⟩
    rw [hpre]
    exact infinitePi_uniformBoolMeasure_singleton ω₀
  · push Not at hmem
    have hpre : cantorMap D ε ⁻¹' {t} = ∅ := by
      ext ω
      simp [hmem ω]
    rw [hpre, measure_empty]

private lemma support_spectralMeas_subset {D : ℕ → ℕ} (hD_pos : ∀ j : ℕ, 0 < D j)
    (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1)) (ε : Fin 2) :
    (spectralMeas D ε).support ⊆ Set.range (cantorMap D ε) := by
  have hclosed : IsClosed (Set.range (cantorMap D ε)) :=
    (isCompact_range (continuous_cantorMap hD_pos hD_four ε)).isClosed
  refine Measure.support_subset_of_isClosed hclosed ?_
  rw [mem_ae_iff, spectralMeas, Measure.map_apply
    (continuous_cantorMap hD_pos hD_four ε).measurable hclosed.isOpen_compl.measurableSet]
  have hpre : cantorMap D ε ⁻¹' (Set.range (cantorMap D ε))ᶜ = ∅ := by
    ext ω
    simp
  rw [hpre, measure_empty]

private lemma partSet_props {E : Set ℕ} {N : ℕ → ℕ} (hE_pos : ∀ r ∈ E, 0 < r)
    (hN0 : N 0 = 1) (hN_strict : StrictMono N)
    (hN_inter : ∀ j : ℕ, (E ∩ Set.Ico (N j) (N (j + 1))).Nonempty) :
    Disjoint (partSet E N 0) (partSet E N 1) ∧
    partSet E N 0 ∪ partSet E N 1 = E ∧
    ∀ ε : Fin 2, (partSet E N ε).Infinite := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro r ⟨_, hr0⟩ ⟨_, hr1⟩
    rw [mem_iUnion] at hr0 hr1
    rcases hr0 with ⟨k₀, hr0_lo, hr0_hi⟩
    rcases hr1 with ⟨k₁, hr1_lo, hr1_hi⟩
    simp only [Fin.val_zero, add_zero, Fin.val_one] at hr0_lo hr0_hi hr1_lo hr1_hi
    rcases le_or_gt (2 * k₀ + 1) (2 * k₁ + 1) with hle | hgt
    · have hN := hN_strict.monotone hle
      omega
    · have hN := hN_strict.monotone (show 2 * k₁ + 1 + 1 ≤ 2 * k₀ by omega)
      omega
  · have hcover : ∀ m r : ℕ, N 0 ≤ r → r < N m → ∃ j < m, r ∈ Set.Ico (N j) (N (j + 1)) := by
      intro m
      induction m with
      | zero => intro r hr0 hrm; omega
      | succ m ih =>
        intro r hr0 hrm
        rcases lt_or_ge r (N m) with hlt | hge
        · obtain ⟨j, hjm, hj⟩ := ih r hr0 hlt
          exact ⟨j, Nat.lt_succ_of_lt hjm, hj⟩
        · exact ⟨m, Nat.lt_succ_self m, hge, hrm⟩
    ext r
    refine ⟨fun h ↦ h.elim And.left And.left, fun hrE ↦ ?_⟩
    have hr0 : N 0 ≤ r := hN0 ▸ Nat.succ_le_of_lt (hE_pos r hrE)
    have hr_lt : r < N (r + 1) := (Nat.lt_succ_self r).trans_le (hN_strict.id_le (r + 1))
    obtain ⟨j, -, hj⟩ := hcover (r + 1) r hr0 hr_lt
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨hrE, mem_iUnion.mpr ⟨k, by simpa using hj⟩⟩
    · exact Or.inr ⟨hrE, mem_iUnion.mpr ⟨k, by simpa using hj⟩⟩
  · intro ε
    let wit : ℕ → ℕ := fun k ↦ (hN_inter (2 * k + ε.val)).some
    have hwit : ∀ k : ℕ, wit k ∈ E ∩ Set.Ico (N (2 * k + ε.val)) (N (2 * k + ε.val + 1)) :=
      fun k ↦ (hN_inter (2 * k + ε.val)).some_mem
    have hwit_strict : StrictMono wit := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have h1 : wit k < N (2 * k + ε.val + 1) := (hwit k).2.2
      have h2 : N (2 * (k + 1) + ε.val) ≤ wit (k + 1) := (hwit (k + 1)).2.1
      have hN : N (2 * k + ε.val + 1) ≤ N (2 * (k + 1) + ε.val) :=
        hN_strict.monotone (by omega)
      omega
    refine Set.infinite_of_injective_forall_mem hwit_strict.injective fun k ↦ ?_
    exact ⟨(hwit k).1, mem_iUnion.mpr ⟨k, (hwit k).2⟩⟩

private lemma spectralMeas_block_sup_le {E : Set ℕ} {D N : ℕ → ℕ}
    (hD_pos : ∀ j : ℕ, 0 < D j) (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1))
    (hN_strict : StrictMono N) (hD_dvd : ∀ j : ℕ, ∀ r ∈ E, N j ≤ r → D j ∣ r)
    (ε : Fin 2) (k r : ℕ)
    (hr : r ∈ E ∩ Set.Ico (N (2 * k + ε.val)) (N (2 * k + ε.val + 1))) :
    sSup ((fun t : UnitAddCircle ↦ ‖fourier (r : ℤ) t - 1‖ ^ 2) ''
      (spectralMeas D ε).support) ≤
      16 * Real.pi ^ 2 * (N (2 * k + ε.val + 1) : ℝ) ^ 2 /
        (D (2 * k + ε.val + 2) : ℝ) ^ 2 := by
  have _ : IsProbabilityMeasure (spectralMeas D ε) := isProbabilityMeasure_spectralMeas D ε
  have hsupp_ne : (spectralMeas D ε).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  let j : ℕ := 2 * k + ε.val
  rcases hr with ⟨hrE, hr_lo, hr_hi⟩
  refine csSup_le (hsupp_ne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨ω, rfl⟩ := support_spectralMeas_subset hD_pos hD_four ε ht
  have hsplit := ((summable_cantorTerm hD_pos hD_four ε ω).sum_add_tsum_nat_add (k + ε.val)).symm
  have hinit_int : ∃ q : ℤ,
      (r : ℝ) * (∑ m ∈ Finset.range (k + ε.val), cantorTerm D ε ω m) = (q : ℝ) := by
    have hmem_int : ∀ m ∈ Finset.range (k + ε.val),
        ∃ qm : ℤ, (r : ℝ) * cantorTerm D ε ω m = (qm : ℝ) := by
      intro m hm
      rw [Finset.mem_range] at hm
      dsimp only [cantorTerm]
      split_ifs
      · have hidx_le : parityIdx ε m ≤ j := by
          have := ε.isLt
          simp only [parityIdx, j]
          omega
        obtain ⟨c, hc⟩ := hD_dvd (parityIdx ε m) r hrE ((hN_strict.monotone hidx_le).trans hr_lo)
        refine ⟨(c : ℤ), ?_⟩
        have hD_ne : (D (parityIdx ε m) : ℝ) ≠ 0 := by exact_mod_cast (hD_pos (parityIdx ε m)).ne'
        rw [hc]
        push_cast
        field_simp [hD_ne]
      · exact ⟨0, by simp⟩
    choose qf hqf using hmem_int
    refine ⟨∑ m ∈ (Finset.range (k + ε.val)).attach, qf m.1 m.2, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (k + ε.val))]
    push_cast
    exact Finset.sum_congr rfl fun m _ ↦ hqf m.1 m.2
  obtain ⟨q, hq⟩ := hinit_int
  let u : ℝ := (r : ℝ) * ∑' s : ℕ, cantorTerm D ε ω (s + (k + ε.val))
  have hu_nonneg : 0 ≤ u :=
    mul_nonneg (Nat.cast_nonneg r)
      (tsum_nonneg fun s ↦ cantorTerm_nonneg hD_pos ε ω (s + (k + ε.val)))
  have hmod_eq : (((r : ℝ) * cantorSeries D ε ω : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
    have hmul : (r : ℝ) * cantorSeries D ε ω = (q : ℝ) + u := by
      change (r : ℝ) * ∑' m : ℕ, cantorTerm D ε ω m = (q : ℝ) + u
      rw [hsplit, mul_add, hq]
    rw [hmul]
    exact coe_intCast_add_unitAddCircle q u
  have hDj_pos : (0 : ℝ) < D (j + 2) := by
    have := hD_pos (j + 2)
    positivity
  have htail_le : (∑' s : ℕ, cantorTerm D ε ω (s + (k + ε.val))) ≤ 2 / (D (j + 2) : ℝ) := by
    have hle_s : ∀ s : ℕ,
        cantorTerm D ε ω (s + (k + ε.val)) ≤ (D (j + 2) : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ s := by
      intro s
      dsimp only [cantorTerm]
      split_ifs
      · rw [parityIdx_shift ε k s]
        have hDs : 4 ^ s * D (j + 2) ≤ D (j + 2 + 2 * s) := calc
          4 ^ s * D (j + 2) ≤ 4 ^ (2 * s) * D (j + 2) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ ≤ D (j + 2 + 2 * s) := pow_four_mul_le_of_step hD_four (j + 2) (2 * s)
        have hDs_real : (4 : ℝ) ^ s * (D (j + 2) : ℝ) ≤ (D (j + 2 + 2 * s) : ℝ) := by
          exact_mod_cast hDs
        calc
          (D (j + 2 + 2 * s) : ℝ)⁻¹ ≤ ((4 : ℝ) ^ s * (D (j + 2) : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) hDs_real
          _ = (D (j + 2) : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ s := by rw [mul_inv, inv_pow, mul_comm]
      · positivity
    have hmaj_s : Summable (fun s : ℕ ↦ (D (j + 2) : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ s) :=
      (summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _
    have hsum_s : Summable (fun s : ℕ ↦ cantorTerm D ε ω (s + (k + ε.val))) :=
      (summable_cantorTerm hD_pos hD_four ε ω).comp_injective (add_left_injective (k + ε.val))
    calc
      (∑' s : ℕ, cantorTerm D ε ω (s + (k + ε.val)))
          ≤ ∑' s : ℕ, (D (j + 2) : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ s := hsum_s.tsum_le_tsum hle_s hmaj_s
      _ = (D (j + 2) : ℝ)⁻¹ * ∑' s : ℕ, ((4 : ℝ)⁻¹) ^ s := tsum_mul_left
      _ = (D (j + 2) : ℝ)⁻¹ * (4 / 3) := by rw [tsum_four_inv]
      _ ≤ 2 / (D (j + 2) : ℝ) := inv_mul_four_thirds_le_two_div hDj_pos
  have hnorm : ‖fourier (r : ℤ) (cantorMap D ε ω) - 1‖ ≤
      4 * Real.pi * (N (j + 1) : ℝ) / (D (j + 2) : ℝ) := by
    rw [cantorMap, fourier_natCast_coe, hmod_eq]
    have hr_le : (r : ℝ) ≤ (N (j + 1) : ℝ) := by exact_mod_cast hr_hi.le
    calc
      ‖fourier 1 (u : UnitAddCircle) - 1‖
          ≤ 2 * Real.pi * |u| := norm_fourier_one_coe_sub_one_le u
      _ = 2 * Real.pi * ((r : ℝ) * ∑' s : ℕ, cantorTerm D ε ω (s + (k + ε.val))) := by
          rw [abs_of_nonneg hu_nonneg]
      _ ≤ 2 * Real.pi * ((N (j + 1) : ℝ) * (2 / (D (j + 2) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hr_le htail_le
            (tsum_nonneg fun s ↦ cantorTerm_nonneg hD_pos ε ω (s + (k + ε.val))) (by positivity)
      _ = 4 * Real.pi * (N (j + 1) : ℝ) / (D (j + 2) : ℝ) := by ring
  have hsq := sq_le_sq'
    (by linarith [norm_nonneg (fourier (r : ℤ) (cantorMap D ε ω) - 1)]) hnorm
  calc
    ‖fourier (r : ℤ) (cantorMap D ε ω) - 1‖ ^ 2
        ≤ (4 * Real.pi * (N (j + 1) : ℝ) / (D (j + 2) : ℝ)) ^ 2 := hsq
    _ = 16 * Real.pi ^ 2 * (N (j + 1) : ℝ) ^ 2 / (D (j + 2) : ℝ) ^ 2 := by ring

private lemma spectralMeas_summable_and_tsum_lt {E : Set ℕ} {D N : ℕ → ℕ} {η : ℝ}
    (hη : 0 < η) (hN0 : N 0 = 1) (hD_pos : ∀ j : ℕ, 0 < D j)
    (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1))
    (hD_err : ∀ j : ℕ, 16 * Real.pi ^ 2 * (N j : ℝ) ^ 3 / (D (j + 1) : ℝ) ^ 2 <
      η * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
    (hN_strict : StrictMono N) (hD_dvd : ∀ j : ℕ, ∀ r ∈ E, N j ≤ r → D j ∣ r) (ε : Fin 2) :
    Summable (fun r : (partSet E N ε ∪ {1} : Set ℕ) ↦
      sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) ''
        (spectralMeas D ε).support)) ∧
    (∑' r : (partSet E N ε ∪ {1} : Set ℕ),
      sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) ''
        (spectralMeas D ε).support)) < η := by
  classical
  let νε := spectralMeas D ε
  have _ : IsProbabilityMeasure νε := isProbabilityMeasure_spectralMeas D ε
  have hsupp_ne : νε.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero νε)
  let g : ℕ → ℝ := fun r ↦
    sSup ((fun t : UnitAddCircle ↦ ‖fourier (r : ℤ) t - 1‖ ^ 2) '' νε.support)
  have hg_nonneg : ∀ r : ℕ, 0 ≤ g r := by
    intro r
    obtain ⟨t₀, ht₀⟩ := hsupp_ne
    exact (sq_nonneg _).trans (le_csSup (bddAbove_fourier_sq_support νε r) ⟨t₀, ht₀, rfl⟩)
  have hg_one_lt : g 1 < η / 2 := by
    have hub : ∀ y ∈ (fun t : UnitAddCircle ↦ ‖fourier (1 : ℤ) t - 1‖ ^ 2) '' νε.support,
        y ≤ 16 * Real.pi ^ 2 / (D 1 : ℝ) ^ 2 := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨ω, rfl⟩ := support_spectralMeas_subset hD_pos hD_four ε ht
      have h1 : ‖fourier 1 (cantorMap D ε ω) - 1‖ ≤ 4 * Real.pi / (D 1 : ℝ) := calc
        ‖fourier 1 (cantorMap D ε ω) - 1‖
            ≤ 2 * Real.pi * |cantorSeries D ε ω| := norm_fourier_one_coe_sub_one_le _
        _ = 2 * Real.pi * cantorSeries D ε ω := by
            rw [abs_of_nonneg (cantorSeries_nonneg hD_pos ε ω)]
        _ ≤ 2 * Real.pi * (2 / (D 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (cantorSeries_le_two_div_D1 hD_pos hD_four ε ω)
              (by positivity)
        _ = 4 * Real.pi / (D 1 : ℝ) := by ring
      have hsq := sq_le_sq' (by linarith [norm_nonneg (fourier 1 (cantorMap D ε ω) - 1)]) h1
      calc
        ‖fourier (1 : ℤ) (cantorMap D ε ω) - 1‖ ^ 2 ≤ (4 * Real.pi / (D 1 : ℝ)) ^ 2 := hsq
        _ = 16 * Real.pi ^ 2 / (D 1 : ℝ) ^ 2 := by ring
    have hsup_le : g 1 ≤ 16 * Real.pi ^ 2 / (D 1 : ℝ) ^ 2 := csSup_le (hsupp_ne.image _) hub
    have herr0 := hD_err 0
    simp only [hN0, Nat.cast_one, one_pow, mul_one, zero_add, zpow_neg, zpow_one] at herr0
    linarith
  let Fblk : ℕ → Finset ℕ := fun k ↦
    (Finset.Ico (N (2 * k + ε.val)) (N (2 * k + ε.val + 1))).filter (· ∈ E)
  have hFblk_disj : ∀ s : Set ℕ, s.PairwiseDisjoint Fblk := by
    intro s k₁ _ k₂ _ hk
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Fblk, Finset.mem_filter, Finset.mem_Ico] at hr1 hr2
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hN := hN_strict.monotone (show 2 * k₁ + ε.val + 1 ≤ 2 * k₂ + ε.val by omega)
      omega
    · have hN := hN_strict.monotone (show 2 * k₂ + ε.val + 1 ≤ 2 * k₁ + ε.val by omega)
      omega
  have hFblk_sum_lt : ∀ k : ℕ, (∑ r ∈ Fblk k, g r) < η * ((2 : ℝ)⁻¹) ^ (k + 2) := by
    intro k
    let j : ℕ := 2 * k + ε.val
    have hcard_le : (Fblk k).card ≤ N (j + 1) := by
      have hsub : Fblk k ⊆ Finset.range (N (j + 1)) := fun r hr ↦ by
        simp only [Fblk, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hr ⊢
        exact hr.1.2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsum_le :
        (∑ r ∈ Fblk k, g r) ≤ 16 * Real.pi ^ 2 * (N (j + 1) : ℝ) ^ 3 / (D (j + 2) : ℝ) ^ 2 := calc
      (∑ r ∈ Fblk k, g r)
          ≤ ∑ _r ∈ Fblk k, (16 * Real.pi ^ 2 * (N (j + 1) : ℝ) ^ 2 / (D (j + 2) : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            simp only [Fblk, Finset.mem_filter, Finset.mem_Ico] at hr
            exact spectralMeas_block_sup_le hD_pos hD_four hN_strict hD_dvd ε k r ⟨hr.2, hr.1⟩
      _ = ((Fblk k).card : ℝ) *
            (16 * Real.pi ^ 2 * (N (j + 1) : ℝ) ^ 2 / (D (j + 2) : ℝ) ^ 2) := by simp
      _ ≤ (N (j + 1) : ℝ) *
            (16 * Real.pi ^ 2 * (N (j + 1) : ℝ) ^ 2 / (D (j + 2) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = 16 * Real.pi ^ 2 * (N (j + 1) : ℝ) ^ 3 / (D (j + 2) : ℝ) ^ 2 := by ring
    have herr_j := hD_err (j + 1)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at herr_j
    have hpow_le : ((2 : ℝ)⁻¹) ^ (j + 2) ≤ ((2 : ℝ)⁻¹) ^ (k + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (hsum_le.trans_lt herr_j).trans_le (mul_le_mul_of_nonneg_left hpow_le hη.le)
  have hgeom_base : Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_half : Summable (fun k : ℕ ↦ η * ((2 : ℝ)⁻¹) ^ (k + 2)) :=
    (hgeom_base.mul_left (η / 4)).congr fun k ↦ by ring
  have hgeom_tsum : (∑' k : ℕ, η * ((2 : ℝ)⁻¹) ^ (k + 2)) = η / 2 := by
    have hcongr : (fun k : ℕ ↦ η * ((2 : ℝ)⁻¹) ^ (k + 2)) =
        fun k : ℕ ↦ (η / 4) * ((2 : ℝ)⁻¹) ^ k := funext fun k ↦ by ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hFblk_sum : Summable (fun k : ℕ ↦ ∑ r ∈ Fblk k, g r) :=
    Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun r _ ↦ hg_nonneg r)
      (fun k ↦ (hFblk_sum_lt k).le) hgeom_half
  have hFblk_tsum_lt : (∑' k : ℕ, ∑ r ∈ Fblk k, g r) < η / 2 :=
    (hFblk_sum.tsum_lt_tsum (i := 0) (fun k ↦ (hFblk_sum_lt k).le) (hFblk_sum_lt 0)
      hgeom_half).trans_eq hgeom_tsum
  have hQ_finset_le : ∀ s : Finset (partSet E N ε ∪ {1} : Set ℕ),
      (∑ x ∈ s, g x.1) ≤ g 1 + ∑' k : ℕ, ∑ r ∈ Fblk k, g r := by
    intro s
    let S : Finset ℕ := s.image Subtype.val
    rw [show (∑ x ∈ s, g x.1) = ∑ r ∈ S, g r from
      (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm]
    have hS_split : (∑ r ∈ S, g r) ≤ g 1 + ∑ r ∈ S.erase 1, g r := by
      by_cases h1 : 1 ∈ S
      · rw [← Finset.add_sum_erase S g h1]
      · rw [Finset.erase_eq_of_notMem h1]
        linarith [hg_nonneg 1]
    let Kmax : ℕ := S.sup id
    have hS_sub : S.erase 1 ⊆ (Finset.range (Kmax + 1)).biUnion Fblk := by
      intro r hr
      have hrS : r ∈ S := Finset.mem_of_mem_erase hr
      have hr_ne1 : r ≠ 1 := Finset.ne_of_mem_erase hr
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hrS
      have hxC : x.1 ∈ partSet E N ε :=
        x.2.resolve_right fun hx1 ↦ hr_ne1 (mem_singleton_iff.mp hx1)
      rcases hxC with ⟨hxE, hxU⟩
      rw [mem_iUnion] at hxU
      rcases hxU with ⟨k, hx_lo, hx_hi⟩
      have hx_le_K : x.1 ≤ Kmax := Finset.le_sup (f := id) hrS
      have h2k_le : 2 * k + ε.val ≤ Kmax :=
        (hN_strict.id_le (2 * k + ε.val)).trans (hx_lo.trans hx_le_K)
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Fblk, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hx_lo, hx_hi⟩, hxE⟩
    have hbiU : (∑ r ∈ S.erase 1, g r) ≤ ∑' k : ℕ, ∑ r ∈ Fblk k, g r := calc
      (∑ r ∈ S.erase 1, g r)
          ≤ ∑ r ∈ (Finset.range (Kmax + 1)).biUnion Fblk, g r :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun r _ _ ↦ hg_nonneg r)
      _ = ∑ k ∈ Finset.range (Kmax + 1), ∑ r ∈ Fblk k, g r :=
            Finset.sum_biUnion (hFblk_disj _)
      _ ≤ ∑' k : ℕ, ∑ r ∈ Fblk k, g r :=
            hFblk_sum.sum_le_tsum _ (fun k _ ↦ Finset.sum_nonneg fun r _ ↦ hg_nonneg r)
    linarith
  have hQ_sum : Summable (fun r : (partSet E N ε ∪ {1} : Set ℕ) ↦ g r.1) :=
    summable_of_sum_le (fun r ↦ hg_nonneg r.1) hQ_finset_le
  have hQ_tsum_lt : (∑' r : (partSet E N ε ∪ {1} : Set ℕ), g r.1) < η := by
    have hle := hQ_sum.tsum_le_of_sum_le hQ_finset_le
    linarith
  exact ⟨hQ_sum, hQ_tsum_lt⟩

private lemma unifApproxSeq_spec {E : Set ℕ} {D N : ℕ → ℕ} (hN0 : N 0 = 1)
    (hD_pos : ∀ j : ℕ, 0 < D j) (hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1))
    (hD_two_pow : ∀ j : ℕ, 2 ^ (j + 1) * N j ≤ D (j + 1))
    (hN_strict : StrictMono N) (hD_dvd : ∀ j : ℕ, ∀ r ∈ E, N j ≤ r → D j ∣ r) (ε : Fin 2) :
    (∀ k : ℕ, ‖unifApproxSeq D ε k‖ = 1) ∧
    (∀ k : ℕ, unifApproxSeq D ε k ≠ 1) ∧
    (∀ k : ℕ, BddAbove ((fun r : ℕ ↦ ‖unifApproxSeq D ε k ^ r - 1‖) '' (partSet E N ε ∪ {1}))) ∧
    Tendsto (unifApproxSeq D ε) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖unifApproxSeq D ε k ^ r - 1‖) ''
      (partSet E N ε ∪ {1}))) atTop (𝓝 0) := by
  let Cε := partSet E N ε
  let lam := unifApproxSeq D ε
  have hnorm : ∀ k : ℕ, ‖lam k‖ = 1 := fun _ ↦ Circle.norm_coe _
  have hne : ∀ k : ℕ, lam k ≠ 1 := by
    intro k h_eq
    let J : ℕ := 2 * (k + 1) + ε.val
    have hDJ_ge : 4 ≤ D J := by
      have h1 := hD_four (2 * k + 1 + ε.val)
      have h2 := hD_pos (2 * k + 1 + ε.val)
      have heqJ : 2 * k + 1 + ε.val + 1 = J := by omega
      rw [heqJ] at h1
      omega
    have htoCircle :
        AddCircle.toCircle ((1 / (D J : ℝ) : ℝ) : UnitAddCircle) =
          AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) :=
      Subtype.ext (by simpa [lam, unifApproxSeq, J, fourier_one] using h_eq)
    have hzero := AddCircle.injective_toCircle one_ne_zero htoCircle
    obtain ⟨z, hz⟩ := QuotientAddGroup.eq.mp hzero
    simp only [zsmul_eq_mul, mul_one, add_zero] at hz
    have hDJ_real : (4 : ℝ) ≤ (D J : ℝ) := by exact_mod_cast hDJ_ge
    have hz_eq : -(z : ℝ) = 1 / (D J : ℝ) := by linarith
    have hz_pos : (0 : ℝ) < -(z : ℝ) := by rw [hz_eq]; positivity
    have hz_lt : -(z : ℝ) < 1 := by rw [hz_eq, div_lt_one (by positivity)]; linarith
    have hz_int_pos : (0 : ℤ) < -z := by exact_mod_cast hz_pos
    have hz_int_lt : -z < (1 : ℤ) := by exact_mod_cast hz_lt
    omega
  have hbdd : ∀ k : ℕ, BddAbove ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' (Cε ∪ {1})) := by
    intro k
    refine ⟨2, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    calc
      ‖lam k ^ r - 1‖ ≤ ‖lam k ^ r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖lam k‖ ^ r + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hnorm k, one_pow]; norm_num
  have hunif : ∀ (k r : ℕ), r ∈ Cε ∪ {1} → ‖lam k ^ r - 1‖ ≤ 2 * Real.pi * ((2 : ℝ)⁻¹) ^ k := by
    intro k r hr
    let J : ℕ := 2 * (k + 1) + ε.val
    have hJ_pos : 1 ≤ J := by omega
    have hDJ_pos : (0 : ℝ) < D J := by
      have := hD_pos J
      positivity
    have hpow_eq : lam k ^ r = fourier 1 (((r : ℝ) / (D J : ℝ) : ℝ) : UnitAddCircle) := by
      dsimp only [lam, unifApproxSeq]
      rw [← fourier_natCast_eq_pow, fourier_natCast_coe]
      congr 2
      ring
    have hstep_r : ‖lam k ^ r - 1‖ ≤ 2 * Real.pi * ((N (J - 1) : ℝ) / (D J : ℝ)) := by
      rw [hpow_eq]
      rcases hr with ⟨hrE, hrU⟩ | hr1
      · rw [mem_iUnion] at hrU
        rcases hrU with ⟨m, hr_lo, hr_hi⟩
        rcases le_or_gt J (2 * m + ε.val) with hJle | hJgt
        · obtain ⟨q, hq⟩ := hD_dvd J r hrE ((hN_strict.monotone hJle).trans hr_lo)
          have hdiv_int : (r : ℝ) / (D J : ℝ) = ((q : ℤ) : ℝ) + 0 := by
            rw [hq]
            push_cast
            rw [mul_div_cancel_left₀ (q : ℝ) hDJ_pos.ne', add_zero]
          rw [hdiv_int, coe_intCast_add_unitAddCircle, QuotientAddGroup.mk_zero,
            fourier_eval_zero, sub_self, norm_zero]
          positivity
        · have hr_lt : r < N (J - 1) :=
            hr_hi.trans_le (hN_strict.monotone (show 2 * m + ε.val + 1 ≤ J - 1 by omega))
          have hr_real : (r : ℝ) ≤ (N (J - 1) : ℝ) := by exact_mod_cast hr_lt.le
          calc
            ‖fourier 1 (((r : ℝ) / (D J : ℝ) : ℝ) : UnitAddCircle) - 1‖
                ≤ 2 * Real.pi * |(r : ℝ) / (D J : ℝ)| := norm_fourier_one_coe_sub_one_le _
            _ = 2 * Real.pi * ((r : ℝ) / (D J : ℝ)) := by
                rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg r) hDJ_pos.le)]
            _ ≤ 2 * Real.pi * ((N (J - 1) : ℝ) / (D J : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_real hDJ_pos.le)
                  (by positivity)
      · rw [mem_singleton_iff.mp hr1, Nat.cast_one]
        have hN_ge_one : (1 : ℝ) ≤ (N (J - 1) : ℝ) := by
          have : N 0 ≤ N (J - 1) := hN_strict.monotone (Nat.zero_le _)
          rw [hN0] at this
          exact_mod_cast this
        calc
          ‖fourier 1 ((1 / (D J : ℝ) : ℝ) : UnitAddCircle) - 1‖
              ≤ 2 * Real.pi * |1 / (D J : ℝ)| := norm_fourier_one_coe_sub_one_le _
          _ = 2 * Real.pi * (1 / (D J : ℝ)) := by rw [abs_of_nonneg (by positivity)]
          _ ≤ 2 * Real.pi * ((N (J - 1) : ℝ) / (D J : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN_ge_one hDJ_pos.le)
                (by positivity)
    have htwo_J : (2 : ℝ) ^ J * (N (J - 1) : ℝ) ≤ (D J : ℝ) := by
      have h := hD_two_pow (J - 1)
      rw [Nat.sub_add_cancel hJ_pos] at h
      exact_mod_cast h
    have hratio : (N (J - 1) : ℝ) / (D J : ℝ) ≤ ((2 : ℝ)⁻¹) ^ k := calc
      (N (J - 1) : ℝ) / (D J : ℝ) ≤ ((2 : ℝ) ^ J)⁻¹ := by
          rw [div_le_iff₀ hDJ_pos]
          calc
            (N (J - 1) : ℝ) = ((2 : ℝ) ^ J)⁻¹ * ((2 : ℝ) ^ J * (N (J - 1) : ℝ)) := by field_simp
            _ ≤ ((2 : ℝ) ^ J)⁻¹ * (D J : ℝ) := mul_le_mul_of_nonneg_left htwo_J (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ J := by rw [inv_pow]
      _ ≤ ((2 : ℝ)⁻¹) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hstep_r.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
  have hpow_zero : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hrhs : Tendsto (fun k : ℕ ↦ 2 * Real.pi * ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa using hpow_zero.const_mul (2 * Real.pi)
  have h1_mem : (1 : ℕ) ∈ Cε ∪ {1} := Or.inr (mem_singleton 1)
  have hsup_tendsto :
      Tendsto (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' (Cε ∪ {1}))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun k ↦ (norm_nonneg _).trans (le_csSup (hbdd k) ⟨1, h1_mem, rfl⟩))
      (fun k ↦ csSup_le ⟨_, ⟨1, h1_mem, rfl⟩⟩ ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact hunif k r hr
  have hlam_tendsto : Tendsto lam atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hunif k 1 h1_mem)
  exact ⟨hnorm, hne, hbdd, hlam_tendsto, hsup_tendsto⟩

end CantorFromSeq

private lemma exists_unbounded_cofinite_divisor {E : Set ℕ} (hE_inf : E.Infinite)
    (hE_gcd : HasTailGcdAtTop E) (M : ℕ) :
    ∃ D : ℕ, M ≤ D ∧ 0 < D ∧ {r ∈ E | ¬ (D ∣ r)}.Finite := by
  rw [hasTailGcdAtTop_iff] at hE_gcd
  obtain ⟨N₀, hN₀⟩ := hE_gcd (max M 1)
  let D : ℕ := natSetGcd {r ∈ E | N₀ ≤ r}
  have hM : max M 1 ≤ D := hN₀ N₀ le_rfl
  refine ⟨D, (le_max_left M 1).trans hM, zero_lt_one.trans_le ((le_max_right M 1).trans hM), ?_⟩
  have hdvd := natSetGcd_dvd (exists_pos_mem_tail_of_infinite hE_inf N₀)
  refine (Set.finite_lt_nat N₀).subset fun r ⟨hrE, hndvd⟩ ↦ ?_
  rw [Set.mem_ofPred_eq]
  by_contra! hge
  exact hndvd (hdvd r ⟨hrE, hge⟩)

private lemma exists_next_D_and_N {E : Set ℕ} (hE_inf : E.Infinite) (hE_gcd : HasTailGcdAtTop E)
    {η : ℝ} (hη : 0 < η) (j D_prev N_prev : ℕ) :
    ∃ p : ℕ × ℕ,
      0 < p.1 ∧ 4 * D_prev ≤ p.1 ∧ 2 ^ (j + 1) * N_prev ≤ p.1 ∧
      16 * Real.pi ^ 2 * (N_prev : ℝ) ^ 3 / (p.1 : ℝ) ^ 2 <
        η * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ∧
      N_prev < p.2 ∧ (∀ r ∈ E, p.2 ≤ r → p.1 ∣ r) ∧ (E ∩ Set.Ico N_prev p.2).Nonempty := by
  let Y : ℝ := η * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))
  have hY_pos : 0 < Y := by positivity
  let X : ℝ := 16 * Real.pi ^ 2 * (N_prev : ℝ) ^ 3
  let M : ℕ := max (max (4 * D_prev) (2 ^ (j + 1) * N_prev)) (Nat.ceil (X / Y) + 1)
  obtain ⟨D, hMD, hD_pos, hD_fin⟩ := exists_unbounded_cofinite_divisor hE_inf hE_gcd M
  obtain ⟨B₁, hB₁⟩ := hD_fin.bddAbove
  obtain ⟨r_wit, hr_wit_E, hr_wit_not_lt⟩ := (hE_inf.sdiff (Set.finite_lt_nat N_prev)).nonempty
  rw [Set.mem_ofPred_eq, not_lt] at hr_wit_not_lt
  let N_next : ℕ := max (B₁ + 1) (r_wit + 1)
  refine ⟨(D, N_next), hD_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hMD
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans hMD
  · have hceil_le : Nat.ceil (X / Y) + 1 ≤ D := (le_max_right _ _).trans hMD
    have hD_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    have hD_sq : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have hXY_lt : X / Y < (D : ℝ) ^ 2 :=
      calc
        X / Y ≤ (Nat.ceil (X / Y) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil (X / Y) : ℝ) + 1 := lt_add_one _
        _ ≤ (D : ℝ) := by exact_mod_cast hceil_le
        _ ≤ (D : ℝ) ^ 2 := hD_sq
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hY_pos).mp hXY_lt]
  · exact hr_wit_not_lt.trans_lt ((Nat.lt_succ_self r_wit).trans_le (le_max_right _ _))
  · intro r hrE hrN
    by_contra hndvd
    have hr_le : r ≤ B₁ := hB₁ ⟨hrE, hndvd⟩
    have hB_le : B₁ + 1 ≤ r := (le_max_left _ _).trans hrN
    omega
  · exact ⟨r_wit, hr_wit_E, hr_wit_not_lt, (Nat.lt_succ_self r_wit).trans_le (le_max_right _ _)⟩

private noncomputable def buildDNSeq {E : Set ℕ} (hE_inf : E.Infinite) (hE_gcd : HasTailGcdAtTop E)
    {η : ℝ} (hη : 0 < η) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 =>
      let prev := buildDNSeq hE_inf hE_gcd hη j
      Classical.choose (exists_next_D_and_N hE_inf hE_gcd hη j prev.1 prev.2)

/-- **Alternating-interval continuous Cantor spectral measures.**
Given an infinite subset $E \subseteq \mathbb{N}_{> 0}$ satisfying `HasTailGcdAtTop E` and any
$\eta > 0$, there exist a partition $E = C_0 \sqcup C_1$ into two infinite sets, continuous
(atomless, i.e. `NullSingletonClass`) Borel probability measures $\nu_0, \nu_1$ on `UnitAddCircle`,
and unit complex sequences $\lambda_{\varepsilon, k} \neq 1$ ($\varepsilon \in \{0, 1\}$) such that
for each $\varepsilon$:
- $\sum_{r \in C_\varepsilon \cup \{1\}} \sup_{t \in \mathrm{supp}(\nu_\varepsilon)}
  |\mathrm{e}(r t) - 1|^2 < \eta$ (with summability and bounded-above support image),
- $\sum_{r \in C_\varepsilon \cup \{1\}} \int_{\mathbb{T}} |\mathrm{e}(r t) - 1|^2
  \,\mathrm{d}\nu_\varepsilon(t) < \eta$,
- $\lambda_{\varepsilon, k} \to 1$ and
  $\sup_{r \in C_\varepsilon \cup \{1\}} |\lambda_{\varepsilon, k}^r - 1| \to 0$ as
  $k \to \infty$. -/
theorem exists_partition_and_spectral_measures {E : Set ℕ} (hE_pos : ∀ r ∈ E, 0 < r)
    (hE_inf : E.Infinite) (hE_gcd : HasTailGcdAtTop E) {η : ℝ} (hη : 0 < η) :
    ∃ (C : Fin 2 → Set ℕ) (ν : Fin 2 → Measure UnitAddCircle) (lam : Fin 2 → ℕ → ℂ),
      Disjoint (C 0) (C 1) ∧
      C 0 ∪ C 1 = E ∧
      (∀ ε : Fin 2, (C ε).Infinite) ∧
      (∀ ε : Fin 2, IsProbabilityMeasure (ν ε)) ∧
      (∀ ε : Fin 2, NullSingletonClass (ν ε)) ∧
      (∀ (ε : Fin 2) (r : ℕ),
        BddAbove ((fun t : UnitAddCircle ↦ ‖fourier (r : ℤ) t - 1‖ ^ 2) '' (ν ε).support)) ∧
      (∀ ε : Fin 2,
        Summable (fun r : (C ε ∪ {1} : Set ℕ) ↦
          sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) '' (ν ε).support))) ∧
      (∀ ε : Fin 2,
        (∑' r : (C ε ∪ {1} : Set ℕ),
          sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) '' (ν ε).support)) < η) ∧
      (∀ ε : Fin 2,
        (∑' r : (C ε ∪ {1} : Set ℕ),
          ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂(ν ε))) <
            ENNReal.ofReal η) ∧
      (∀ (ε : Fin 2) (k : ℕ), ‖lam ε k‖ = 1) ∧
      (∀ (ε : Fin 2) (k : ℕ), lam ε k ≠ 1) ∧
      (∀ (ε : Fin 2) (k : ℕ),
        BddAbove ((fun r : ℕ ↦ ‖lam ε k ^ r - 1‖) '' (C ε ∪ {1}))) ∧
      (∀ ε : Fin 2, Tendsto (lam ε) atTop (𝓝 1)) ∧
      (∀ ε : Fin 2,
        Tendsto (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖lam ε k ^ r - 1‖) '' (C ε ∪ {1})))
          atTop (𝓝 0)) := by
  let D : ℕ → ℕ := fun j ↦ (buildDNSeq hE_inf hE_gcd hη j).1
  let N : ℕ → ℕ := fun j ↦ (buildDNSeq hE_inf hE_gcd hη j).2
  have hstep : ∀ j : ℕ,
      0 < D (j + 1) ∧ 4 * D j ≤ D (j + 1) ∧ 2 ^ (j + 1) * N j ≤ D (j + 1) ∧
      16 * Real.pi ^ 2 * (N j : ℝ) ^ 3 / (D (j + 1) : ℝ) ^ 2 <
        η * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ∧
      N j < N (j + 1) ∧ (∀ r ∈ E, N (j + 1) ≤ r → D (j + 1) ∣ r) ∧
      (E ∩ Set.Ico (N j) (N (j + 1))).Nonempty :=
    fun j ↦ Classical.choose_spec (exists_next_D_and_N hE_inf hE_gcd hη j (D j) (N j))
  have hD0 : D 0 = 1 := rfl
  have hN0 : N 0 = 1 := rfl
  have hD_pos : ∀ j : ℕ, 0 < D j := fun j ↦ by
    cases j with
    | zero => exact zero_lt_one
    | succ j => exact (hstep j).1
  have hD_four : ∀ j : ℕ, 4 * D j ≤ D (j + 1) := fun j ↦ (hstep j).2.1
  have hD_two_pow : ∀ j : ℕ, 2 ^ (j + 1) * N j ≤ D (j + 1) := fun j ↦ (hstep j).2.2.1
  have hD_err : ∀ j : ℕ, 16 * Real.pi ^ 2 * (N j : ℝ) ^ 3 / (D (j + 1) : ℝ) ^ 2 <
      η * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := fun j ↦ (hstep j).2.2.2.1
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun j ↦ (hstep j).2.2.2.2.1
  have hD_dvd : ∀ j : ℕ, ∀ r ∈ E, N j ≤ r → D j ∣ r := fun j ↦ by
    cases j with
    | zero => exact fun r _ _ ↦ hD0.symm ▸ one_dvd r
    | succ j => exact (hstep j).2.2.2.2.2.1
  have hN_inter : ∀ j : ℕ, (E ∩ Set.Ico (N j) (N (j + 1))).Nonempty :=
    fun j ↦ (hstep j).2.2.2.2.2.2
  have hpart := partSet_props hE_pos hN0 hN_strict hN_inter
  have hprob : ∀ ε : Fin 2, IsProbabilityMeasure (spectralMeas D ε) :=
    isProbabilityMeasure_spectralMeas D
  have htsum : ∀ ε : Fin 2,
      Summable (fun r : (partSet E N ε ∪ {1} : Set ℕ) ↦
        sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) ''
          (spectralMeas D ε).support)) ∧
      (∑' r : (partSet E N ε ∪ {1} : Set ℕ),
        sSup ((fun t : UnitAddCircle ↦ ‖fourier (r.1 : ℤ) t - 1‖ ^ 2) ''
          (spectralMeas D ε).support)) < η :=
    spectralMeas_summable_and_tsum_lt hη hN0 hD_pos hD_four hD_err hN_strict hD_dvd
  have hlam := unifApproxSeq_spec hN0 hD_pos hD_four hD_two_pow hN_strict hD_dvd
  refine ⟨partSet E N, spectralMeas D, unifApproxSeq D, hpart.1, hpart.2.1, hpart.2.2,
    hprob, nullSingletonClass_spectralMeas hD0 hD_pos hD_four,
    fun ε r ↦ bddAbove_fourier_sq_support _ r, fun ε ↦ (htsum ε).1, fun ε ↦ (htsum ε).2,
    fun ε ↦ ?_, fun ε ↦ (hlam ε).1, fun ε ↦ (hlam ε).2.1, fun ε ↦ (hlam ε).2.2.1,
    fun ε ↦ (hlam ε).2.2.2.1, fun ε ↦ (hlam ε).2.2.2.2⟩
  have _ := hprob ε
  exact tsum_ofReal_integral_lt_of_tsum_sSup_lt (spectralMeas D ε) hη (htsum ε).1 (htsum ε).2

end SpectralMeasures

/-! ### 4. Dyadic block recurrence boundary example -/

section DyadicBlockBoundary

/-- The dyadic block set $R_* = \bigcup_{k \ge 1} \{j 2^k : 1 \le j \le k\}$, which satisfies the
tail-divisibility condition `HasTailGcdAtTop` yet is a set of measurable recurrence. -/
@[expose] def dyadicBlockSet : Set ℕ :=
  {r : ℕ | ∃ k ≥ 1, ∃ j ∈ Set.Icc 1 k, r = j * 2 ^ k}

/-- Definitional expansion of `dyadicBlockSet`. -/
theorem dyadicBlockSet_def :
    dyadicBlockSet = {r : ℕ | ∃ k ≥ 1, ∃ j ∈ Set.Icc 1 k, r = j * 2 ^ k} :=
  rfl

/-- Membership characterization of `dyadicBlockSet`. -/
@[simp, grind =]
theorem mem_dyadicBlockSet_iff {r : ℕ} :
    r ∈ dyadicBlockSet ↔ ∃ k ≥ 1, ∃ j ∈ Set.Icc 1 k, r = j * 2 ^ k :=
  Iff.rfl

/-- Every element of `dyadicBlockSet` is strictly positive. -/
theorem dyadicBlockSet_pos : ∀ r ∈ dyadicBlockSet, 0 < r := by
  rintro r ⟨k, -, j, ⟨hj1, -⟩, rfl⟩
  exact Nat.mul_pos hj1 (Nat.pow_pos (by norm_num))

/-- The set `dyadicBlockSet` is infinite. -/
theorem dyadicBlockSet_infinite : dyadicBlockSet.Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ (m + 1)) :=
    (Nat.pow_right_injective (by norm_num)).comp (add_left_injective 1)
  refine Set.infinite_of_injective_forall_mem hinj fun m ↦ ?_
  exact ⟨m + 1, by omega, 1, ⟨le_rfl, by omega⟩, by simp⟩

/-- The dyadic block set $R_*$ is a set of measurable recurrence in every universe `u`. -/
theorem isRecurrenceSet_dyadicBlockSet.{u} :
    MeasureTheory.IsRecurrenceSet.{u} dyadicBlockSet := by
  intro X _ μ _ T hT A hA hμA
  have hreal_ne : μ.real A ≠ 0 :=
    fun h0 ↦ hμA ((measureReal_eq_zero_iff (μ := μ) (s := A)).mp h0)
  have hreal_pos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg hreal_ne.symm
  let k : ℕ := max 1 (Nat.floor (1 / μ.real A) + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_mul : 1 < (k + 1 : ℝ) * μ.real A := by
    have hlt_k : 1 / μ.real A < (k : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le
        (by exact_mod_cast le_max_right 1 (Nat.floor (1 / μ.real A) + 1))
    exact (div_lt_iff₀ hreal_pos).mp (by linarith)
  let B : ℕ → Set X := fun i ↦ T^[i * 2 ^ k] ⁻¹' A
  have hB_meas : ∀ i : ℕ, MeasurableSet (B i) :=
    fun i ↦ hA.preimage (hT.iterate (i * 2 ^ k)).measurable
  have hB_eq : ∀ i : ℕ, μ (B i) = μ A :=
    fun i ↦ (hT.iterate (i * 2 ^ k)).measure_preimage hA.nullMeasurableSet
  have hex_pair : ∃ i < k + 1, ∃ j < k + 1, i < j ∧ μ (B i ∩ B j) ≠ 0 := by
    by_contra! hzero
    have hpwd : (Finset.range (k + 1) : Set ℕ).Pairwise (AEDisjoint μ on B) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, mem_Iio] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hzero i hi j hj hlt
      · exact False.elim (hij rfl)
      · exact AEDisjoint.symm (hzero j hj i hi hgt)
    have hbiU : μ (⋃ i ∈ Finset.range (k + 1), B i) = (k + 1 : ℝ≥0∞) * μ A := by
      rw [measure_biUnion_finset₀ hpwd (fun i _ ↦ (hB_meas i).nullMeasurableSet)]
      calc
        (∑ i ∈ Finset.range (k + 1), μ (B i))
            = ∑ _i ∈ Finset.range (k + 1), μ A := Finset.sum_congr rfl fun i _ ↦ hB_eq i
        _ = (k + 1 : ℝ≥0∞) * μ A := by simp
    have hle_one : (k + 1 : ℝ≥0∞) * μ A ≤ 1 := by
      rw [← hbiU, ← measure_univ (μ := μ)]
      exact measure_mono (subset_univ _)
    have hreal_le := ENNReal.toReal_mono ENNReal.one_ne_top hle_one
    simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one, ← measureReal_def] at hreal_le
    linarith [hreal_le, hk_mul]
  rcases hex_pair with ⟨i, hi, j, hj, hij, hne_inter⟩
  refine ⟨(j - i) * 2 ^ k, ⟨k, hk1, j - i, ⟨by omega, by omega⟩, rfl⟩,
    Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)), ?_⟩
  have hpre_eq : T^[i * 2 ^ k] ⁻¹' (A ∩ T^[(j - i) * 2 ^ k] ⁻¹' A) = B i ∩ B j := by
    ext x
    simp only [B, mem_preimage, mem_inter_iff, ← Function.iterate_add_apply]
    rw [← Nat.add_mul, Nat.sub_add_cancel hij.le]
  have hmeas_ret : MeasurableSet (A ∩ T^[(j - i) * 2 ^ k] ⁻¹' A) :=
    hA.inter (hA.preimage (hT.iterate ((j - i) * 2 ^ k)).measurable)
  rw [← (hT.iterate (i * 2 ^ k)).measure_preimage hmeas_ret.nullMeasurableSet, hpre_eq]
  exact hne_inter

/-- The dyadic block set $R_*$ satisfies `HasTailGcdAtTop`. -/
theorem hasTailGcdAtTop_dyadicBlockSet : HasTailGcdAtTop dyadicBlockSet := by
  rw [hasTailGcdAtTop_iff]
  intro M
  let K : ℕ := M + 1
  refine ⟨K * 2 ^ K, fun N hN ↦ ?_⟩
  have hpos := exists_pos_mem_tail_of_infinite dyadicBlockSet_infinite N
  have hdvd : ∀ r ∈ {r ∈ dyadicBlockSet | N ≤ r}, 2 ^ K ∣ r := by
    rintro r ⟨⟨k, -, j, ⟨-, hjk⟩, rfl⟩, hNr⟩
    have hKk : K ≤ k := by
      by_contra! hlt
      have hmul_lt : j * 2 ^ k < K * 2 ^ K :=
        Nat.mul_lt_mul_of_lt_of_lt (hjk.trans_lt hlt) (Nat.pow_lt_pow_right (by norm_num) hlt)
      omega
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hKk) j
  exact (Nat.le_succ M).trans
    (Nat.lt_two_pow_self.le.trans (le_csSup (natSetGcd_commonDivisors_bddAbove hpos) hdvd))

/-- The dyadic block set $R_*$ is Bohr recurrent. -/
theorem isBohrRecurrent_dyadicBlockSet : IsBohrRecurrent dyadicBlockSet := by
  intro m _ α ε hε
  let hOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let μ₀ : Measure UnitAddCircle := @AddCircle.haarAddCircle (1 : ℝ) hOne
  let μ : Measure (Fin m → UnitAddCircle) := Measure.pi (fun _ : Fin m ↦ μ₀)
  let T : (Fin m → UnitAddCircle) → (Fin m → UnitAddCircle) := fun x a ↦ x a + α a
  have hT_mp : MeasurePreserving T μ μ :=
    measurePreserving_pi _ _ fun a ↦ measurePreserving_add_right μ₀ (α a)
  let V : Set UnitAddCircle := {t : UnitAddCircle | ‖fourier 1 t - 1‖ < ε / 2}
  have hV_open : IsOpen V :=
    isOpen_lt (((fourier 1).continuous.sub continuous_const).norm) continuous_const
  have hV_zero : (0 : UnitAddCircle) ∈ V := by
    simp only [V, Set.mem_ofPred_eq, fourier_eval_zero, sub_self, norm_zero]
    linarith
  have hV_ne : μ₀ V ≠ 0 := hV_open.measure_ne_zero μ₀ ⟨0, hV_zero⟩
  let U : Set (Fin m → UnitAddCircle) := Set.univ.pi (fun _ : Fin m ↦ V)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ hV_open.measurableSet
  have hU_ne : μ U ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hV_ne
  obtain ⟨r, hr_mem, -, hr_inter⟩ := isRecurrenceSet_dyadicBlockSet μ hT_mp hU_meas hU_ne
  obtain ⟨x, hxU, hxTU⟩ := nonempty_of_measure_ne_zero hr_inter
  have hiter : ∀ (n : ℕ) (y : Fin m → UnitAddCircle) (a : Fin m),
      (T^[n] y) a = y a + (n : ℤ) • α a := by
    intro n
    induction n with
    | zero => intro y a; simp
    | succ n ih =>
      intro y a
      rw [Function.iterate_succ_apply']
      change (T^[n] y) a + α a = y a + ((n + 1 : ℕ) : ℤ) • α a
      rw [ih y a, Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
  refine ⟨r, hr_mem, fun a ↦ ?_⟩
  have hx_lt : ‖fourier 1 (x a) - 1‖ < ε / 2 := hxU a (mem_univ a)
  have hTx_lt : ‖fourier 1 (x a + (r : ℤ) • α a) - 1‖ < ε / 2 := by
    have h := hxTU a (mem_univ a)
    simpa only [V, Set.mem_ofPred_eq, hiter r x a] using h
  have hmul_fourier :
      fourier 1 (x a + (r : ℤ) • α a) = fourier 1 (x a) * fourier (r : ℤ) (α a) := by
    rw [fourier_one, AddCircle.toCircle_add, Circle.coe_mul, ← fourier_one, ← fourier_apply]
  have hnorm_x : ‖fourier 1 (x a)‖ = 1 := Circle.norm_coe _
  calc
    ‖fourier (r : ℤ) (α a) - 1‖
        = ‖fourier 1 (x a)‖ * ‖fourier (r : ℤ) (α a) - 1‖ := by rw [hnorm_x, one_mul]
    _ = ‖fourier 1 (x a) * (fourier (r : ℤ) (α a) - 1)‖ := (norm_mul _ _).symm
    _ = ‖(fourier 1 (x a + (r : ℤ) • α a) - 1) - (fourier 1 (x a) - 1)‖ := by
          rw [hmul_fourier]; ring_nf
    _ ≤ ‖fourier 1 (x a + (r : ℤ) • α a) - 1‖ + ‖fourier 1 (x a) - 1‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hTx_lt hx_lt
    _ = ε := add_halves ε

end DyadicBlockBoundary

/-! ### 5. Prime-valuation finite cover -/

section ValuationCover

/-- For any prime $p$ and positive integer $r$, the $p$-adic valuation `padicValNat p r` equals
$\sup \{k \in \mathbb{N} : p^k \mid r\}$. -/
theorem padicValNat_eq_sSup_dvd {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) :
    padicValNat p r = sSup {k : ℕ | p ^ k ∣ r} := by
  have hset : {k : ℕ | p ^ k ∣ r} = Set.Iic (padicValNat p r) := by
    ext k
    simp only [Set.mem_ofPred_eq, mem_Iic, Nat.padicValNat_def]
    exact Nat.pow_dvd_iff_le_multiplicity hp.ne_one hr.ne'
  rw [hset, csSup_Iic]

/-- **Prime-valuation finite cover.**
Let $R \subseteq \mathbb{N}_{> 0}$ be infinite and let $p_1, \ldots, p_d$ ($d \ge 1$) be distinct
primes such that for every $K \ge 1$, only finitely many $r \in R$ satisfy
$\max_{1 \le i \le d} v_{p_i}(r) < K$. Then $R = F \cup \bigcup_{i=1}^s E_i$ for some finite set
$F \subseteq \mathbb{N}_{> 0}$, some $1 \le s \le d$, and infinite sets
$E_1, \ldots, E_s \subseteq \mathbb{N}_{> 0}$ each satisfying `HasTailGcdAtTop`. -/
theorem exists_tailGcd_cover_of_padicValNat_finite {R : Set ℕ} (hR_pos : ∀ r ∈ R, 0 < r)
    (hR_inf : R.Infinite) {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ} (hp_inj : Function.Injective p)
    (hp_prime : ∀ i, Nat.Prime (p i))
    (hfin : ∀ K : ℕ, 1 ≤ K → {r ∈ R | ∀ i : Fin d, padicValNat (p i) r < K}.Finite) :
    ∃ (s : ℕ) (F : Set ℕ) (E : Fin s → Set ℕ),
      1 ≤ s ∧ s ≤ d ∧ F ⊆ Set.Ioi 0 ∧ F.Finite ∧
        (∀ i, E i ⊆ Set.Ioi 0) ∧ (∀ i, (E i).Infinite) ∧
        R = F ∪ ⋃ i, E i ∧ ∀ i, HasTailGcdAtTop (E i) := by
  classical
  let Pset : Finset ℕ := Finset.univ.image p
  have hPset_card : Pset.card = d := by
    rw [Finset.card_image_of_injective Finset.univ hp_inj, Finset.card_fin]
  have hPset_nonempty : Pset.Nonempty := Finset.card_pos.mp (by omega)
  let maxVal : ℕ → ℕ := fun r ↦ Pset.sup' hPset_nonempty (fun q ↦ padicValNat q r)
  have hmax_attained : ∀ r : ℕ, (Pset.filter (fun q ↦ padicValNat q r = maxVal r)).Nonempty := by
    intro r
    obtain ⟨q₀, hq₀P, hq₀_max⟩ := Pset.exists_mem_eq_sup' hPset_nonempty (fun q ↦ padicValNat q r)
    exact ⟨q₀, Finset.mem_filter.mpr ⟨hq₀P, hq₀_max.symm⟩⟩
  let chosenPrime : ℕ → ℕ := fun r ↦
    (Pset.filter (fun q ↦ padicValNat q r = maxVal r)).min' (hmax_attained r)
  have hchosen_mem : ∀ r : ℕ, chosenPrime r ∈ Pset :=
    fun r ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hmax_attained r))).1
  have hchosen_max :
      ∀ (r : ℕ) (i : Fin d), padicValNat (p i) r ≤ padicValNat (chosenPrime r) r := by
    intro r i
    rw [(Finset.mem_filter.mp (Finset.min'_mem _ (hmax_attained r))).2]
    exact Finset.le_sup' (fun q ↦ padicValNat q r) (Finset.mem_image_of_mem p (Finset.mem_univ i))
  let G : ℕ → Set ℕ := fun q ↦ {r ∈ R | chosenPrime r = q}
  have hR_cover : R = ⋃ q ∈ Pset, G q := by
    ext r
    simp only [G, mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hr ↦ ⟨chosenPrime r, hchosen_mem r, hr, rfl⟩, fun ⟨_, _, hr, _⟩ ↦ hr⟩
  have hG_gcd : ∀ q ∈ Pset, (G q).Infinite → HasTailGcdAtTop (G q) := by
    intro q hqP hGq_inf
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hqP
    have hprime_i0 : Nat.Prime (p i₀) := hp_prime i₀
    rw [hasTailGcdAtTop_iff]
    intro M
    let K : ℕ := M + 1
    have hbad_sub :
        {r ∈ G (p i₀) | ¬ (p i₀ ^ K ∣ r)} ⊆
          {r ∈ R | ∀ i : Fin d, padicValNat (p i) r < K} := by
      rintro r ⟨⟨hrR, hch⟩, hndvd⟩
      refine ⟨hrR, fun i ↦ ?_⟩
      have hval_lt : padicValNat (p i₀) r < K := by
        rw [Nat.padicValNat_def]
        by_contra! hle
        exact hndvd ((Nat.pow_dvd_iff_le_multiplicity hprime_i0.ne_one (hR_pos r hrR).ne').mpr hle)
      exact (hchosen_max r i).trans_lt (hch.symm ▸ hval_lt)
    obtain ⟨B, hB⟩ := ((hfin K (by omega)).subset hbad_sub).bddAbove
    refine ⟨B + 1, fun N hN ↦ ?_⟩
    have hpos_tail := exists_pos_mem_tail_of_infinite hGq_inf N
    have hdvd_tail : ∀ r ∈ {r ∈ G (p i₀) | N ≤ r}, p i₀ ^ K ∣ r := by
      rintro r ⟨hrG, hNr⟩
      by_contra hndvd
      have hr_le : r ≤ B := hB ⟨hrG, hndvd⟩
      omega
    have hM_le_pow : M ≤ p i₀ ^ K :=
      (Nat.le_succ M).trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hprime_i0.two_le K))
    exact hM_le_pow.trans (le_csSup (natSetGcd_commonDivisors_bddAbove hpos_tail) hdvd_tail)
  let Pinf : Finset ℕ := Pset.filter (fun q ↦ (G q).Infinite)
  let Pfin : Finset ℕ := Pset.filter (fun q ↦ ¬ (G q).Infinite)
  have hPinf_nonempty : Pinf.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hR_inf ?_
    rw [hR_cover]
    refine Pset.finite_toSet.biUnion fun q hqP ↦ ?_
    by_contra hinf
    have hmem : q ∈ Pinf := Finset.mem_filter.mpr ⟨hqP, hinf⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty q hmem
  let s : ℕ := Pinf.card
  let emb : Fin s ↪o ℕ := Pinf.orderEmbOfFin rfl
  let F : Set ℕ := ⋃ q ∈ Pfin, G q
  let E : Fin s → Set ℕ := fun j ↦ G (emb j)
  refine ⟨s, F, E, Finset.card_pos.mpr hPinf_nonempty,
    (Finset.card_filter_le _ _).trans_eq hPset_card, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro r hrF
    simp only [F, mem_iUnion] at hrF
    rcases hrF with ⟨q, -, hrR, -⟩
    exact hR_pos r hrR
  · exact Pfin.finite_toSet.biUnion fun q hq ↦ Set.not_infinite.mp (Finset.mem_filter.mp hq).2
  · exact fun j r hrE ↦ hR_pos r hrE.1
  · exact fun j ↦ (Finset.mem_filter.mp (Pinf.orderEmbOfFin_mem rfl j)).2
  · ext r
    rw [hR_cover]
    simp only [F, E, mem_union, mem_iUnion]
    constructor
    · rintro ⟨q, hqP, hrG⟩
      by_cases hinf : (G q).Infinite
      · right
        have hq_range : q ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.mpr ⟨hqP, hinf⟩
        obtain ⟨j, rfl⟩ := hq_range
        exact ⟨j, hrG⟩
      · exact Or.inl ⟨q, Finset.mem_filter.mpr ⟨hqP, hinf⟩, hrG⟩
    · rintro (⟨q, hq_fin, hrG⟩ | ⟨j, hrG⟩)
      · exact ⟨q, (Finset.mem_filter.mp hq_fin).1, hrG⟩
      · exact ⟨emb j, (Finset.mem_filter.mp (Pinf.orderEmbOfFin_mem rfl j)).1, hrG⟩
  · intro j
    rcases Finset.mem_filter.mp (Pinf.orderEmbOfFin_mem rfl j) with ⟨hqP, hq_inf⟩
    exact hG_gcd (emb j) hqP hq_inf

end ValuationCover

end Papers.arxiv_2610_33710
