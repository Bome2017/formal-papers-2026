module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Core Definitions for Sharp Bounds in the Ionescu--Wainger Multiplier Theorem

This module defines the canonical mathematical objects appearing in
Wojciech Słomian, *Sharp bounds in Ionescu--Wainger multiplier theorem for canonical fractions*
(`arXiv:2609.16426`):

1. The additive character $e(z) = e^{2\pi i z}$ and its identification with
   `AddCircle.fourier` on `UnitAddCircle` ($\mathbb{T} = \mathbb{R}/\mathbb{Z}$).
2. The finite set $\mathcal{R}_{\leq N}$ of canonical fractions in $\mathbb{Q}/\mathbb{Z}$
   with reduced denominators $1 \leq q \leq N$, along with exact diophantine separation
   estimates on $\mathbb{T}$.
3. The periodized major-arc multiplier $\Delta_{\varepsilon, \mathcal{R}_{\leq N}}[\mathfrak{m}]$
   on $\mathbb{T}$, the discrete Fourier transform $\mathcal{F}_{\mathbb{Z}}$ and inverse
   $\mathcal{F}_{\mathbb{Z}}^{-1}$, the Ionescu--Wainger multiplier operator, and the
   $\ell^p(\mathbb{Z}) \to \ell^p(\mathbb{Z})$ operator norm.
4. The finite cyclic group $\mathbb{Z}/Q\mathbb{Z}$ (`ZMod Q`) equipped with normalized
   counting measure, its finite Fourier transform $\mathcal{F}_{\mathbb{Z}/Q\mathbb{Z}}$,
   the canonical-denominator projection $P_N^{(Q)}$, the primitive-frequency projection $D_Q$,
   and the averaging operator $E_q$.
5. The Franchetti constant $C_p(\theta)$.

## Main declarations

- `Papers.arxiv_2609_16426.eChar`: Complex exponential character $e(z) = \exp(2\pi i z)$.
- `Papers.arxiv_2609_16426.canonicalFractions`: Reduced fractions $\mathcal{R}_{\leq N}$.
- `Papers.arxiv_2609_16426.majorArcMultiplier`: Periodized major-arc multiplier
  $\Delta_{\varepsilon, \mathcal{R}_{\leq N}}[\mathfrak{m}]$.
- `Papers.arxiv_2609_16426.ionescuWaingerOp`: Discrete multiplier operator
  $\mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon, \mathcal{R}_{\leq N}}[\mathfrak{m}]
  \mathcal{F}_{\mathbb{Z}} f)$ on $\ell^1(\mathbb{Z})$.
- `Papers.arxiv_2609_16426.seqLpNorm`, `Papers.arxiv_2609_16426.zmodLpNorm`:
  Pointwise $\ell^p(\mathbb{Z})$ and normalized $\ell^p(\mathbb{Z}/Q\mathbb{Z})$ norm formulas.
- `Papers.arxiv_2609_16426.projCanonicalZMod`, `Papers.arxiv_2609_16426.projPrimitiveZMod`,
  `Papers.arxiv_2609_16426.avgZMod`: Projections $P_N^{(Q)}$, $D_Q$, and averaging $E_q$.
- `Papers.arxiv_2609_16426.franchettiConst`: Franchetti constant $C_p(\theta)$.

## Source correspondence

- `main.tex` (Section 2.3 `Notation`, Section 3, Section 4).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators
open AddCircle MeasureTheory

public section

/-! ### Additive Character $e(z) = e^{2\pi i z}$ -/

/-- The normalized complex exponential $e(z) = \exp(2\pi i z)$ for $z \in \mathbb{C}$. -/
noncomputable def eChar (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z)

lemma eChar_def (z : ℂ) : eChar z = Complex.exp (2 * Real.pi * Complex.I * z) := by
  rfl

@[simp]
lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar_def]

lemma eChar_add (z w : ℂ) : eChar (z + w) = eChar z * eChar w := by
  simp only [eChar_def, mul_add, Complex.exp_add]

lemma eChar_neg (z : ℂ) : eChar (-z) = (eChar z)⁻¹ := by
  simp only [eChar_def, mul_neg, Complex.exp_neg]

lemma eChar_sub (z w : ℂ) : eChar (z - w) = eChar z / eChar w := by
  rw [sub_eq_add_neg, eChar_add, eChar_neg, div_eq_mul_inv]

@[simp]
lemma eChar_int (n : ℤ) : eChar n = 1 := by
  rw [eChar_def, Complex.exp_eq_one_iff]
  refine ⟨n, ?_⟩
  ring

lemma eChar_add_int (z : ℂ) (n : ℤ) : eChar (z + n) = eChar z := by
  rw [eChar_add, eChar_int, mul_one]

@[simp]
lemma norm_eChar_real (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [eChar_def]
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma fourier_coe_eq_eChar (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = eChar ((n : ℂ) * x) := by
  rw [fourier_coe_apply, eChar_def]
  simp only [Complex.ofReal_one, div_one]
  ring_nf

lemma fourier_neg_coe_eq_eChar (n : ℤ) (x : ℝ) :
    fourier (-n) (x : UnitAddCircle) = eChar (-(n : ℂ) * x) := by
  rw [fourier_coe_eq_eChar]
  simp [neg_mul]

/-! ### Canonical Fractions $\mathcal{R}_{\leq N}$ and Separation on $\mathbb{T}$ -/

/-- Canonical representatives $(a, q) \in \mathbb{Z} \times \mathbb{N}$ of the set
$\mathcal{R}_{\leq N} = \{a/q \in \mathbb{Q}/\mathbb{Z} : 1 \leq q \leq N, \gcd(a, q) = 1\}$,
uniquely chosen with $0 \leq a < q$. -/
def canonicalFractions (N : ℕ) : Finset (ℤ × ℕ) :=
  (((Finset.Icc 1 N).biUnion fun q ↦
    (Finset.Ico (0 : ℤ) q).image fun a ↦ (a, q)).filter fun p ↦ Nat.Coprime p.1.natAbs p.2)

lemma mem_canonicalFractions {N : ℕ} {p : ℤ × ℕ} :
    p ∈ canonicalFractions N ↔
      1 ≤ p.2 ∧ p.2 ≤ N ∧ 0 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1.natAbs p.2 := by
  simp only [canonicalFractions, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨q, ⟨hq1, hqN⟩, a, ⟨ha0, haq⟩, rfl⟩, hcop⟩
    exact ⟨hq1, hqN, ha0, haq, hcop⟩
  · rintro ⟨hq1, hqN, ha0, haq, hcop⟩
    exact ⟨⟨p.2, ⟨hq1, hqN⟩, p.1, ⟨ha0, haq⟩, rfl⟩, hcop⟩

/-- Rational value $a / q \in \mathbb{R}$ associated with a canonical fraction pair $(a, q)$. -/
noncomputable def canonicalFractionVal (p : ℤ × ℕ) : ℝ :=
  (p.1 : ℝ) / (p.2 : ℝ)

lemma canonicalFractionVal_def (p : ℤ × ℕ) :
    canonicalFractionVal p = (p.1 : ℝ) / (p.2 : ℝ) := by
  rfl

/-- Two distinct canonical fractions in $\mathcal{R}_{\leq N}$ are separated on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ by at least $N^{-2}$. -/
lemma canonicalFraction_sep_of_ne {N : ℕ} {p₁ p₂ : ℤ × ℕ}
    (hp₁ : p₁ ∈ canonicalFractions N) (hp₂ : p₂ ∈ canonicalFractions N)
    (hne : p₁ ≠ p₂) (k : ℤ) :
    ((N : ℝ) ^ 2)⁻¹ ≤ |canonicalFractionVal p₁ - canonicalFractionVal p₂ - k| := by
  obtain ⟨hq₁1, hq₁N, ha₁0, ha₁q, hcop₁⟩ := mem_canonicalFractions.mp hp₁
  obtain ⟨hq₂1, hq₂N, ha₂0, ha₂q, hcop₂⟩ := mem_canonicalFractions.mp hp₂
  have hq₁_pos : (0 : ℝ) < p₁.2 := Nat.cast_pos.mpr (by omega)
  have hq₂_pos : (0 : ℝ) < p₂.2 := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set num : ℤ := p₁.1 * p₂.2 - p₂.1 * p₁.2 - k * p₁.2 * p₂.2
  have hnum_ne : num ≠ 0 := by
    intro h0
    have hdvd₁ : (p₁.2 : ℤ) ∣ p₁.1 * (p₂.2 : ℤ) := by
      refine ⟨p₂.1 + k * p₂.2, ?_⟩
      linarith
    have hcop₁' : IsCoprime p₁.1 (p₁.2 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using hcop₁
    have hq₁_dvd_q₂ : p₁.2 ∣ p₂.2 := by
      have h' := hcop₁'.symm.dvd_of_dvd_mul_left hdvd₁
      exact Int.natCast_dvd_natCast.mp h'
    have hdvd₂ : (p₂.2 : ℤ) ∣ p₂.1 * (p₁.2 : ℤ) := by
      refine ⟨p₁.1 - k * p₁.2, ?_⟩
      linarith
    have hcop₂' : IsCoprime p₂.1 (p₂.2 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using hcop₂
    have hq₂_dvd_q₁ : p₂.2 ∣ p₁.2 := by
      have h' := hcop₂'.symm.dvd_of_dvd_mul_left hdvd₂
      exact Int.natCast_dvd_natCast.mp h'
    have hq_eq : p₁.2 = p₂.2 := Nat.dvd_antisymm hq₁_dvd_q₂ hq₂_dvd_q₁
    have hk_mul : (p₁.1 - p₂.1 : ℤ) = k * p₁.2 := by
      have : (p₁.1 - p₂.1 - k * p₁.2) * (p₁.2 : ℤ) = 0 := by
        calc (p₁.1 - p₂.1 - k * p₁.2) * (p₁.2 : ℤ)
            = p₁.1 * p₂.2 - p₂.1 * p₁.2 - k * p₁.2 * p₂.2 := by rw [hq_eq]; ring
          _ = num := rfl
          _ = 0 := h0
      rcases mul_eq_zero.mp this with hsub | hq0
      · linarith
      · omega
    have hk_zero : k = 0 := by
      by_contra hk
      have hq_le : (p₁.2 : ℤ) ≤ |k * p₁.2| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p₁.2)]
        have : 1 ≤ |k| := Int.one_le_abs hk
        nlinarith
      have hsub_lt : |p₁.1 - p₂.1| < (p₁.2 : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      rw [hk_mul] at hsub_lt
      omega
    have ha_eq : p₁.1 = p₂.1 := by simp [hk_zero] at hk_mul; linarith
    exact hne (Prod.ext ha_eq hq_eq)
  have hdiff : canonicalFractionVal p₁ - canonicalFractionVal p₂ - k =
      (num : ℝ) / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) := by
    simp only [canonicalFractionVal_def, num]
    push_cast
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
  have h1 : (1 : ℝ) ≤ |(num : ℝ)| := by
    have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
    exact_mod_cast this
  have hprod : (p₁.2 : ℝ) * (p₂.2 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h₁ : (p₁.2 : ℝ) ≤ N := Nat.cast_le.mpr hq₁N
    have h₂ : (p₂.2 : ℝ) ≤ N := Nat.cast_le.mpr hq₂N
    nlinarith
  calc ((N : ℝ) ^ 2)⁻¹
      ≤ ((p₁.2 : ℝ) * (p₂.2 : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos hq₁_pos hq₂_pos) hprod
    _ = 1 / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) := (one_div _).symm
    _ ≤ |(num : ℝ)| / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) := by gcongr

/-- Any reduced fraction $a / Q$ with $Q = N + 1$ ($N \geq 1$) is separated on $\mathbb{T}$
from every canonical fraction in $\mathcal{R}_{\leq N}$ by at least $(Q N)^{-1}$. -/
lemma reducedFraction_sep_canonical {N : ℕ} (hN : 1 ≤ N) (a : ℤ)
    (hcopQ : Nat.Coprime a.natAbs (N + 1)) {p : ℤ × ℕ}
    (hp : p ∈ canonicalFractions N) (k : ℤ) :
    (((N + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ ≤
      |(a : ℝ) / ((N + 1 : ℕ) : ℝ) - canonicalFractionVal p - k| := by
  obtain ⟨hq1, hqN, _, _, _⟩ := mem_canonicalFractions.mp hp
  set Q : ℕ := N + 1
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set num : ℤ := a * p.2 - p.1 * Q - k * Q * p.2
  have hnum_ne : num ≠ 0 := by
    intro h0
    have hdvd : (Q : ℤ) ∣ a * (p.2 : ℤ) := by
      refine ⟨p.1 + k * p.2, ?_⟩
      linarith
    have hcop' : IsCoprime a (Q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using hcopQ
    have hQ_dvd_q : Q ∣ p.2 := by
      have h' := hcop'.symm.dvd_of_dvd_mul_left hdvd
      exact Int.natCast_dvd_natCast.mp h'
    have hle := Nat.le_of_dvd (by omega) hQ_dvd_q
    omega
  have hdiff : (a : ℝ) / (Q : ℝ) - canonicalFractionVal p - k =
      (num : ℝ) / ((Q : ℝ) * (p.2 : ℝ)) := by
    simp only [canonicalFractionVal_def, num]
    push_cast
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hQ_pos hq_pos)]
  have h1 : (1 : ℝ) ≤ |(num : ℝ)| := by
    have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
    exact_mod_cast this
  have hprod : (Q : ℝ) * (p.2 : ℝ) ≤ (Q : ℝ) * (N : ℝ) := by
    have h₂ : (p.2 : ℝ) ≤ N := Nat.cast_le.mpr hqN
    nlinarith
  calc ((Q : ℝ) * (N : ℝ))⁻¹
      ≤ ((Q : ℝ) * (p.2 : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos hQ_pos hq_pos) hprod
    _ = 1 / ((Q : ℝ) * (p.2 : ℝ)) := (one_div _).symm
    _ ≤ |(num : ℝ)| / ((Q : ℝ) * (p.2 : ℝ)) := by gcongr

/-! ### Periodized Major-Arc Multiplier $\Delta_{\varepsilon, \mathcal{R}_{\leq N}}$ -/

/-- Periodized major-arc contribution around a single center $c \in \mathbb{R}$ at scale
$\varepsilon$: $x \mapsto \sum_{k \in \mathbb{Z}} \mathfrak{m}(\varepsilon^{-1}(x - c - k))$. -/
noncomputable def singleArcKernel (ε c : ℝ) (m : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℤ, m (ε⁻¹ * (x - c - k))

lemma singleArcKernel_def (ε c : ℝ) (m : ℝ → ℂ) (x : ℝ) :
    singleArcKernel ε c m x = ∑' k : ℤ, m (ε⁻¹ * (x - c - k)) := by
  rfl

lemma singleArcKernel_add_one (ε c : ℝ) (m : ℝ → ℂ) (x : ℝ) :
    singleArcKernel ε c m (x + 1) = singleArcKernel ε c m x := by
  simp only [singleArcKernel_def]
  have h := (Equiv.subRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ m (ε⁻¹ * (x - c - (k : ℝ)))
  refine (tsum_congr fun k ↦ ?_).trans h
  simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one]
  congr 2
  ring

lemma singleArcKernel_periodic (ε c : ℝ) (m : ℝ → ℂ) :
    Function.Periodic (singleArcKernel ε c m) 1 :=
  singleArcKernel_add_one ε c m

/-- If $\mathrm{supp}(\mathfrak{m}) \subseteq [-1/2, 1/2]$, $0 < \varepsilon \leq 1$, and
$|x - c - k_0| < \varepsilon / 2$, then `singleArcKernel ε c m x` collapses to the single term
$\mathfrak{m}(\varepsilon^{-1}(x - c - k_0))$. -/
lemma singleArcKernel_eq_of_near {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {m : ℝ → ℂ} (hsupp : Function.support m ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {x : ℝ} {k₀ : ℤ} (hnear : |x - c - k₀| < ε / 2) :
    singleArcKernel ε c m x = m (ε⁻¹ * (x - c - k₀)) := by
  rw [singleArcKernel_def, tsum_eq_single k₀]
  intro k hk
  by_contra hne
  have hmem := hsupp (Function.mem_support.mpr hne)
  have hle : |ε⁻¹ * (x - c - k)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε0), inv_mul_le_iff₀ hε0] at hle
  have hdiff : |(k : ℝ) - (k₀ : ℝ)| ≤ |x - c - k₀| + |x - c - k| := by
    have : (k : ℝ) - (k₀ : ℝ) = (x - c - k₀) - (x - c - k) := by ring
    rw [this]
    exact abs_sub _ _
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.mpr hk)
    exact_mod_cast this
  linarith [show ε * (1 / 2) = ε / 2 by ring]

/-- If $\mathrm{supp}(\mathfrak{m}) \subseteq [-1/2, 1/2]$, $0 < \varepsilon$, and
$|x - c - k| > \varepsilon / 2$ for every $k \in \mathbb{Z}$, then `singleArcKernel ε c m x = 0`. -/
lemma singleArcKernel_eq_zero_of_far {ε c : ℝ} (hε0 : 0 < ε)
    {m : ℝ → ℂ} (hsupp : Function.support m ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {x : ℝ} (hfar : ∀ k : ℤ, ε / 2 < |x - c - k|) :
    singleArcKernel ε c m x = 0 := by
  have hzero : ∀ k : ℤ, m (ε⁻¹ * (x - c - k)) = 0 := by
    intro k
    by_contra hne
    have hmem := hsupp (Function.mem_support.mpr hne)
    have hle : |ε⁻¹ * (x - c - k)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε0), inv_mul_le_iff₀ hε0] at hle
    linarith [hfar k, show ε * (1 / 2) = ε / 2 by ring]
  simp only [singleArcKernel_def, hzero, tsum_zero]

private lemma periodic_sum_singleArcKernel (ε : ℝ) (N : ℕ) (m : ℝ → ℂ) :
    Function.Periodic
      (fun x : ℝ ↦ ∑ p ∈ canonicalFractions N, singleArcKernel ε (canonicalFractionVal p) m x)
      1 := by
  intro x
  simp only [singleArcKernel_add_one]

/-- The major-arc multiplier $\Delta_{\varepsilon, \mathcal{R}_{\leq N}}[\mathfrak{m}]$ on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`). -/
noncomputable def majorArcMultiplier (ε : ℝ) (N : ℕ) (m : ℝ → ℂ) : UnitAddCircle → ℂ :=
  (periodic_sum_singleArcKernel ε N m).lift

@[simp]
lemma majorArcMultiplier_coe (ε : ℝ) (N : ℕ) (m : ℝ → ℂ) (x : ℝ) :
    majorArcMultiplier ε N m (x : UnitAddCircle) =
      ∑ p ∈ canonicalFractions N, singleArcKernel ε (canonicalFractionVal p) m x :=
  Function.Periodic.lift_coe _ x

/-- Near a canonical fraction $p_0 \in \mathcal{R}_{\leq N}$ with $|x - p_0 - k_0| < \varepsilon/2$
and $0 < \varepsilon \leq N^{-2}$ ($N \geq 1$), the major-arc multiplier isolates the single arc
$\mathfrak{m}(\varepsilon^{-1}(x - p_0 - k_0))$. -/
lemma majorArcMultiplier_eq_of_near {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε)
    (hεN : ε ≤ ((N : ℝ) ^ 2)⁻¹)
    {m : ℝ → ℂ} (hsupp : Function.support m ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {p₀ : ℤ × ℕ} (hp₀ : p₀ ∈ canonicalFractions N) {x : ℝ} {k₀ : ℤ}
    (hnear : |x - canonicalFractionVal p₀ - k₀| < ε / 2) :
    majorArcMultiplier ε N m (x : UnitAddCircle) =
      m (ε⁻¹ * (x - canonicalFractionVal p₀ - k₀)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    nlinarith
  have hε1 : ε ≤ 1 := hεN.trans (inv_le_one_of_one_le₀ hN1)
  rw [majorArcMultiplier_coe, Finset.sum_eq_single p₀]
  · exact singleArcKernel_eq_of_near hε0 hε1 hsupp hnear
  · intro p hp hne
    refine singleArcKernel_eq_zero_of_far hε0 hsupp fun k ↦ ?_
    have hsep := canonicalFraction_sep_of_ne hp₀ hp hne.symm (k - k₀)
    have htri : |canonicalFractionVal p₀ - canonicalFractionVal p - ((k - k₀ : ℤ) : ℝ)| ≤
        |x - canonicalFractionVal p₀ - k₀| + |x - canonicalFractionVal p - k| := by
      have : canonicalFractionVal p₀ - canonicalFractionVal p - ((k - k₀ : ℤ) : ℝ) =
          (x - canonicalFractionVal p - k) - (x - canonicalFractionVal p₀ - k₀) := by
        push_cast; ring
      rw [this]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    linarith
  · intro hnot
    exact absurd hp₀ hnot

/-- Near a reduced fraction $a / Q$ with $Q = N + 1$ ($N \geq 1$), if
$|x - a/Q - k_0| < (Q N)^{-1} - \varepsilon / 2$, then `majorArcMultiplier` vanishes at `x`. -/
lemma majorArcMultiplier_eq_zero_of_reduced_Q {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε)
    {m : ℝ → ℂ} (hsupp : Function.support m ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (a : ℤ) (hcopQ : Nat.Coprime a.natAbs (N + 1)) {x : ℝ} {k₀ : ℤ}
    (hnear : |x - (a : ℝ) / ((N + 1 : ℕ) : ℝ) - k₀| <
      (((N + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ - ε / 2) :
    majorArcMultiplier ε N m (x : UnitAddCircle) = 0 := by
  rw [majorArcMultiplier_coe, Finset.sum_eq_zero]
  intro p hp
  refine singleArcKernel_eq_zero_of_far hε0 hsupp fun k ↦ ?_
  have hsep := reducedFraction_sep_canonical hN a hcopQ hp (k - k₀)
  have htri : |(a : ℝ) / ((N + 1 : ℕ) : ℝ) - canonicalFractionVal p - ((k - k₀ : ℤ) : ℝ)| ≤
      |x - (a : ℝ) / ((N + 1 : ℕ) : ℝ) - k₀| + |x - canonicalFractionVal p - k| := by
    have : (a : ℝ) / ((N + 1 : ℕ) : ℝ) - canonicalFractionVal p - ((k - k₀ : ℤ) : ℝ) =
        (x - canonicalFractionVal p - k) - (x - (a : ℝ) / ((N + 1 : ℕ) : ℝ) - k₀) := by
      push_cast; ring
    rw [this]
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  linarith

/-! ### Discrete Fourier Transform, Multiplier Operator, and $\ell^p(\mathbb{Z})$ Norms -/

/-- Discrete Fourier transform $\mathcal{F}_{\mathbb{Z}} f(\xi) = \sum_{x \in \mathbb{Z}}
f(x) e(-x \xi)$ on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
noncomputable def discreteFourier (f : ℤ → ℂ) (ξ : UnitAddCircle) : ℂ :=
  ∑' x : ℤ, f x * fourier (-x) ξ

lemma discreteFourier_def (f : ℤ → ℂ) (ξ : UnitAddCircle) :
    discreteFourier f ξ = ∑' x : ℤ, f x * fourier (-x) ξ := by
  rfl

/-- Inverse discrete Fourier transform $\mathcal{F}_{\mathbb{Z}}^{-1} g(x) =
\int_{\mathbb{T}} g(\xi) e(x \xi) \, d\xi$ against normalized Haar measure on $\mathbb{T}$. -/
noncomputable def discreteFourierInv (g : UnitAddCircle → ℂ) (x : ℤ) : ℂ :=
  ∫ ξ : UnitAddCircle, g ξ * fourier x ξ ∂AddCircle.haarAddCircle

lemma discreteFourierInv_def (g : UnitAddCircle → ℂ) (x : ℤ) :
    discreteFourierInv g x = ∫ ξ : UnitAddCircle, g ξ * fourier x ξ ∂AddCircle.haarAddCircle := by
  rfl

/-- The Ionescu--Wainger major-arc multiplier operator on $\mathbb{Z}$:
$f \mapsto \mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon, \mathcal{R}_{\leq N}}[\mathfrak{m}]
\mathcal{F}_{\mathbb{Z}} f)$. -/
noncomputable def ionescuWaingerOp (ε : ℝ) (N : ℕ) (m : ℝ → ℂ) (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  discreteFourierInv (fun ξ ↦ majorArcMultiplier ε N m ξ * discreteFourier f ξ) x

lemma ionescuWaingerOp_def (ε : ℝ) (N : ℕ) (m : ℝ → ℂ) (f : ℤ → ℂ) (x : ℤ) :
    ionescuWaingerOp ε N m f x =
      discreteFourierInv (fun ξ ↦ majorArcMultiplier ε N m ξ * discreteFourier f ξ) x := by
  rfl

/-- The $\ell^p(\mathbb{Z})$ norm $(\sum_{x \in \mathbb{Z}} |f(x)|^p)^{1/p}$. -/
noncomputable def seqLpNorm (p : ℝ) (f : ℤ → ℂ) : ℝ :=
  (∑' x : ℤ, ‖f x‖ ^ p) ^ (1 / p)

lemma seqLpNorm_def (p : ℝ) (f : ℤ → ℂ) :
    seqLpNorm p f = (∑' x : ℤ, ‖f x‖ ^ p) ^ (1 / p) := by
  rfl

lemma seqLpNorm_nonneg (p : ℝ) (f : ℤ → ℂ) : 0 ≤ seqLpNorm p f := by
  rw [seqLpNorm_def]
  exact Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-! ### Finite Cyclic Group $\mathbb{Z}/Q\mathbb{Z}$ Operators and Projections -/

/-- Additive Fourier character $(x, a) \mapsto e(x a / Q)$ on $\mathbb{Z}/Q\mathbb{Z}$. -/
noncomputable def zmodChar (Q : ℕ) (x a : ZMod Q) : ℂ :=
  eChar (((x.val * a.val : ℕ) : ℝ) / (Q : ℝ))

lemma zmodChar_def (Q : ℕ) (x a : ZMod Q) :
    zmodChar Q x a = eChar (((x.val * a.val : ℕ) : ℝ) / (Q : ℝ)) := by
  rfl

lemma zmodChar_eq_eChar_int (Q : ℕ) [NeZero Q] (x a : ℤ) :
    zmodChar Q (x : ZMod Q) (a : ZMod Q) = eChar ((x * a : ℤ) / (Q : ℝ)) := by
  rw [zmodChar_def]
  have hmod : (((x : ZMod Q).val : ℤ) * ((a : ZMod Q).val : ℤ)) ≡ x * a [ZMOD (Q : ℤ)] := by
    rw [ZMod.val_intCast, ZMod.val_intCast]
    exact (Int.mod_modEq x Q).mul (Int.mod_modEq a Q)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hreal : ((((x : ZMod Q).val * (a : ZMod Q).val : ℕ) : ℝ)) / (Q : ℝ) =
      ((x * a : ℤ) : ℝ) / (Q : ℝ) + (k : ℝ) := by
    have hint : (((x : ZMod Q).val * (a : ZMod Q).val : ℕ) : ℤ) = x * a + (Q : ℤ) * k := by
      push_cast; linarith
    have hcast : ((((x : ZMod Q).val * (a : ZMod Q).val : ℕ) : ℝ)) =
        ((x * a : ℤ) : ℝ) + (Q : ℝ) * (k : ℝ) := by
      exact_mod_cast hint
    rw [hcast, add_div, mul_div_cancel_left₀ _ hQ_ne]
  rw [← Complex.ofReal_div, hreal, Complex.ofReal_add, Complex.ofReal_intCast, eChar_add_int]
  push_cast
  rfl

@[simp]
lemma zmodChar_zero_left (Q : ℕ) (a : ZMod Q) :
    zmodChar Q 0 a = 1 := by
  simp [zmodChar_def]

@[simp]
lemma zmodChar_zero_right (Q : ℕ) (x : ZMod Q) :
    zmodChar Q x 0 = 1 := by
  simp [zmodChar_def]

lemma zmodChar_add_left (Q : ℕ) [NeZero Q] (x y a : ZMod Q) :
    zmodChar Q (x + y) a = zmodChar Q x a * zmodChar Q y a := by
  rcases ZMod.intCast_surjective x with ⟨x', rfl⟩
  rcases ZMod.intCast_surjective y with ⟨y', rfl⟩
  rcases ZMod.intCast_surjective a with ⟨a', rfl⟩
  rw [← Int.cast_add, zmodChar_eq_eChar_int, zmodChar_eq_eChar_int, zmodChar_eq_eChar_int,
    ← eChar_add]
  congr 1
  push_cast
  ring

lemma zmodChar_neg_left (Q : ℕ) [NeZero Q] (x a : ZMod Q) :
    zmodChar Q (-x) a = (zmodChar Q x a)⁻¹ := by
  rcases ZMod.intCast_surjective x with ⟨x', rfl⟩
  rcases ZMod.intCast_surjective a with ⟨a', rfl⟩
  rw [← Int.cast_neg, zmodChar_eq_eChar_int, zmodChar_eq_eChar_int, ← eChar_neg]
  congr 1
  push_cast
  ring

@[simp]
lemma norm_zmodChar (Q : ℕ) (x a : ZMod Q) :
    ‖zmodChar Q x a‖ = 1 := by
  rw [zmodChar_def]
  exact_mod_cast norm_eChar_real (((x.val * a.val : ℕ) : ℝ) / (Q : ℝ))

/-- Normalized $\ell^p(\mathbb{Z}/Q\mathbb{Z})$ norm
$\|F\|_{\ell^p(\mathbb{Z}/Q\mathbb{Z})} = (\frac{1}{Q} \sum_{x \in \mathbb{Z}/Q\mathbb{Z}}
|F(x)|^p)^{1/p}$. -/
noncomputable def zmodLpNorm (Q : ℕ) [NeZero Q] (p : ℝ) (F : ZMod Q → ℂ) : ℝ :=
  ((1 / (Q : ℝ)) * ∑ x : ZMod Q, ‖F x‖ ^ p) ^ (1 / p)

lemma zmodLpNorm_def (Q : ℕ) [NeZero Q] (p : ℝ) (F : ZMod Q → ℂ) :
    zmodLpNorm Q p F = ((1 / (Q : ℝ)) * ∑ x : ZMod Q, ‖F x‖ ^ p) ^ (1 / p) := by
  rfl

lemma zmodLpNorm_nonneg (Q : ℕ) [NeZero Q] (p : ℝ) (F : ZMod Q → ℂ) :
    0 ≤ zmodLpNorm Q p F := by
  rw [zmodLpNorm_def]
  refine Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)) _
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- Finite Fourier transform $\mathcal{F}_{\mathbb{Z}/Q\mathbb{Z}} F(a) =
\frac{1}{Q} \sum_{x \in \mathbb{Z}/Q\mathbb{Z}} F(x) e(-x a / Q)$. -/
noncomputable def zmodFourier (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (a : ZMod Q) : ℂ :=
  (1 / (Q : ℝ)) * ∑ x : ZMod Q, F x * zmodChar Q (-x) a

lemma zmodFourier_def (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (a : ZMod Q) :
    zmodFourier Q F a = (1 / (Q : ℝ)) * ∑ x : ZMod Q, F x * zmodChar Q (-x) a := by
  rfl

/-- Inverse finite Fourier transform $\mathcal{F}_{\mathbb{Z}/Q\mathbb{Z}}^{-1} G(x) =
\sum_{a \in \mathbb{Z}/Q\mathbb{Z}} G(a) e(x a / Q)$. -/
noncomputable def zmodFourierInv (Q : ℕ) [NeZero Q] (G : ZMod Q → ℂ) (x : ZMod Q) : ℂ :=
  ∑ a : ZMod Q, G a * zmodChar Q x a

lemma zmodFourierInv_def (Q : ℕ) [NeZero Q] (G : ZMod Q → ℂ) (x : ZMod Q) :
    zmodFourierInv Q G x = ∑ a : ZMod Q, G a * zmodChar Q x a := by
  rfl

/-- Fourier projection $P_N^{(Q)}$ onto frequencies $a \in \mathbb{Z}/Q\mathbb{Z}$ whose reduced
denominator $Q / \gcd(a, Q)$ is at most $N$. -/
noncomputable def projCanonicalZMod (Q N : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (x : ZMod Q) : ℂ :=
  ∑ a : ZMod Q,
    (if Q / Nat.gcd a.val Q ≤ N then (1 : ℂ) else 0) * zmodFourier Q F a * zmodChar Q x a

lemma projCanonicalZMod_def (Q N : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (x : ZMod Q) :
    projCanonicalZMod Q N F x =
      ∑ a : ZMod Q,
        (if Q / Nat.gcd a.val Q ≤ N then (1 : ℂ) else 0) * zmodFourier Q F a * zmodChar Q x a := by
  rfl

/-- Fourier projection $D_Q$ onto primitive frequencies $a \in \mathbb{Z}/Q\mathbb{Z}$ with
$\gcd(a, Q) = 1$. -/
noncomputable def projPrimitiveZMod (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (x : ZMod Q) : ℂ :=
  ∑ a : ZMod Q,
    (if Nat.Coprime a.val Q then (1 : ℂ) else 0) * zmodFourier Q F a * zmodChar Q x a

lemma projPrimitiveZMod_def (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (x : ZMod Q) :
    projPrimitiveZMod Q F x =
      ∑ a : ZMod Q,
        (if Nat.Coprime a.val Q then (1 : ℂ) else 0) * zmodFourier Q F a * zmodChar Q x a := by
  rfl

/-- Averaging operator $E_q f(x) = \frac{1}{q} \sum_{y \in \mathbb{Z}/q\mathbb{Z}} f(y)$ on
$\mathbb{Z}/q\mathbb{Z}$. -/
noncomputable def avgZMod (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (_x : ZMod q) : ℂ :=
  (1 / (q : ℝ)) * ∑ y : ZMod q, f y

lemma avgZMod_def (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (x : ZMod q) :
    avgZMod q f x = (1 / (q : ℝ)) * ∑ y : ZMod q, f y := by
  rfl

/-! ### Franchetti Constant $C_p(\theta)$ -/

/-- The Franchetti constant
$C_p(\theta) = (\theta^{p-1} + (1 - \theta)^{p-1})^{1/p}
(\theta^{1/(p-1)} + (1 - \theta)^{1/(p-1)})^{(p-1)/p}$ for $p \in (1, \infty)$ and
$\theta \in (0, 1)$. -/
noncomputable def franchettiConst (p θ : ℝ) : ℝ :=
  (θ ^ (p - 1) + (1 - θ) ^ (p - 1)) ^ (1 / p) *
    (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) ^ ((p - 1) / p)

lemma franchettiConst_def (p θ : ℝ) :
    franchettiConst p θ =
      (θ ^ (p - 1) + (1 - θ) ^ (p - 1)) ^ (1 / p) *
        (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) ^ ((p - 1) / p) := by
  rfl

/-! ### Positivity, Operator-Norm Helpers, and Finite Fourier Inversion -/

lemma seqLpNorm_pos {p : ℝ} {f : ℤ → ℂ}
    (hf_lp : Summable (fun x ↦ ‖f x‖ ^ p)) (hf0 : f ≠ 0) : 0 < seqLpNorm p f := by
  rw [seqLpNorm_def]
  refine Real.rpow_pos_of_pos ?_ _
  have hne : ∃ x : ℤ, f x ≠ 0 := Function.ne_iff.mp hf0
  rcases hne with ⟨x₀, hx₀⟩
  have hterm : 0 < ‖f x₀‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₀) p
  exact lt_of_lt_of_le hterm (hf_lp.le_tsum x₀ fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) p)

lemma zmodLpNorm_pos (Q : ℕ) [NeZero Q] (p : ℝ) {F : ZMod Q → ℂ}
    (hF0 : F ≠ 0) : 0 < zmodLpNorm Q p F := by
  rw [zmodLpNorm_def]
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  refine Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr hQ) ?_) _
  rcases Function.ne_iff.mp hF0 with ⟨x₀, hx₀⟩
  have hterm : 0 < ‖F x₀‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₀) p
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ x₀))

lemma zmodChar_comm (Q : ℕ) (x a : ZMod Q) :
    zmodChar Q x a = zmodChar Q a x := by
  simp only [zmodChar_def, mul_comm x.val a.val]

lemma zmodChar_sum_eq_ite (Q : ℕ) [NeZero Q] (a : ZMod Q) :
    ∑ x : ZMod Q, zmodChar Q x a = if a = 0 then (Q : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ZMod.card]
  · have hQ1 : 1 < Q := by
      by_contra hle
      have hQeq : Q = 1 := by have := NeZero.pos Q; omega
      subst hQeq
      exact ha (Subsingleton.elim a 0)
    have h1 : zmodChar Q (1 : ZMod Q) a ≠ 1 := by
      rw [zmodChar_def, ZMod.val_one'' hQ1.ne', one_mul, eChar_def]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hratio : ((a.val : ℂ) / (Q : ℂ)) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (Q : ℂ))
            = 2 * Real.pi * Complex.I * (((a.val : ℕ) : ℝ) / (Q : ℝ) : ℝ) := by push_cast; rfl
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by simpa [Complex.ofReal_div] using hk
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
      have hratioR : (a.val : ℝ) / (Q : ℝ) = (k : ℝ) := by
        apply Complex.ofReal_injective
        push_cast
        exact hratio
      have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
      have ha_pos : (0 : ℝ) < a.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
        intro h0; exact ha (by rw [← ZMod.natCast_zmod_val a, h0]; simp)))
      have ha_lt : (a.val : ℝ) < Q := Nat.cast_lt.mpr (ZMod.val_lt a)
      have hk0 : (0 : ℝ) < k := by rw [← hratioR]; positivity
      have hk1 : (k : ℝ) < 1 := by rw [← hratioR]; rwa [div_lt_one hQpos]
      have hk_int : (0 : ℤ) < k := Int.cast_pos.mp hk0
      have hk_int1 : k < 1 := Int.cast_lt.mp (by simpa using hk1)
      omega
    have hshift : zmodChar Q (1 : ZMod Q) a * ∑ x : ZMod Q, zmodChar Q x a =
        ∑ x : ZMod Q, zmodChar Q x a := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod Q, zmodChar Q 1 a * zmodChar Q x a
          = ∑ x : ZMod Q, zmodChar Q (1 + x) a := by
            refine Finset.sum_congr rfl fun x _ ↦ (zmodChar_add_left Q 1 x a).symm
        _ = ∑ x : ZMod Q, zmodChar Q x a :=
            Fintype.sum_equiv (Equiv.addLeft (1 : ZMod Q)) _ _ fun _ ↦ rfl
    have hmul0 : (zmodChar Q (1 : ZMod Q) a - 1) * ∑ x : ZMod Q, zmodChar Q x a = 0 := by
      rw [sub_mul, hshift, one_mul, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr h1)

lemma zmodFourierInv_zmodFourier (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (x : ZMod Q) :
    zmodFourierInv Q (zmodFourier Q F) x = F x := by
  simp only [zmodFourierInv_def, zmodFourier_def]
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  simp only [Complex.ofReal_natCast]
  calc ∑ a : ZMod Q, (1 / (Q : ℂ) * ∑ y : ZMod Q, F y * zmodChar Q (-y) a) * zmodChar Q x a
      = ∑ a : ZMod Q, ∑ y : ZMod Q, 1 / (Q : ℂ) * (F y * zmodChar Q (x - y) a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sub_eq_add_neg, zmodChar_add_left]
        ring
    _ = ∑ y : ZMod Q, ∑ a : ZMod Q, 1 / (Q : ℂ) * (F y * zmodChar Q (x - y) a) :=
        Finset.sum_comm
    _ = 1 / (Q : ℂ) * ∑ y : ZMod Q, F y * ∑ a : ZMod Q, zmodChar Q (x - y) a := by
        simp_rw [← Finset.mul_sum]
    _ = 1 / (Q : ℂ) * ∑ y : ZMod Q, F y * (if x - y = 0 then (Q : ℂ) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1
        calc ∑ a : ZMod Q, zmodChar Q (x - y) a
            = ∑ a : ZMod Q, zmodChar Q a (x - y) :=
              Finset.sum_congr rfl fun a _ ↦ zmodChar_comm Q (x - y) a
          _ = if x - y = 0 then (Q : ℂ) else 0 := zmodChar_sum_eq_ite Q (x - y)
    _ = F x := by
        simp_rw [sub_eq_zero, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        field_simp [hQ]

end

end Papers.arxiv_2609_16426
