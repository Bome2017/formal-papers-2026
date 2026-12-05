module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan, "The spectrum of
   $(ξα^n)$ can be uncountable", arXiv:2609.07714, https://arxiv.org/abs/2609.07714. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan,
"The spectrum of $(\xi\alpha^n)$ can be uncountable", arXiv:2609.07714 (v1),
https://arxiv.org/abs/2609.07714. Original paper copyright (c) 2026 Hikmet Burak Özcan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2609_07714/README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.MetricSpectrum
public import TauCeti.NumberTheory.Pisot.Basic

import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Elementary Empty-Spectrum Cases for Exponential Sequences

This module formalizes the three elementary empty-spectrum cases for the Mendès France spectrum
$\mathrm{sp}((\xi \alpha^n)_{n \ge 1})$ discussed in Section 1 of Hikmet Burak Özcan,
*The spectrum of $(\xi\alpha^n)$ can be uncountable* (`arXiv:2609.07714v1`), proved in Lean with
standard axioms:

1. **Integer multiplier and integer base** ($\xi, \alpha \in \mathbb{Z}$): $\xi \alpha^n \in
   \mathbb{Z}$ for every $n \in \mathbb{N}$, so $\xi \alpha^n - n\theta \equiv -n\theta \pmod{1}$
   and $\mathrm{sp}((\xi \alpha^n)_{n \ge 1}) = \emptyset$.
2. **Rational multiplier and integer base** ($\xi \in \mathbb{Q}, \alpha \in \mathbb{Z}$): the
   powers $\alpha^n$ are eventually periodic modulo the denominator of $\xi$, making the fractional
   parts $\{\xi \alpha^n\}$ eventually periodic with some period $M \ge 1$. Along each residue class
   $n = M k + r$, the twisted sequence $\xi \alpha^n - n\theta$ eventually agrees modulo $1$ with
   $k (-M\theta) + c_r$, which is equidistributed modulo $1$ whenever $\theta$ is irrational; hence
   $\mathrm{sp}((\xi \alpha^n)_{n \ge 1}) = \emptyset$.
3. **Pisot base with unit multiplier** ($\xi = 1$, `TauCeti.IsPisot α`): expressing the algebraic
   traces $\mathrm{Tr}_{\mathbb{Q}(\alpha)/\mathbb{Q}}(\alpha^n) \in \mathbb{Z}$ as sums of $n$-th
   powers of the complex embeddings of $\mathbb{Q}(\alpha)$ shows that $\|\alpha^n\| \to 0$ (and
   $\alpha^n - \mathrm{round}(\alpha^n) \to 0$) as $n \to \infty$, whence asymptotic perturbation
   invariance yields $\mathrm{sp}((\alpha^n)_{n \ge 1}) = \emptyset$. This is instantiated on the
   irrational quadratic Pisot number $\varphi = (1 + \sqrt{5}) / 2$ (`Real.goldenRatio`).

## Main declarations

- `Real.mendesFranceSpectrum_intCast_mul_intCast_pow_eq_empty`: empty Mendès France spectrum for
  $n \mapsto \xi \alpha^n$ when $\xi, \alpha \in \mathbb{Z}$.
- `Real.mendesFranceSpectrum_eq_empty_of_eventually_periodic_fract`: any real sequence whose
  fractional parts are eventually periodic with period $M \ge 1$ has empty Mendès France spectrum.
- `Real.exists_eventually_periodic_fract_ratCast_mul_intCast_pow`: eventual periodicity of the
  fractional parts $\{\xi \alpha^n\}$ for $\xi \in \mathbb{Q}$ and $\alpha \in \mathbb{Z}$.
- `Real.mendesFranceSpectrum_ratCast_mul_intCast_pow_eq_empty`: empty Mendès France spectrum for
  $n \mapsto \xi \alpha^n$ when $\xi \in \mathbb{Q}$ and $\alpha \in \mathbb{Z}$.
- `TauCeti.IsPisot.tendsto_distInt_pow_zero`, `TauCeti.IsPisot.tendsto_sub_round_pow_zero`: for any
  Pisot number $\alpha$, $\|\alpha^n\| \to 0$ and $\alpha^n - \mathrm{round}(\alpha^n) \to 0$ as
  $n \to \infty$.
- `Real.mendesFranceSpectrum_eq_empty_of_tendsto_distInt_zero`: any sequence $s$ with
  $\|s_n\| \to 0$ has empty Mendès France spectrum.
- `Real.mendesFranceSpectrum_pow_eq_empty_of_isPisot`: empty Mendès France spectrum for
  $n \mapsto \alpha^n$ whenever $\alpha$ is a Pisot number.
- `Real.mendesFranceSpectrum_goldenRatio_pow_eq_empty`: concrete empty-spectrum benchmark on powers
  of the golden ratio $\varphi = (1 + \sqrt{5}) / 2$.

## Source correspondence

- `uncountable_spectrum.tex` (`arXiv:2609.07714v1`), Section 1
  (Introduction, elementary empty-spectrum cases preceding the two metric observations):
  `Real.mendesFranceSpectrum_intCast_mul_intCast_pow_eq_empty`,
  `Real.mendesFranceSpectrum_eq_empty_of_eventually_periodic_fract`,
  `Real.exists_eventually_periodic_fract_ratCast_mul_intCast_pow`,
  `Real.mendesFranceSpectrum_ratCast_mul_intCast_pow_eq_empty`,
  `TauCeti.IsPisot.tendsto_distInt_pow_zero`, `TauCeti.IsPisot.tendsto_sub_round_pow_zero`,
  `Real.mendesFranceSpectrum_eq_empty_of_tendsto_distInt_zero`,
  `Real.mendesFranceSpectrum_pow_eq_empty_of_isPisot`,
  `Real.mendesFranceSpectrum_goldenRatio_pow_eq_empty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Real

/-! ### Integer multiplier and integer base -/

/-- For any integers $\xi, \alpha \in \mathbb{Z}$, the exponential sequence
$n \mapsto \xi \alpha^n$ takes integer values and therefore has empty Mendès France spectrum. -/
theorem mendesFranceSpectrum_intCast_mul_intCast_pow_eq_empty (ξ α : ℤ) :
    mendesFranceSpectrum (fun n : ℕ ↦ (ξ : ℝ) * (α : ℝ) ^ n) = ∅ := by
  have heq : (fun n : ℕ ↦ (ξ : ℝ) * (α : ℝ) ^ n) = fun n : ℕ ↦ ((ξ * α ^ n : ℤ) : ℝ) := by
    ext n
    push_cast
    rfl
  rw [heq]
  exact mendesFranceSpectrum_intCast_eq_empty fun n ↦ ξ * α ^ n

/-! ### Eventually periodic fractional parts and rational-integer exponentials -/

private lemma fract_sub_eq_of_fract_eq {a b : ℝ} (h : Int.fract a = Int.fract b) (t : ℝ) :
    Int.fract (a - t) = Int.fract (b - t) := by
  have ha : a - t = (Int.fract a - t) + (⌊a⌋ : ℝ) := by
    linear_combination -Int.fract_add_floor a
  have hb : b - t = (Int.fract b - t) + (⌊b⌋ : ℝ) := by
    linear_combination -Int.fract_add_floor b
  rw [ha, hb, Int.fract_add_intCast, Int.fract_add_intCast, h]

private lemma fract_add_mul_eq_of_eventually_periodic {s : ℕ → ℝ} {M N₀ : ℕ}
    (hper : ∀ n ≥ N₀, Int.fract (s (n + M)) = Int.fract (s n)) {n : ℕ} (hn : N₀ ≤ n) (d : ℕ) :
    Int.fract (s (n + M * d)) = Int.fract (s n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc,
      hper (n + M * d) (Nat.le_trans hn (Nat.le_add_right n (M * d))), ih]

/-- If the fractional parts $\{s_n\}$ of $s : \mathbb{N} \to \mathbb{R}$ are eventually periodic
with period $M \ge 1$ starting at $N_0 \in \mathbb{N}$, then the Mendès France spectrum of $s$ is
empty. -/
theorem mendesFranceSpectrum_eq_empty_of_eventually_periodic_fract {s : ℕ → ℝ} {M N₀ : ℕ}
    (hM : 1 ≤ M) (hper : ∀ n ≥ N₀, Int.fract (s (n + M)) = Int.fract (s n)) :
    mendesFranceSpectrum s = ∅ := by
  ext θ
  simp only [mem_mendesFranceSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_and,
    Classical.not_not]
  intro _ hθ_irr
  refine isEquidistributedModOne_of_arithProg hM fun r _ ↦ ?_
  have hslope_irr : Irrational (-(M : ℝ) * θ) := by
    rw [neg_mul]
    exact (hθ_irr.natCast_mul (Nat.one_le_iff_ne_zero.mp hM)).neg
  have haff : IsEquidistributedModOne
      (fun k : ℕ ↦ (k : ℝ) * (-(M : ℝ) * θ) + (s (M * N₀ + r) - (r : ℝ) * θ)) :=
    (isEquidistributedModOne_nat_mul_add_iff (-(M : ℝ) * θ)
      (s (M * N₀ + r) - (r : ℝ) * θ)).mpr hslope_irr
  refine haff.congr_eventually ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun k hk ↦ ?_⟩
  have hMN₀ : N₀ ≤ M * N₀ + r :=
    Nat.le_trans (by simpa only [one_mul] using Nat.mul_le_mul_right N₀ hM)
      (Nat.le_add_right (M * N₀) r)
  have hidx : M * k + r = (M * N₀ + r) + M * (k - N₀) := by
    have hk_eq : N₀ + (k - N₀) = k := Nat.add_sub_of_le hk
    calc M * k + r
      _ = M * (N₀ + (k - N₀)) + r := by rw [hk_eq]
      _ = (M * N₀ + r) + M * (k - N₀) := by ring
  have hfract_s : Int.fract (s (M * k + r)) = Int.fract (s (M * N₀ + r)) := by
    rw [hidx]
    exact fract_add_mul_eq_of_eventually_periodic hper hMN₀ (k - N₀)
  have hlin : (k : ℝ) * (-(M : ℝ) * θ) + (s (M * N₀ + r) - (r : ℝ) * θ) =
      s (M * N₀ + r) - ((M * k + r : ℕ) : ℝ) * θ := by
    push_cast
    ring
  rw [hlin]
  exact (fract_sub_eq_of_fract_eq hfract_s (((M * k + r : ℕ) : ℝ) * θ)).symm

private lemma exists_lt_pow_zmod_eq (q : ℕ) [NeZero q] (a : ZMod q) :
    ∃ n₀ n₁ : ℕ, n₀ < n₁ ∧ a ^ n₀ = a ^ n₁ := by
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin (q + 1)) := by
    rw [ZMod.card q, Fintype.card_fin]
    exact Nat.lt_succ_self q
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (q + 1) ↦ a ^ (k : ℕ)) hcard
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | hval | hgt
  · exact ⟨i, j, hlt, heq⟩
  · exact absurd (Fin.ext hval) hij
  · exact ⟨j, i, hgt, heq.symm⟩

/-- For any rational multiplier $\xi \in \mathbb{Q}$ and integer base $\alpha \in \mathbb{Z}$, the
fractional-part sequence $n \mapsto \{\xi \alpha^n\}$ is eventually periodic with some positive
period $M \ge 1$. -/
theorem exists_eventually_periodic_fract_ratCast_mul_intCast_pow (ξ : ℚ) (α : ℤ) :
    ∃ M N₀ : ℕ, 1 ≤ M ∧
      ∀ n ≥ N₀, Int.fract ((ξ : ℝ) * (α : ℝ) ^ (n + M)) = Int.fract ((ξ : ℝ) * (α : ℝ) ^ n) := by
  have hne : NeZero ξ.den := ⟨ξ.pos.ne'⟩
  obtain ⟨n₀, n₁, hlt, hpow_eq⟩ := exists_lt_pow_zmod_eq ξ.den (α : ZMod ξ.den)
  refine ⟨n₁ - n₀, n₀, by omega, fun n hn ↦ ?_⟩
  have hdvd : (ξ.den : ℤ) ∣ α ^ (n + (n₁ - n₀)) - α ^ n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show n₀ + d + (n₁ - n₀) = d + n₁ by omega, show n₀ + d = d + n₀ by omega,
      pow_add, pow_add, hpow_eq, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hden_ne : (ξ.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.pos.ne'
  have hk_real : (α : ℝ) ^ (n + (n₁ - n₀)) - (α : ℝ) ^ n = (ξ.den : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  have hstep : (ξ : ℝ) * (α : ℝ) ^ (n + (n₁ - n₀)) =
      (ξ : ℝ) * (α : ℝ) ^ n + ((ξ.num * k : ℤ) : ℝ) := by
    have hdiff : (ξ : ℝ) * (α : ℝ) ^ (n + (n₁ - n₀)) - (ξ : ℝ) * (α : ℝ) ^ n =
        ((ξ.num * k : ℤ) : ℝ) := by
      rw [← mul_sub, hk_real, Rat.cast_def]
      push_cast
      field_simp
    linarith
  rw [hstep, Int.fract_add_intCast]

/-- For any rational multiplier $\xi \in \mathbb{Q}$ and integer base $\alpha \in \mathbb{Z}$, the
exponential sequence $n \mapsto \xi \alpha^n$ has empty Mendès France spectrum. -/
theorem mendesFranceSpectrum_ratCast_mul_intCast_pow_eq_empty (ξ : ℚ) (α : ℤ) :
    mendesFranceSpectrum (fun n : ℕ ↦ (ξ : ℝ) * (α : ℝ) ^ n) = ∅ := by
  obtain ⟨M, N₀, hM, hper⟩ := exists_eventually_periodic_fract_ratCast_mul_intCast_pow ξ α
  exact mendesFranceSpectrum_eq_empty_of_eventually_periodic_fract hM hper

end Real

/-! ### Pisot bases and asymptotic nearest-integer decay -/

namespace TauCeti

namespace IsPisot

open IntermediateField Polynomial

/-- For any Pisot number $\alpha$, the nearest-integer distance $\|\alpha^n\|$ tends to $0$ as
$n \to \infty$. -/
theorem tendsto_distInt_pow_zero {α : ℝ} (hα : IsPisot α) :
    Filter.Tendsto (fun n : ℕ ↦ Real.distInt (α ^ n)) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨hα_int, _, hα_conj⟩ := isPisot_iff_minpoly_rat.mp hα
  have hα_rat : IsIntegral ℚ α := hα_int.tower_top
  have hfd : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα_rat
  set x₀ : ℚ⟮α⟯ := AdjoinSimple.gen ℚ α
  have hx₀_coe : (algebraMap ℚ⟮α⟯ ℝ) x₀ = α := AdjoinSimple.algebraMap_gen ℚ α
  have hx₀_int : IsIntegral ℤ x₀ :=
    (isIntegral_algebraMap_iff (B := ℝ)).mp (hx₀_coe.symm ▸ hα_int)
  have htr_int : ∀ n : ℕ, ∃ a : ℤ, (a : ℚ) = Algebra.trace ℚ ℚ⟮α⟯ (x₀ ^ n) := fun n ↦
    IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := ℚ⟮α⟯) (hx₀_int.pow n))
  choose a ha using htr_int
  let σ₀ : ℚ⟮α⟯ →ₐ[ℚ] ℂ := ((Algebra.ofId ℝ ℂ).restrictScalars ℚ).comp ℚ⟮α⟯.val
  have hσ₀_x₀ : σ₀ x₀ = (α : ℂ) := by
    change ((ℚ⟮α⟯.val x₀ : ℝ) : ℂ) = (α : ℂ)
    exact congrArg Complex.ofReal hx₀_coe
  have hconj_lt : ∀ σ ∈ Finset.univ.erase σ₀, ‖σ x₀‖ < 1 := by
    intro σ hσ
    have hne_σ : σ ≠ σ₀ := (Finset.mem_erase.mp hσ).1
    have hne_val : σ x₀ ≠ (α : ℂ) := by
      intro heq
      apply hne_σ
      let pb := adjoin.powerBasis hα_rat
      have hgen : pb.gen = x₀ := adjoin.powerBasis_gen hα_rat
      exact pb.algHom_ext (by rw [hgen, heq, hσ₀_x₀])
    have hmem_aroots : σ x₀ ∈ (minpoly ℚ α).aroots ℂ := by
      rw [mem_aroots]
      refine ⟨minpoly.ne_zero hα_rat, ?_⟩
      have haeval_x₀ : aeval x₀ (minpoly ℚ α) = 0 := by
        rw [← minpoly_gen ℚ α]
        exact minpoly.aeval ℚ x₀
      rw [aeval_algHom_apply, haeval_x₀, map_zero]
    exact hα_conj (σ x₀) hmem_aroots hne_val
  have hdiff_le : ∀ n : ℕ, |α ^ n - (a n : ℝ)| ≤ ∑ σ ∈ Finset.univ.erase σ₀, ‖σ x₀‖ ^ n := by
    intro n
    have hsum_emb : ((a n : ℤ) : ℂ) = ∑ σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, (σ x₀) ^ n := by
      have htr := trace_eq_sum_embeddings ℂ (K := ℚ) (L := ℚ⟮α⟯) (x := x₀ ^ n)
      rw [← ha n] at htr
      simpa only [eq_ratCast, Rat.cast_intCast, map_pow] using htr
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ ↦ (σ x₀) ^ n) (Finset.mem_univ σ₀)).symm
    rw [← hsum_emb, hσ₀_x₀] at hsplit
    have hsub_c : (((a n : ℝ) - α ^ n : ℝ) : ℂ) = ∑ σ ∈ Finset.univ.erase σ₀, (σ x₀) ^ n := by
      push_cast
      linear_combination hsplit
    have hnorm_eq : |α ^ n - (a n : ℝ)| = ‖(((a n : ℝ) - α ^ n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm_eq, hsub_c]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ by rw [norm_pow])
  have hsum_tendsto : Filter.Tendsto (fun n : ℕ ↦ ∑ σ ∈ Finset.univ.erase σ₀, ‖σ x₀‖ ^ n)
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.univ.erase σ₀, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun σ hσ ↦
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hconj_lt σ hσ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun n ↦ Real.distInt_nonneg (α ^ n))
    fun n ↦ (Real.distInt_le_abs_sub_int (α ^ n) (a n)).trans (hdiff_le n)

/-- For any Pisot number $\alpha$, the signed rounding error $\alpha^n - \mathrm{round}(\alpha^n)$
relative to the nearest integer tends to $0$ as $n \to \infty$. -/
theorem tendsto_sub_round_pow_zero {α : ℝ} (hα : IsPisot α) :
    Filter.Tendsto (fun n : ℕ ↦ α ^ n - (round (α ^ n) : ℝ)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hα.tendsto_distInt_pow_zero.congr fun n ↦ ?_
  rw [Real.distInt_def, Real.norm_eq_abs]

end IsPisot

end TauCeti

namespace Real

/-- Any sequence $s : \mathbb{N} \to \mathbb{R}$ whose distance $\|s_n\|$ to the nearest integer
tends to $0$ as $n \to \infty$ has empty Mendès France spectrum. -/
theorem mendesFranceSpectrum_eq_empty_of_tendsto_distInt_zero {s : ℕ → ℝ}
    (hs : Filter.Tendsto (fun n : ℕ ↦ distInt (s n)) Filter.atTop (nhds 0)) :
    mendesFranceSpectrum s = ∅ := by
  rw [← mendesFranceSpectrum_congr_tendsto_distInt_zero (s := fun _ ↦ 0)
    (by simpa only [sub_zero] using hs)]
  exact mendesFranceSpectrum_const_eq_empty 0

/-- For every Pisot number $\alpha$, the exponential sequence $n \mapsto \alpha^n$ has empty Mendès
France spectrum. -/
theorem mendesFranceSpectrum_pow_eq_empty_of_isPisot {α : ℝ} (hα : TauCeti.IsPisot α) :
    mendesFranceSpectrum (fun n : ℕ ↦ α ^ n) = ∅ :=
  mendesFranceSpectrum_eq_empty_of_tendsto_distInt_zero hα.tendsto_distInt_pow_zero

/-- Concrete intended-domain non-vacuity benchmark: the powers $n \mapsto \varphi^n$ of the
irrational quadratic Pisot number $\varphi = (1 + \sqrt{5}) / 2$ (`Real.goldenRatio`) have empty
Mendès France spectrum. -/
theorem mendesFranceSpectrum_goldenRatio_pow_eq_empty :
    mendesFranceSpectrum (fun n : ℕ ↦ goldenRatio ^ n) = ∅ :=
  mendesFranceSpectrum_pow_eq_empty_of_isPisot TauCeti.isPisot_goldenRatio

end Real
