module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2611_23180.PolySharpness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomially Sparse Abelian Cayley Walk Counterexamples (Proposition 4)

Polynomially sparse symmetric Cayley graphs on $\mathbb{Z}/(n+1)\mathbb{Z}$ (`\label{pr:poly}`)
demonstrating that the logarithmic-sparsity condition in Corollary 2 (`co:sparse`) cannot be
weakened to polynomial sparsity $n^\alpha$ ($\alpha \in (0, 1/2)$).

## Main declarations

- `ProbabilityTheory.polySharpnessSet`, `ProbabilityTheory.polySharpness_card_tendsto`,
  `ProbabilityTheory.polySharpness_spectralGap_lower`,
  `ProbabilityTheory.polySharpness_stdMixTime_upper`,
  `ProbabilityTheory.polySharpness_stdMixTime_lower`,
  `ProbabilityTheory.polySharpness_dist_limsup_lt_one`,
  `ProbabilityTheory.proposition_four_poly_sharpness`: Proposition 4 (`\label{pr:poly}`),
  constructing symmetric Cayley graphs on $\mathbb{Z}/(n+1)\mathbb{Z}$ with
  $|S_n| \sim (n+1)^\alpha$ ($\alpha \in (0, 1/2)$), $\mathrm{gap} = \Omega(1)$,
  $t_{\mathrm{mix}} = \Theta(\log n)$, and $\limsup_{n \to \infty} d_n(u \log n) < 1$
  for every $u > 0$.

## Source correspondence

`draft.tex` (`arXiv:2611.23180v1`, Section 3.2):
- `\label{pr:poly}`: `ProbabilityTheory.proposition_four_poly_sharpness`.

## Formalization notes

None.
-/

public section

open Filter Topology

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. Proposition 4 (`\label{pr:poly}`): polynomially sparse walks without cutoff -/

section PropFour

private lemma tendsto_log_nat_add_one_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_add_one_atTop

/-- Generator sparsity parameter $d(n) = \lfloor 10 \log(n+1) \rfloor$. -/
noncomputable def polySharpnessD (n : ℕ) : ℕ := Nat.floor (10 * Real.log (n + 1 : ℝ))

/-- Generator sparsity parameter $m(\alpha, n) = \lfloor (n+1)^\alpha / (40 \log(n+1)) \rfloor$. -/
noncomputable def polySharpnessM (α : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (((n + 1 : ℝ) ^ α) / (40 * Real.log (n + 1 : ℝ)))

private def PolyGoodAt (α : ℝ) (n : ℕ) : Prop :=
  3 ≤ n ∧ 0 < polySharpnessD n ∧ 0 < polySharpnessM α n ∧
    2 * polySharpnessM α n + 1 ≤ n + 1 ∧
    (n + 1 : ℝ) ^ α / (80 * Real.log (n + 1 : ℝ)) ≤ (polySharpnessM α n : ℝ) ∧
    2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessD n) ≤ 2 / 3 ∧
    2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessM α n) ≤ 2 / 3 ∧
    (2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1)) : ℝ) ^ 2 *
      (2 / (n + 1 : ℝ)) + 2 * (n + 1 : ℝ)⁻¹ < 1

private lemma polyGoodAt_eventually {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, PolyGoodAt α n := by
  have hlog := tendsto_log_nat_add_one_atTop
  have h10log : Tendsto (fun n : ℕ ↦ 10 * Real.log (n + 1 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hlog
  have h40log : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ)))
      atTop atTop :=
    ((tendsto_rpow_div_log_atTop hα0).const_mul_atTop (r := (40 : ℝ)⁻¹)
      (by norm_num)).congr fun n ↦ by ring
  have hd_ratio := tendsto_natFloor_div_atTop h10log
  have hm_ratio := tendsto_natFloor_div_atTop h40log
  have hlog2_rpow : Tendsto (fun n : ℕ ↦ (Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (-α))
      atTop (𝓝 0) := tendsto_pow_log_mul_rpow_atTop 2 (neg_lt_zero.mpr hα0)
  have hmain_lim : Tendsto (fun n : ℕ ↦
      (Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (2 * α - 1)) atTop (𝓝 0) :=
    tendsto_pow_log_mul_rpow_atTop 2 (by linarith)
  have hinv_lim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_add_one_atTop).congr
      fun n ↦ one_div (n + 1 : ℝ)
  have hm_ub : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (α - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp
      tendsto_natCast_add_one_atTop |>.congr fun n ↦ by dsimp; rw [neg_sub]
  have hev : ∀ᶠ n : ℕ in atTop, PolyGoodAt α n := by
    filter_upwards [Filter.eventually_ge_atTop 3, hlog.eventually_gt_atTop 1,
      h40log.eventually_ge_atTop 2,
      hd_ratio.eventually (Ici_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1)),
      hm_ratio.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hlog2_rpow.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 720)),
      hmain_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8000)),
      hinv_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
      hm_ub.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
      n hn3 hlog1 _hm2 hdr hmr hlog2 hmlim hinv hmu
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hd_ge : 9 * Real.log (n + 1 : ℝ) ≤ (polySharpnessD n : ℝ) := by
      have h := (le_div_iff₀ (by positivity : 0 < 10 * Real.log (n + 1 : ℝ))).mp hdr
      change _ ≤ (polySharpnessD n : ℝ) at h
      linarith
    have hd_pos : 0 < polySharpnessD n :=
      Nat.cast_pos (α := ℝ).mp (by linarith)
    have hm_ge : (n + 1 : ℝ) ^ α / (80 * Real.log (n + 1 : ℝ)) ≤ (polySharpnessM α n : ℝ) := by
      have h := (le_div_iff₀ (by positivity :
        0 < (n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ)))).mp hmr
      change _ ≤ (polySharpnessM α n : ℝ) at h
      linarith [show (1 / 2 : ℝ) * ((n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ))) =
        (n + 1 : ℝ) ^ α / (80 * Real.log (n + 1 : ℝ)) by ring]
    have hm_pos : 0 < polySharpnessM α n := Nat.floor_pos.mpr (by linarith)
    have hm_le : (polySharpnessM α n : ℝ) ≤ (n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ)) :=
      Nat.floor_le (by positivity)
    have hd_le : (polySharpnessD n : ℝ) ≤ 10 * Real.log (n + 1 : ℝ) := Nat.floor_le (by positivity)
    have hm_le_n : 2 * polySharpnessM α n + 1 ≤ n + 1 := by
      have h1 : (polySharpnessM α n : ℝ) ≤ (n + 1 : ℝ) ^ α :=
        hm_le.trans (div_le_self (by positivity) (by linarith))
      have h2 : (n + 1 : ℝ) ^ α ≤ (n + 1 : ℝ) / 4 := by
        calc (n + 1 : ℝ) ^ α
            = (n + 1 : ℝ) ^ (α - 1) * (n + 1 : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
          _ = (n + 1 : ℝ) ^ (α - 1) * (n + 1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ (1 / 4 : ℝ) * (n + 1 : ℝ) := mul_le_mul_of_nonneg_right hmu.le hn_pos.le
          _ = (n + 1 : ℝ) / 4 := by ring
      have h3_le : (2 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1)
      exact_mod_cast (by linarith : (2 * (polySharpnessM α n : ℝ) + 1 : ℝ) ≤ n + 1)
    have hsqrt_d : 2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessD n) ≤ 2 / 3 := by
      have hdiv : Real.log (n + 1 : ℝ) / polySharpnessD n ≤ 1 / 9 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]; linarith
      have hs := Real.sqrt_le_sqrt hdiv
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
      linarith
    have hsqrt_m : 2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessM α n) ≤ 2 / 3 := by
      have hdiv : Real.log (n + 1 : ℝ) / polySharpnessM α n ≤ 1 / 9 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
        have hmul := mul_le_mul_of_nonneg_right hlog2.le (Real.rpow_pos_of_pos hn_pos α).le
        rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
        have h9 : 9 * Real.log (n + 1 : ℝ) ≤
            (n + 1 : ℝ) ^ α / (80 * Real.log (n + 1 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hs := Real.sqrt_le_sqrt hdiv
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
      linarith
    have hprob :
        (2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1)) : ℝ) ^ 2 *
          (2 / (n + 1 : ℝ)) + 2 * (n + 1 : ℝ)⁻¹ < 1 := by
      have hm1 : (polySharpnessM α n : ℝ) ≤ (n + 1 : ℝ) ^ α :=
        hm_le.trans (div_le_self (by positivity) (by linarith))
      have hm_d :
          (2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1)) : ℝ) ≤
            62 * Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ α := by
        have h1 : (1 : ℝ) ≤ Real.log (n + 1 : ℝ) := hlog1.le
        have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ α := Real.one_le_rpow (by linarith) hα0.le
        nlinarith
      have hsq :
          (2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1)) : ℝ) ^ 2 *
            (2 / (n + 1 : ℝ)) ≤
            7688 * ((Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (2 * α - 1)) := by
        have h1 := pow_le_pow_left₀ (by positivity) hm_d 2
        have hpow : ((n + 1 : ℝ) ^ α) ^ 2 * (n + 1 : ℝ)⁻¹ = (n + 1 : ℝ) ^ (2 * α - 1) := by
          rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
          congr 1; ring
        calc _ ≤ (62 * Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ α) ^ 2 * (2 / (n + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 7688 * (Real.log (n + 1 : ℝ) ^ 2 * (((n + 1 : ℝ) ^ α) ^ 2 * (n + 1 : ℝ)⁻¹)) := by
              ring
          _ = _ := by rw [hpow]
      linarith
    exact ⟨hn3, hd_pos, hm_pos, hm_le_n, hm_ge, hsqrt_d, hsqrt_m, hprob⟩
  exact Filter.eventually_atTop.mp hev

/-- Index threshold beyond which the asymptotic estimates `PolyGoodAt` hold for
$\alpha \in (0, 1/2)$. -/
noncomputable def polySharpnessThreshold (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) : ℕ :=
  Classical.choose (polyGoodAt_eventually hα0 hα1)

private lemma polyGoodAt_of_ge_threshold {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) {n : ℕ}
    (hn : polySharpnessThreshold α hα0 hα1 ≤ n) : PolyGoodAt α n :=
  Classical.choose_spec (polyGoodAt_eventually hα0 hα1) n hn

private lemma exists_polySharpnessWitness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {n : ℕ} (hn : polySharpnessThreshold α hα0 hα1 ≤ n) :
    ∃ ω : Fin (polySharpnessD n + polySharpnessM α n) → ZMod (n + 1),
      Function.Injective (signedElem (polySharpnessM α n) ω) ∧
        spectralRadiusZMod (randomSymmMeasure fun i ↦ ω (Fin.castAdd (polySharpnessM α n) i)) <
          2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessD n) ∧
        (0 < polySharpnessM α n →
          spectralRadiusZMod (randomSymmMeasure fun j ↦ ω (Fin.natAdd (polySharpnessD n) j)) <
            2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessM α n)) := by
  have hg := polyGoodAt_of_ge_threshold hα0 hα1 hn
  have hprob :
      (2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1)) : ℝ) ^ 2 *
      (2 / ((n + 1 : ℕ) : ℝ)) +
      (if 0 < polySharpnessM α n then 2 else 1) * ((n + 1 : ℕ) : ℝ)⁻¹ < 1 := by
    push_cast; simpa [hg.2.2.1] using hg.2.2.2.2.2.2.2
  have h := exists_good_signedElem_tuple (polySharpnessM α n) hg.2.1 hg.2.2.2.1 hprob
  push_cast at h
  exact h

private noncomputable def polySharpnessWitness (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (n : ℕ) (hn : polySharpnessThreshold α hα0 hα1 ≤ n) :
    Fin (polySharpnessD n + polySharpnessM α n) → ZMod (n + 1) :=
  Classical.choose (exists_polySharpnessWitness hα0 hα1 hn)

private lemma polySharpnessWitness_spec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {n : ℕ} (hn : polySharpnessThreshold α hα0 hα1 ≤ n) :
    let ω := polySharpnessWitness α hα0 hα1 n hn
    Function.Injective (signedElem (polySharpnessM α n) ω) ∧
      spectralRadiusZMod (randomSymmMeasure fun i ↦ ω (Fin.castAdd (polySharpnessM α n) i)) <
        2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessD n) ∧
      spectralRadiusZMod (randomSymmMeasure fun j ↦ ω (Fin.natAdd (polySharpnessD n) j)) <
        2 * Real.sqrt (Real.log (n + 1 : ℝ) / polySharpnessM α n) := by
  have hg := polyGoodAt_of_ge_threshold hα0 hα1 hn
  have hsp := Classical.choose_spec (exists_polySharpnessWitness hα0 hα1 hn)
  exact ⟨hsp.1, hsp.2.1, hsp.2.2 hg.2.2.1⟩

/-- The symmetric generating set $S_n \subseteq \mathbb{Z}/(n+1)\mathbb{Z}$ from Proposition 4. -/
noncomputable def polySharpnessSet (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (n : ℕ) :
    Finset (ZMod (n + 1)) :=
  if hn : polySharpnessThreshold α hα0 hα1 ≤ n then
    Finset.univ.image (signedElem (polySharpnessM α n) (polySharpnessWitness α hα0 hα1 n hn))
  else if n = 0 then {0} else {1, -1}

lemma polySharpnessSet_nonempty (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (n : ℕ) :
    (polySharpnessSet α hα0 hα1 n).Nonempty := by
  by_cases hn : polySharpnessThreshold α hα0 hα1 ≤ n
  · simp only [polySharpnessSet, hn, ↓reduceDIte]
    have hm := (polyGoodAt_of_ge_threshold hα0 hα1 hn).2.2.1
    exact Finset.image_nonempty.mpr ⟨(false, Sum.inl ⟨0, hm⟩), Finset.mem_univ _⟩
  · simp only [polySharpnessSet, hn, ↓reduceDIte]
    split_ifs <;> simp

lemma polySharpnessSet_symm (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (n : ℕ) :
    ∀ s ∈ polySharpnessSet α hα0 hα1 n, -s ∈ polySharpnessSet α hα0 hα1 n := by
  by_cases hn : polySharpnessThreshold α hα0 hα1 ≤ n
  · simp only [polySharpnessSet, hn, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    rintro s ⟨⟨b, idx⟩, rfl⟩
    refine ⟨(!b, idx), ?_⟩
    exact signedElem_not _ _ b idx
  · simp only [polySharpnessSet, hn, ↓reduceDIte]
    split_ifs <;> simp [or_comm]

lemma polySharpnessSet_zero_notMem (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) {n : ℕ}
    (hn1 : 1 ≤ n) : (0 : ZMod (n + 1)) ∉ polySharpnessSet α hα0 hα1 n := by
  by_cases hn : polySharpnessThreshold α hα0 hα1 ≤ n
  · simp only [polySharpnessSet, hn, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨⟨b, idx⟩, h0⟩
    have hsp := polySharpnessWitness_spec hα0 hα1 hn
    have hflip := signedElem_not (polySharpnessM α n)
      (polySharpnessWitness α hα0 hα1 n hn) b idx
    rw [h0, neg_zero] at hflip
    have heq := hsp.1 (hflip.trans h0.symm)
    cases b <;> simp at heq
  · simp only [polySharpnessSet, hn, ↓reduceDIte, show n ≠ 0 by omega, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton]
    have _instNt : Nontrivial (ZMod (n + 1)) := ZMod.nontrivial_iff.mpr (by omega)
    have hne : (1 : ZMod (n + 1)) ≠ 0 := one_ne_zero
    exact fun h ↦ by rcases h with h | h <;> [exact hne h.symm; exact hne (neg_eq_zero.mp h.symm)]

private lemma spectralRadiusZMod_polySharpnessSet_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {n : ℕ} (hn : polySharpnessThreshold α hα0 hα1 ≤ n) :
    spectralRadiusZMod (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) < 2 / 3 := by
  have hg := polyGoodAt_of_ge_threshold hα0 hα1 hn
  have hsp := polySharpnessWitness_spec hα0 hα1 hn
  let m := polySharpnessM α n
  let d := polySharpnessD n
  let ω := polySharpnessWitness α hα0 hα1 n hn
  let μ := randomSymmMeasure fun i ↦ ω (Fin.castAdd m i)
  let σ := randomSymmMeasure fun j ↦ ω (Fin.natAdd d j)
  let θ : ℝ := (2 * m : ℝ) / (2 * (m + d * (2 * m + 1)) : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by have h1 : 1 ≤ d := hg.2.1; nlinarith) (by positivity)
  have hμ_lt : spectralRadiusZMod μ < 2 / 3 := lt_of_lt_of_le hsp.2.1 hg.2.2.2.2.2.1
  have hσ_lt : spectralRadiusZMod σ < 2 / 3 := lt_of_lt_of_le hsp.2.2 hg.2.2.2.2.2.2.1
  have hcard1 : 1 < n + 1 := by have := hg.1; omega
  have heq : cayleyWalkDist (polySharpnessSet α hα0 hα1 n) = fun x ↦
      (1 - θ) * abelianConv (symmIntervalDist (n + 1) m) μ x + θ * σ x := by
    ext x; simp only [polySharpnessSet, hn, ↓reduceDIte]
    exact cayleyWalkDist_signedElem_eq hg.2.1 hsp.1 x
  rw [spectralRadiusZMod_def]
  simp only [hcard1, ↓reduceDIte]
  refine (Finset.sup'_lt_iff _).mpr fun z hz ↦ ?_
  have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
  have hft : fourierTransformZMod (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) z =
      (1 - θ : ℂ) * (fourierTransformZMod (symmIntervalDist (n + 1) m) z *
        fourierTransformZMod μ z) + (θ : ℂ) * fourierTransformZMod σ z := by
    rw [heq, fourierTransformZMod_eq_sum_stdAddChar]
    have hlin : ∑ x : ZMod (n + 1), (((1 - θ) * abelianConv (symmIntervalDist (n + 1) m) μ x +
          θ * σ x : ℝ) : ℂ) * ZMod.stdAddChar (x * z) =
        (1 - θ : ℂ) * fourierTransformZMod (abelianConv (symmIntervalDist (n + 1) m) μ) z +
          (θ : ℂ) * fourierTransformZMod σ z := by
      simp only [fourierTransformZMod_eq_sum_stdAddChar, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_one, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]
    have hconv : abelianConv (symmIntervalDist (n + 1) m) μ =
        zmodConv (symmIntervalDist (n + 1) m) μ := by
      ext y; rw [abelianConv_apply, zmodConv_apply]
    rw [hlin, hconv, fourierTransformZMod_conv]
  have hnorm1 : ‖fourierTransformZMod (symmIntervalDist (n + 1) m) z‖ ≤ 1 := by
    rw [fourierTransformZMod_eq_sum_stdAddChar]
    calc ‖∑ x : ZMod (n + 1), (symmIntervalDist (n + 1) m x : ℂ) * ZMod.stdAddChar (x * z)‖
        ≤ ∑ x : ZMod (n + 1), ‖(symmIntervalDist (n + 1) m x : ℂ) * ZMod.stdAddChar (x * z)‖ :=
          norm_sum_le _ _
      _ = ∑ x : ZMod (n + 1), symmIntervalDist (n + 1) m x :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ((isProbDist_symmIntervalDist m hg.2.2.2.1).nonneg x),
              ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
      _ = 1 := (isProbDist_symmIntervalDist m hg.2.2.2.1).sum_eq_one
  have hbd : ‖fourierTransformZMod (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) z‖ ≤
      (1 - θ) * spectralRadiusZMod μ + θ * spectralRadiusZMod σ := by
    calc ‖fourierTransformZMod (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) z‖
        ≤ ‖(1 - θ : ℂ) * (fourierTransformZMod (symmIntervalDist (n + 1) m) z *
            fourierTransformZMod μ z)‖ + ‖(θ : ℂ) * fourierTransformZMod σ z‖ := by
          rw [hft]; exact norm_add_le _ _
      _ = (1 - θ) * (‖fourierTransformZMod (symmIntervalDist (n + 1) m) z‖ *
            ‖fourierTransformZMod μ z‖) + θ * ‖fourierTransformZMod σ z‖ := by
          rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * (1 * spectralRadiusZMod μ) + θ * spectralRadiusZMod σ := by
          gcongr
          · exact norm_fourierTransformZMod_le_spectralRadiusZMod μ hz0
          · exact norm_fourierTransformZMod_le_spectralRadiusZMod σ hz0
      _ = _ := by ring
  refine hbd.trans_lt ?_
  by_cases hθ0' : θ = 0
  · rw [hθ0']; simpa using hμ_lt
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0')
    have h1 : (1 - θ) * spectralRadiusZMod μ ≤ (1 - θ) * (2 / 3) := by
      nlinarith [hμ_lt, sub_nonneg.mpr hθ1]
    have h2 : θ * spectralRadiusZMod σ < θ * (2 / 3) := mul_lt_mul_of_pos_left hσ_lt hθ_pos
    linarith

lemma isIrreducibleAbelianWalk_polySharpnessSet (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (n : ℕ) :
    IsIrreducibleAbelianWalk (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) := by
  by_cases hn : polySharpnessThreshold α hα0 hα1 ≤ n
  · exact isIrreducibleAbelianWalk_of_spectralRadiusZMod_lt_one
      (isProbDist_cayleyWalkDist (polySharpnessSet_nonempty α hα0 hα1 n))
      ((spectralRadiusZMod_polySharpnessSet_lt hα0 hα1 hn).trans (by norm_num))
  · rw [isIrreducibleAbelianWalk_cayleyWalkDist_iff]
    simp only [polySharpnessSet, hn, ↓reduceDIte]
    split_ifs with h0
    · rw [eq_top_iff]; intro x _
      have hv : x.val = 0 := by have hx := x.val_lt; omega
      have hx0 : x = 0 := ZMod.val_injective (n + 1) (hv.trans ZMod.val_zero.symm)
      subst hx0; exact AddSubgroup.zero_mem _
    · rw [eq_top_iff]; intro x _
      have h1 : (1 : ZMod (n + 1)) ∈ AddSubgroup.closure ({1, -1} : Set (ZMod (n + 1))) :=
        AddSubgroup.subset_closure (by simp)
      have hx : x = x.val • (1 : ZMod (n + 1)) := by simp [nsmul_eq_mul]
      rw [hx]; simp only [Finset.coe_insert, Finset.coe_singleton]; exact nsmul_mem h1 x.val

theorem polySharpness_card_tendsto (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ ((polySharpnessSet α hα0 hα1 n).card : ℝ) / (n + 1 : ℝ) ^ α)
      atTop (𝓝 1) := by
  have hlog := tendsto_log_nat_add_one_atTop
  have hd_ratio := tendsto_natFloor_div_atTop
    (Tendsto.const_mul_atTop (r := (10 : ℝ)) (by norm_num) hlog)
  have h40 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ))) atTop atTop :=
    ((tendsto_rpow_div_log_atTop hα0).const_mul_atTop
      (by norm_num : (0 : ℝ) < (40 : ℝ)⁻¹)).congr fun n ↦ by ring
  have hm_ratio := tendsto_natFloor_div_atTop h40
  have hmain : Tendsto (fun n : ℕ ↦
      ((polySharpnessD n : ℝ) / (10 * Real.log (n + 1 : ℝ))) *
        ((polySharpnessM α n : ℝ) / ((n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ)))))
      atTop (𝓝 1) := by
    simpa [polySharpnessD, polySharpnessM] using hd_ratio.mul hm_ratio
  have hrem : Tendsto (fun n : ℕ ↦
      2 * (polySharpnessM α n + polySharpnessD n : ℝ) / (n + 1 : ℝ) ^ α) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ α / (20 * Real.log (n + 1 : ℝ)) + 20 * Real.log (n + 1 : ℝ)) /
          (n + 1 : ℝ) ^ α) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (20 * Real.log (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.const_mul_atTop (r := (20 : ℝ)) (by norm_num) hlog)).congr
          fun n ↦ one_div (20 * Real.log (n + 1 : ℝ))
      have h2 : Tendsto (fun n : ℕ ↦ 20 * (Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-α)))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_log_mul_rpow_atTop 1 (neg_lt_zero.mpr hα0))
      have h12 : Tendsto (fun n : ℕ ↦
          (20 * Real.log (n + 1 : ℝ))⁻¹ +
            20 * (Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-α))) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine h12.congr' ?_
      filter_upwards [hlog.eventually_gt_atTop 0] with n hln
      have hrp : (n + 1 : ℝ) ^ (-α) = ((n + 1 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by positivity) α
      field_simp [hln.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n + 1) α).ne']
      rw [hrp]; field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards with n
    have hln_nn : 0 ≤ Real.log (n + 1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
    have hd_le : (polySharpnessD n : ℝ) ≤ 10 * Real.log (n + 1 : ℝ) :=
      Nat.floor_le (mul_nonneg (by norm_num) hln_nn)
    have hm_le : (polySharpnessM α n : ℝ) ≤ (n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ)) :=
      Nat.floor_le
        (div_nonneg (Real.rpow_nonneg (by positivity) _) (mul_nonneg (by norm_num) hln_nn))
    have h40_eq : 2 * ((n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ))) =
        (n + 1 : ℝ) ^ α / (20 * Real.log (n + 1 : ℝ)) := by ring
    have hnum : 2 * (polySharpnessM α n + polySharpnessD n : ℝ) ≤
        (n + 1 : ℝ) ^ α / (20 * Real.log (n + 1 : ℝ)) + 20 * Real.log (n + 1 : ℝ) := by
      linarith
    exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by positivity) _)
  have hsum_lim : Tendsto (fun n : ℕ ↦
      ((polySharpnessD n : ℝ) / (10 * Real.log (n + 1 : ℝ))) *
        ((polySharpnessM α n : ℝ) / ((n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ)))) +
      2 * (polySharpnessM α n + polySharpnessD n : ℝ) / (n + 1 : ℝ) ^ α) atTop (𝓝 1) := by
    simpa using hmain.add hrem
  refine hsum_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (polySharpnessThreshold α hα0 hα1),
    hlog.eventually_gt_atTop 0] with n hn hln
  have hsp := polySharpnessWitness_spec hα0 hα1 hn
  have hcard : (polySharpnessSet α hα0 hα1 n).card =
      2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1)) := by
    simp only [polySharpnessSet, hn, ↓reduceDIte]
    rw [Finset.card_image_of_injective _ hsp.1, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
  rw [hcard]
  have hrp : (n + 1 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  push_cast; field_simp [hln.ne', hrp]; ring

theorem polySharpness_spectralGap_lower (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ abelianWalkSpectralGap (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) := by
  classical
  let n₀ := polySharpnessThreshold α hα0 hα1
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n₀ + 1) ↦
    abelianWalkSpectralGap (cayleyWalkDist (polySharpnessSet α hα0 hα1 k.1))
  have hc₀_pos : 0 < c₀ := by
    rw [Finset.lt_inf'_iff]
    intro k _
    by_cases hk : k.1 = 0
    · rw [abelianWalkSpectralGap_def]
      split_ifs with hex
      · exfalso; rcases hex with ⟨f, hf⟩
        have h0 : abelianVar f = 0 := by
          have hsub : ∀ x y : ZMod (k.1 + 1), x = y := fun x y ↦ by
            apply ZMod.val_injective; have hx := x.val_lt; have hy := y.val_lt; omega
          rw [← abelianVar_sub_const f (f 0)]
          have hzero : ∀ x : ZMod (k.1 + 1), f x - f 0 = 0 := fun x ↦ by
            rw [hsub x 0, sub_self]
          rw [abelianVar_eq_sum_sq_of_sum_eq_zero (by simp [hzero])]
          simp [hzero]
        linarith
      · norm_num
    · have _instNt : Nontrivial (ZMod (k.1 + 1)) := ZMod.nontrivial_iff.mpr (by omega)
      exact abelianWalkSpectralGap_pos_of_isIrreducible
        (isProbDist_cayleyWalkDist (polySharpnessSet_nonempty α hα0 hα1 k.1))
        (isIrreducibleAbelianWalk_polySharpnessSet α hα0 hα1 k.1)
  refine ⟨min (1 / 3) c₀, lt_min (by norm_num) hc₀_pos, fun n ↦ ?_⟩
  by_cases hn : n₀ ≤ n
  · refine (min_le_left _ _).trans ?_
    have hlt := spectralRadiusZMod_polySharpnessSet_lt hα0 hα1 hn
    linarith [one_sub_spectralRadiusZMod_le_abelianWalkSpectralGap
      (isProbDist_cayleyWalkDist (polySharpnessSet_nonempty α hα0 hα1 n))]
  · exact (min_le_right _ _).trans
      (Finset.inf'_le (f := fun k : Fin (n₀ + 1) ↦
        abelianWalkSpectralGap (cayleyWalkDist (polySharpnessSet α hα0 hα1 k.1)))
        (Finset.mem_univ ⟨n, by omega⟩))

theorem polySharpness_stdMixTime_upper (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      abelianWalkStdMixTime (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) ≤
        C * Real.log (n + 1 : ℝ) := by
  refine ⟨60, by norm_num, max (polySharpnessThreshold α hα0 hα1) 3, fun n hn ↦ ?_⟩
  have hn_th : polySharpnessThreshold α hα0 hα1 ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hlog_ge : (1 : ℝ) ≤ Real.log (n + 1 : ℝ) := by
    have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hn4 : (4 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (h1.le.trans hn4))
  let k : ℕ := Nat.ceil (Real.log (n + 1 : ℝ)) + 3
  let r : ℕ := 3 * k
  have hk_ge : Real.log (n + 1 : ℝ) + 3 ≤ (k : ℝ) := by
    have := Nat.le_ceil (Real.log (n + 1 : ℝ)); push_cast [k]; linarith
  have hk_lt : (k : ℝ) < Real.log (n + 1 : ℝ) + 4 := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (n + 1 : ℝ)); push_cast [k]; linarith
  have hbound : Real.sqrt ((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ r ≤
      1 / (2 * Real.exp 1) := by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp3_gt : (12 : ℝ) < Real.exp 3 := by
      have hgt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith
    have hcube : (2 / 3 : ℝ) ^ 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 1)]; linarith
    have hpow23 : (2 / 3 : ℝ) ^ (r + 1) ≤ Real.exp (-(k : ℝ)) := by
      calc (2 / 3 : ℝ) ^ (r + 1)
          ≤ (2 / 3 : ℝ) ^ (3 * k) := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ = ((2 / 3 : ℝ) ^ 3) ^ k := by rw [pow_mul]
        _ ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by positivity) hcube k
        _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hterm1 : Real.sqrt ((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 1) ≤
        1 / (4 * Real.exp 1) := by
      have hexp_le : Real.exp (-(k : ℝ)) ≤ (n + 1 : ℝ)⁻¹ * Real.exp (-3) := by
        have h1 : -(k : ℝ) ≤ -Real.log (n + 1 : ℝ) - 3 := by linarith
        refine (Real.exp_le_exp.mpr h1).trans_eq ?_
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
      have hsqrt_le : Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ)⁻¹ ≤ 1 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n + 1 : ℝ) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n + 1))
        have h2 : Real.sqrt (n + 1 : ℝ) ≤ n + 1 := by
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)]
        calc Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ)⁻¹
            ≤ (n + 1 : ℝ) * (n + 1 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have hexp3_le : Real.exp (-3) ≤ 1 / (4 * Real.exp 1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (by linarith)
      push_cast
      calc Real.sqrt (n + 1 : ℝ) * (2 / 3 : ℝ) ^ (r + 1)
          ≤ Real.sqrt (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹ * Real.exp (-3)) :=
            mul_le_mul_of_nonneg_left (hpow23.trans hexp_le) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ)⁻¹) * Real.exp (-3) := by ring
        _ ≤ 1 * (1 / (4 * Real.exp 1)) :=
            mul_le_mul hsqrt_le hexp3_le (Real.exp_pos _).le (by norm_num)
        _ = 1 / (4 * Real.exp 1) := one_mul _
    have hterm2 : (1 / 2 : ℝ) ^ r ≤ 1 / (4 * Real.exp 1) := by
      have hk3 : 3 ≤ k := by omega
      have h1 : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 9 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 9 ≤ r)
      have h2 : (1 / 2 : ℝ) ^ 9 ≤ 1 / (4 * Real.exp 1) := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * Real.exp 1)]
        norm_num at *; linarith
      exact h1.trans h2
    linarith [show 1 / (4 * Real.exp 1) + 1 / (4 * Real.exp 1) = 1 / (2 * Real.exp 1) by ring]
  have hmix := abelianWalkStdMixTime_le_of_spectralRadiusZMod_le
    (isProbDist_cayleyWalkDist (polySharpnessSet_nonempty α hα0 hα1 n))
    (spectralRadiusZMod_polySharpnessSet_lt hα0 hα1 hn_th).le r hbound
  have h4r : 4 * (r : ℝ) ≤ 60 * Real.log (n + 1 : ℝ) := by
    have hr' : (r : ℝ) = 3 * (k : ℝ) := by push_cast [r]; rfl
    have h3 : 3 * (k : ℝ) ≤ 15 * Real.log (n + 1 : ℝ) := by linarith
    linarith
  exact hmix.trans h4r

private lemma exists_small_u_for_poly_lb {α : ℝ} (hα1 : α < 1 / 2) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 20 ∧
      2 * u * (1 + Real.log (1 + 20 / u)) ≤ (1 - α) / 2 := by
  have h0 : Tendsto (fun s : ℝ ↦ Real.log s / s) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.congr fun s ↦ by simp
  have hbound : Tendsto (fun s : ℝ ↦ 2 * (1 + Real.log 21 + Real.log s) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ 2 * (1 + Real.log 21) / s + 2 * (Real.log s / s)) atTop
        (𝓝 (0 + 2 * 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds.mul h0)
    rw [mul_zero, add_zero] at h1
    exact h1.congr fun s ↦ by ring
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (20 : ℝ)).and
      (hbound.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < (1 - α) / 2))))
  let s := max S 20
  have hs20 : 20 ≤ s := (hS s (le_max_left S 20)).1
  have hs_lt : 2 * (1 + Real.log 21 + Real.log s) / s < (1 - α) / 2 := (hS s (le_max_left S 20)).2
  refine ⟨s⁻¹, inv_pos.mpr (by linarith), ?_, ?_⟩
  · rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs20
  · have hlog_le : Real.log (1 + 20 / s⁻¹) ≤ Real.log 21 + Real.log s := by
      rw [div_inv_eq_mul, ← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    calc 2 * s⁻¹ * (1 + Real.log (1 + 20 / s⁻¹))
        ≤ 2 * s⁻¹ * (1 + Real.log 21 + Real.log s) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (1 + Real.log 21 + Real.log s) / s := by rw [div_eq_mul_inv]; ring
      _ ≤ (1 - α) / 2 := hs_lt.le

private lemma poisson_markov_lower {s : ℝ} (hs : 0 ≤ s) (r : ℕ) :
    1 - s / ((r + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range (r + 1), Real.exp (-s) * (s ^ k / (k.factorial : ℝ)) := by
  have hexp : HasSum (fun k : ℕ ↦ Real.exp (-s) * (s ^ k / (k.factorial : ℝ))) 1 := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) s).mul_left (Real.exp (-s))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    exact h1.congr_fun fun k ↦ by rw [smul_eq_mul, div_eq_mul_inv]; ring
  have htail : HasSum (fun k : ℕ ↦ Real.exp (-s) * (s ^ (k + (r + 1)) /
      ((k + (r + 1)).factorial : ℝ)))
      (1 - ∑ k ∈ Finset.range (r + 1), Real.exp (-s) * (s ^ k / (k.factorial : ℝ))) :=
    (hasSum_nat_add_iff' (r + 1)).mpr hexp
  have hdom : ∀ k : ℕ, Real.exp (-s) * (s ^ (k + (r + 1)) / ((k + (r + 1)).factorial : ℝ)) ≤
      (s / ((r + 1 : ℕ) : ℝ)) *
        (Real.exp (-s) * (s ^ (k + r) / ((k + r).factorial : ℝ))) := fun k ↦ by
    have hfac : ((k + (r + 1)).factorial : ℝ) =
        ((k + (r + 1) : ℕ) : ℝ) * ((k + r).factorial : ℝ) := by
      rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
    have hk_le : ((r + 1 : ℕ) : ℝ) ≤ ((k + r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r + 1 ≤ k + r + 1)
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    rw [show Real.exp (-s) *
          (s ^ (k + r) * s / (((k + r + 1 : ℕ) : ℝ) * ((k + r).factorial : ℝ))) =
        (s / ((k + r + 1 : ℕ) : ℝ)) *
          (Real.exp (-s) * (s ^ (k + r) / ((k + r).factorial : ℝ))) by ring]
    gcongr
  have htail2 : HasSum (fun k : ℕ ↦ (s / ((r + 1 : ℕ) : ℝ)) *
      (Real.exp (-s) * (s ^ (k + r) / ((k + r).factorial : ℝ))))
      ((s / ((r + 1 : ℕ) : ℝ)) *
        (1 - ∑ k ∈ Finset.range r, Real.exp (-s) * (s ^ k / (k.factorial : ℝ)))) :=
    ((hasSum_nat_add_iff' r).mpr hexp).mul_left _
  have hle := hasSum_le hdom htail htail2
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range r, Real.exp (-s) * (s ^ k / (k.factorial : ℝ)) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hmul_le : (s / ((r + 1 : ℕ) : ℝ)) *
      (1 - ∑ k ∈ Finset.range r, Real.exp (-s) * (s ^ k / (k.factorial : ℝ))) ≤
      s / ((r + 1 : ℕ) : ℝ) :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  linarith

private lemma symmIntervalDist_convPow_support {N m k : ℕ} [NeZero N] :
    ∀ x : ZMod N, abelianConvPow (symmIntervalDist N m) k x ≠ 0 →
      ∃ z : ℤ, -((k * m : ℕ) : ℤ) ≤ z ∧ z ≤ (k * m : ℕ) ∧ (z : ZMod N) = x := by
  induction k with
  | zero =>
    intro x hx
    rw [abelianConvPow_zero] at hx
    have hx0 : x = 0 := by by_contra hne; exact hx (Pi.single_eq_of_ne hne 1)
    exact ⟨0, by simp, by simp, by simp [hx0]⟩
  | succ k ih =>
    intro x hx
    rw [abelianConvPow_succ, abelianConv_apply] at hx
    have hex : ∃ y : ZMod N, symmIntervalDist N m y *
        abelianConvPow (symmIntervalDist N m) k (x - y) ≠ 0 := by
      by_contra hno; push Not at hno
      exact hx (Finset.sum_eq_zero fun y _ ↦ hno y)
    obtain ⟨y, hy⟩ := hex
    have hy1 : symmIntervalDist N m y ≠ 0 := left_ne_zero_of_mul hy
    have hxy : abelianConvPow (symmIntervalDist N m) k (x - y) ≠ 0 := right_ne_zero_of_mul hy
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 * m + 1), (((j : ℕ) : ℤ) - m : ZMod N) = y := by
      by_contra hno
      rw [symmIntervalDist_apply] at hy1
      simp only [ne_eq, ite_eq_right_iff, inv_eq_zero, Classical.not_imp] at hy1
      exact hno hy1.1
    obtain ⟨z, hz1, hz2, hzx⟩ := ih (x - y) hxy
    refine ⟨(((j : ℕ) : ℤ) - m) + z, ?_, ?_, ?_⟩
    · have hjk : -(m : ℤ) ≤ ((j : ℕ) : ℤ) - m := by omega
      have hkm : -(((k + 1) * m : ℕ) : ℤ) = -(m : ℤ) + -((k * m : ℕ) : ℤ) := by
        push_cast; ring
      linarith
    · have hj_lt : ((j : ℕ) : ℤ) ≤ 2 * m := by have := j.isLt; omega
      have hkm : (((k + 1) * m : ℕ) : ℤ) = (m : ℤ) + ((k * m : ℕ) : ℤ) := by
        push_cast; ring
      linarith
    · have hj' : (((((j : ℕ) : ℤ) - m : ℤ) : ZMod N)) = y := by
        push_cast; push_cast at hj; exact hj
      rw [Int.cast_add, hj', hzx, add_sub_cancel]

theorem polySharpness_stdMixTime_lower (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      c * Real.log (n + 1 : ℝ) ≤
        abelianWalkStdMixTime (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) := by
  obtain ⟨u, hu0, hu20, hu_h⟩ := exists_small_u_for_poly_lb hα1
  have hlog := tendsto_log_nat_add_one_atTop
  have hrpow_lim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(1 - α) / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - α) / 2)).comp
      tendsto_natCast_add_one_atTop |>.congr fun n ↦ by dsimp; rw [neg_div]
  have hfloor_lim := tendsto_natFloor_div_atTop
    (Tendsto.const_mul_atTop (by linarith : 0 < 2 * u) hlog)
  have hev : ∀ᶠ n : ℕ in atTop,
      polySharpnessThreshold α hα0 hα1 ≤ n ∧
      (3 / 2 : ℝ) * u * Real.log (n + 1 : ℝ) ≤ (Nat.floor (2 * u * Real.log (n + 1 : ℝ)) : ℝ) ∧
      1 ≤ Nat.floor (2 * u * Real.log (n + 1 : ℝ)) ∧
      (4 * u / 40 + 1) * (n + 1 : ℝ) ^ (-(1 - α) / 2) < 1 / 100 := by
    filter_upwards [Filter.eventually_ge_atTop (polySharpnessThreshold α hα0 hα1),
      hlog.eventually_gt_atTop 1,
      hfloor_lim.eventually (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      (Tendsto.const_mul_atTop (by linarith : 0 < 2 * u) hlog).eventually_ge_atTop 1,
      hrpow_lim.eventually (Iio_mem_nhds
        (by positivity : (0 : ℝ) < 1 / (100 * (4 * u / 40 + 1))))] with
      n hn _hlog1 hfl hge1 hrp
    have hfl_ge : (3 / 2 : ℝ) * u * Real.log (n + 1 : ℝ) ≤
        (Nat.floor (2 * u * Real.log (n + 1 : ℝ)) : ℝ) := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * u * Real.log (n + 1 : ℝ))).mp hfl
      change _ ≤ (Nat.floor (2 * u * Real.log (n + 1 : ℝ)) : ℝ) at h
      linarith
    have hm1 : 1 ≤ Nat.floor (2 * u * Real.log (n + 1 : ℝ)) := Nat.floor_pos.mpr hge1
    have hlt : (4 * u / 40 + 1) * (n + 1 : ℝ) ^ (-(1 - α) / 2) < 1 / 100 := by
      have hpos : 0 < 4 * u / 40 + 1 := by positivity
      calc (4 * u / 40 + 1) * (n + 1 : ℝ) ^ (-(1 - α) / 2)
          < (4 * u / 40 + 1) * (1 / (100 * (4 * u / 40 + 1))) :=
            mul_lt_mul_of_pos_left hrp hpos
        _ = 1 / 100 := by field_simp [hpos.ne']
    exact ⟨hn, hfl_ge, hm1, hlt⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨u, hu0, N₁, fun n hn ↦ ?_⟩
  obtain ⟨hn_th, hr_ge, hr_pos, hrem_lt⟩ := hN₁ n hn
  have hg := polyGoodAt_of_ge_threshold hα0 hα1 hn_th
  have hsp := polySharpnessWitness_spec hα0 hα1 hn_th
  let m := polySharpnessM α n
  let d := polySharpnessD n
  let ω := polySharpnessWitness α hα0 hα1 n hn_th
  let μ := randomSymmMeasure fun i ↦ ω (Fin.castAdd m i)
  let σ := randomSymmMeasure fun j ↦ ω (Fin.natAdd d j)
  let ξ := symmIntervalDist (n + 1) m
  let ν := cayleyWalkDist (polySharpnessSet α hα0 hα1 n)
  let θ : ℝ := (2 * m : ℝ) / (2 * (m + d * (2 * m + 1)) : ℝ)
  let t : ℝ := u * Real.log (n + 1 : ℝ)
  let r : ℕ := Nat.floor (2 * u * Real.log (n + 1 : ℝ))
  have hν_prob : IsProbDist ν := isProbDist_cayleyWalkDist (polySharpnessSet_nonempty α hα0 hα1 n)
  have hμ_prob : IsProbDist μ := isProbDist_randomSymmMeasure hg.2.1 _
  have hσ_prob : IsProbDist σ := isProbDist_randomSymmMeasure hg.2.2.1 _
  have hξ_prob : IsProbDist ξ := isProbDist_symmIntervalDist m hg.2.2.2.1
  have hξμ_prob : IsProbDist (abelianConv ξ μ) := isProbDist_abelianConv hξ_prob hμ_prob
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by have := hg.2.1; nlinarith) (by positivity)
  have ht0 : 0 ≤ t := by
    have : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
    positivity
  have hlaw_eq : abelianWalkLaw ν t = abelianConv
      (abelianWalkLaw (abelianConv ξ μ) ((1 - θ) * t)) (abelianWalkLaw σ (θ * t)) := by
    have hν_eq : ν = fun x ↦ (1 - θ) * abelianConv ξ μ x + θ * σ x := by
      ext x; simp only [ν, polySharpnessSet, hn_th, ↓reduceDIte]
      exact cayleyWalkDist_signedElem_eq hg.2.1 hsp.1 x
    rw [hν_eq]
    exact abelianWalkLaw_convex_comb (abelianConv ξ μ) σ θ t
  let S_μ : Finset (ZMod (n + 1)) :=
    insert 0 (Finset.univ.image (fun i ↦ ω (Fin.castAdd m i)) ∪
      Finset.univ.image (fun i ↦ -ω (Fin.castAdd m i)))
  have hSμ_0 : (0 : ZMod (n + 1)) ∈ S_μ := Finset.mem_insert_self _ _
  have hSμ_card : S_μ.card ≤ 2 * d + 1 := by
    have h1 : (Finset.univ.image (fun i : Fin d ↦ ω (Fin.castAdd m i))).card ≤ d :=
      Finset.card_image_le.trans (by simp)
    have h2 : (Finset.univ.image (fun i : Fin d ↦ -ω (Fin.castAdd m i))).card ≤ d :=
      Finset.card_image_le.trans (by simp)
    have hu := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have hu2 : (Finset.univ.image (fun i : Fin d ↦ ω (Fin.castAdd m i)) ∪
        Finset.univ.image (fun i : Fin d ↦ -ω (Fin.castAdd m i))).card ≤ 2 * d := by omega
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hu2 1)
  have hSμ_supp : abelianWalkSupport μ ⊆ S_μ := by
    intro y hy
    dsimp only [μ] at hy
    rw [mem_abelianWalkSupport_iff, randomSymmMeasure_apply] at hy
    by_contra hno
    have hz : ∑ i : Fin d, ((if y = ω (Fin.castAdd m i) then (1 / 2 : ℝ) else 0) +
        (if y = -ω (Fin.castAdd m i) then (1 / 2 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h1 : y ≠ ω (Fin.castAdd m i) := fun h ↦
          hno (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
        have h2 : y ≠ -ω (Fin.castAdd m i) := fun h ↦
          hno (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
        simp [h1, h2]
    rw [hz] at hy
    linarith
  obtain ⟨B_μ, hBμ_choose, hBμ_supp⟩ := abelianConvPow_support_card_le hμ_prob.nonneg S_μ hSμ_0
    hSμ_supp r
  let B_ξ : Finset (ZMod (n + 1)) := (Finset.Icc (-(r * m : ℤ)) (r * m : ℤ)).image Int.cast
  let A : Finset (ZMod (n + 1)) := (B_ξ ×ˢ B_μ).image fun p ↦ p.1 + p.2
  have hBξ_card : (B_ξ.card : ℝ) ≤ 2 * (r : ℝ) * m + 1 := by
    have h1 : B_ξ.card ≤ (Finset.Icc (-(r * m : ℤ)) (r * m : ℤ)).card := Finset.card_image_le
    rw [Int.card_Icc] at h1
    have h2 : (B_ξ.card : ℤ) ≤ 2 * (r : ℤ) * m + 1 := by
      have : (0 : ℤ) ≤ (r : ℤ) * m := by positivity
      have h1z := Int.ofNat_le.mpr h1
      have hsub : ((r : ℤ) * m + 1 - -((r : ℤ) * m)).toNat = 2 * ((r : ℤ) * m) + 1 := by
        rw [Int.toNat_of_nonneg (by omega)]; omega
      linarith [h1z, hsub]
    exact_mod_cast h2
  have hBμ_card : (B_μ.card : ℝ) ≤ (n + 1 : ℝ) ^ ((1 - α) / 2) := by
    have h1 : (B_μ.card : ℝ) ≤ ((r + 2 * d).choose r : ℝ) := by
      have hc : B_μ.card ≤ (r + 2 * d).choose r :=
        hBμ_choose.trans (Nat.choose_le_choose r (by omega))
      exact_mod_cast hc
    have h2 : ((r + 2 * d).choose r : ℝ) ≤ Real.exp (r + r * Real.log (1 + (2 * d : ℝ) / r)) := by
      simpa [Nat.cast_mul] using choose_add_le_exp_bound r (2 * d) hr_pos (by have := hg.2.1; omega)
    have hlog_pos : 0 < Real.log (n + 1 : ℝ) :=
      Real.log_pos (by exact_mod_cast (by have := hg.1; omega : 1 < n + 1))
    have hd_le : (d : ℝ) ≤ 10 * Real.log (n + 1 : ℝ) := Nat.floor_le (by positivity)
    have hr_le : (r : ℝ) ≤ 2 * u * Real.log (n + 1 : ℝ) := Nat.floor_le (by positivity)
    have hr_pos' : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hdr : (2 * d : ℝ) / r ≤ 20 / u := by
      rw [div_le_iff₀ hr_pos']
      calc (2 * d : ℝ) ≤ 20 * Real.log (n + 1 : ℝ) := by linarith
        _ ≤ (20 / u) * ((3 / 2 : ℝ) * u * Real.log (n + 1 : ℝ)) := by
            have : (20 / u) * ((3 / 2 : ℝ) * u * Real.log (n + 1 : ℝ)) =
                30 * Real.log (n + 1 : ℝ) := by field_simp [hu0.ne']; ring
            linarith
        _ ≤ (20 / u) * r := mul_le_mul_of_nonneg_left hr_ge (by positivity)
    have hlog_dr : Real.log (1 + (2 * d : ℝ) / r) ≤ Real.log (1 + 20 / u) :=
      Real.log_le_log
        (add_pos_of_pos_of_nonneg zero_lt_one
          (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_nn) hr_pos'.le))
        (by linarith)
    have hexp_le : (r : ℝ) + r * Real.log (1 + (2 * d : ℝ) / r) ≤
        ((1 - α) / 2) * Real.log (n + 1 : ℝ) := by
      have h1_nn : 0 ≤ 1 + Real.log (1 + (2 * d : ℝ) / r) :=
        add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right
          (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_nn) hr_pos'.le)))
      calc (r : ℝ) + r * Real.log (1 + (2 * d : ℝ) / r)
          = (r : ℝ) * (1 + Real.log (1 + (2 * d : ℝ) / r)) := by ring
        _ ≤ (2 * u * Real.log (n + 1 : ℝ)) * (1 + Real.log (1 + 20 / u)) :=
            mul_le_mul hr_le (add_le_add_right hlog_dr 1) h1_nn (by positivity)
        _ = (2 * u * (1 + Real.log (1 + 20 / u))) * Real.log (n + 1 : ℝ) := by ring
        _ ≤ ((1 - α) / 2) * Real.log (n + 1 : ℝ) := mul_le_mul_of_nonneg_right hu_h hlog_pos.le
    calc (B_μ.card : ℝ)
        ≤ Real.exp (r + r * Real.log (1 + (2 * d : ℝ) / r)) := h1.trans h2
      _ ≤ Real.exp (((1 - α) / 2) * Real.log (n + 1 : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (n + 1 : ℝ) ^ ((1 - α) / 2) := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n + 1), mul_comm]
  have hA_frac : (A.card : ℝ) / (n + 1 : ℝ) < 1 / 100 := by
    have hcard_le : (A.card : ℝ) ≤ (B_ξ.card : ℝ) * (B_μ.card : ℝ) := by
      have h1 : A.card ≤ B_ξ.card * B_μ.card :=
        Finset.card_image_le.trans (Finset.card_product B_ξ B_μ).le
      exact_mod_cast h1
    have hBξ_ub : (B_ξ.card : ℝ) ≤ (4 * u / 40 + 1) * (n + 1 : ℝ) ^ α := by
      have hlog_pos : 0 < Real.log (n + 1 : ℝ) :=
        Real.log_pos (by exact_mod_cast (by have := hg.1; omega : 1 < n + 1))
      have hr_le : (r : ℝ) ≤ 2 * u * Real.log (n + 1 : ℝ) := Nat.floor_le (by positivity)
      have hm_le : (m : ℝ) ≤ (n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ)) :=
        Nat.floor_le (by positivity)
      have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hrm : 2 * (r : ℝ) * m ≤ (4 * u / 40) * (n + 1 : ℝ) ^ α := by
        have h1 : 2 * (r : ℝ) * m ≤ 2 * (2 * u * Real.log (n + 1 : ℝ)) *
            ((n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hm_le
            hm_nn (by positivity)
        refine h1.trans_eq ?_
        field_simp [hlog_pos.ne']
        ring
      have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) ^ α := Real.one_le_rpow (by linarith) hα0.le
      linarith
    have hrpow_mul : (n + 1 : ℝ) ^ α * (n + 1 : ℝ) ^ ((1 - α) / 2) / (n + 1 : ℝ) =
        (n + 1 : ℝ) ^ (-(1 - α) / 2) := by
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; ring
    have hprod : (A.card : ℝ) / (n + 1 : ℝ) ≤
        (4 * u / 40 + 1) * (n + 1 : ℝ) ^ (-(1 - α) / 2) := by
      rw [← hrpow_mul]
      have hn_nn : (0 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.zero_le (n + 1)
      have hα_nn : (0 : ℝ) ≤ (n + 1 : ℝ) ^ α := Real.rpow_nonneg hn_nn _
      have hBμ_nn : (0 : ℝ) ≤ B_μ.card := Nat.cast_nonneg _
      have hcoef_nn : (0 : ℝ) ≤ (4 * u / 40 + 1) * (n + 1 : ℝ) ^ α :=
        mul_nonneg (by linarith) hα_nn
      have h1 := mul_le_mul hBξ_ub hBμ_card hBμ_nn hcoef_nn
      calc (A.card : ℝ) / (n + 1 : ℝ)
          ≤ ((B_ξ.card : ℝ) * (B_μ.card : ℝ)) / (n + 1 : ℝ) :=
            div_le_div_of_nonneg_right hcard_le hn_nn
        _ ≤ ((4 * u / 40 + 1) * (n + 1 : ℝ) ^ α * (n + 1 : ℝ) ^ ((1 - α) / 2)) /
              (n + 1 : ℝ) := div_le_div_of_nonneg_right h1 hn_nn
        _ = _ := by ring
    exact hprod.trans_lt hrem_lt
  have hsupp_A : ∀ k ≤ r, ∀ x : ZMod (n + 1),
      abelianConvPow (abelianConv ξ μ) k x ≠ 0 → x ∈ A := by
    intro k hk x hx
    rw [abelianConvPow_abelianConv, abelianConv_apply] at hx
    have hex : ∃ y : ZMod (n + 1),
        abelianConvPow ξ k y * abelianConvPow μ k (x - y) ≠ 0 := by
      by_contra hno; push Not at hno; exact hx (Finset.sum_eq_zero fun y _ ↦ hno y)
    obtain ⟨y, hy⟩ := hex
    obtain ⟨z, hz1, hz2, hzy⟩ := symmIntervalDist_convPow_support y (left_ne_zero_of_mul hy)
    have hkm : (k : ℤ) * m ≤ (r : ℤ) * m := by exact_mod_cast Nat.mul_le_mul_right m hk
    have hyB : y ∈ B_ξ := Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr
      ⟨by push_cast at hz1; linarith, by push_cast at hz2; linarith⟩, hzy⟩
    have hxyB : x - y ∈ B_μ := hBμ_supp k hk (x - y) (right_ne_zero_of_mul hy)
    exact Finset.mem_image.mpr ⟨(y, x - y), Finset.mem_product.mpr ⟨hyB, hxyB⟩, add_sub_cancel y x⟩
  have hmass_ξμ : (1 / 2 : ℝ) ≤ ∑ x ∈ A, abelianWalkLaw (abelianConv ξ μ) ((1 - θ) * t) x := by
    let s := (1 - θ) * t
    have hs0 : 0 ≤ s := mul_nonneg (sub_nonneg.mpr hθ1) ht0
    have hsumA : HasSum (fun k : ℕ ↦ ∑ x ∈ A,
        Real.exp (-s) * (s ^ k / (k.factorial : ℝ)) * abelianConvPow (abelianConv ξ μ) k x)
        (∑ x ∈ A, abelianWalkLaw (abelianConv ξ μ) s x) :=
      hasSum_sum fun x _ ↦ hasSum_abelianWalkLaw _ _ x
    have hpartial : ∑ k ∈ Finset.range (r + 1), ∑ x ∈ A,
        Real.exp (-s) * (s ^ k / (k.factorial : ℝ)) * abelianConvPow (abelianConv ξ μ) k x ≤
        ∑ x ∈ A, abelianWalkLaw (abelianConv ξ μ) s x :=
      sum_le_hasSum (Finset.range (r + 1)) (fun k _ ↦ Finset.sum_nonneg fun x _ ↦
        mul_nonneg (by positivity) ((isProbDist_abelianConvPow hξμ_prob k).nonneg x)) hsumA
    have heq_part : ∑ k ∈ Finset.range (r + 1), ∑ x ∈ A,
        Real.exp (-s) * (s ^ k / (k.factorial : ℝ)) * abelianConvPow (abelianConv ξ μ) k x =
        ∑ k ∈ Finset.range (r + 1), Real.exp (-s) * (s ^ k / (k.factorial : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.mul_sum]
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfull : ∑ x ∈ A, abelianConvPow (abelianConv ξ μ) k x = 1 := by
        rw [← (isProbDist_abelianConvPow hξμ_prob k).sum_eq_one]
        refine Finset.sum_subset (Finset.subset_univ A) fun x _ hxA ↦ ?_
        by_contra hne
        exact hxA (hsupp_A k hk_le x hne)
      rw [hfull, mul_one]
    have hmarkov := poisson_markov_lower hs0 r
    have hs_le : s ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
      have hr1 : (2 * u * Real.log (n + 1 : ℝ)) < ((r + 1 : ℕ) : ℝ) := by
        push_cast [r]; exact Nat.lt_floor_add_one _
      have h1θ : 1 - θ ≤ 1 := by linarith
      calc s = (1 - θ) * (u * Real.log (n + 1 : ℝ)) := rfl
        _ ≤ 1 * (u * Real.log (n + 1 : ℝ)) := mul_le_mul_of_nonneg_right h1θ ht0
        _ ≤ ((r + 1 : ℕ) : ℝ) / 2 := by linarith
    have hdiv_le : s / ((r + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))]
      linarith
    linarith
  have hσ_0 : Real.exp (-(θ * t)) ≤ abelianWalkLaw σ (θ * t) 0 := by
    have hs := hasSum_abelianWalkLaw σ (θ * t) 0
    have hle := sum_le_hasSum {0} (fun k _ ↦
      mul_nonneg (by positivity) ((isProbDist_abelianConvPow hσ_prob k).nonneg 0)) hs
    simpa [abelianConvPow_zero] using hle
  have hθt_le : θ * t ≤ 1 / 360 := by
    have hlog_pos : 0 < Real.log (n + 1 : ℝ) := by
      have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hn4 : (4 : ℝ) ≤ n + 1 := by exact_mod_cast (by have := hg.1; omega : 4 ≤ n + 1)
      have h1lt : 1 < Real.log (n + 1 : ℝ) :=
        (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hn4))
      linarith
    have hd_ge : 9 * Real.log (n + 1 : ℝ) ≤ (d : ℝ) := by
      have hsq : Real.sqrt (Real.log (n + 1 : ℝ) / d) ≤ 1 / 3 := by linarith [hg.2.2.2.2.2.1]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hg.2.1
      have hle : Real.log (n + 1 : ℝ) / d ≤ (1 / 3) ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ Real.log (n + 1 : ℝ) / d)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rw [div_le_iff₀ hd_pos] at hle
      linarith
    have hθ_ub : θ ≤ 1 / (18 * Real.log (n + 1 : ℝ)) := by
      dsimp only [θ]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hden_pos : 0 < 2 * (m + d * (2 * m + 1) : ℝ) := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hg.2.2.1
        positivity
      rw [div_le_iff₀ hden_pos, one_div, inv_mul_eq_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < 18 * Real.log (n + 1 : ℝ))]
      calc 2 * (m : ℝ) * (18 * Real.log (n + 1 : ℝ))
          = 4 * (m : ℝ) * (9 * Real.log (n + 1 : ℝ)) := by ring
        _ ≤ 4 * (m : ℝ) * d := mul_le_mul_of_nonneg_left hd_ge (by positivity)
        _ ≤ 2 * (m + d * (2 * m + 1) : ℝ) := by nlinarith
    calc θ * t
        ≤ (1 / (18 * Real.log (n + 1 : ℝ))) * (u * Real.log (n + 1 : ℝ)) :=
          mul_le_mul hθ_ub le_rfl ht0 (by positivity)
      _ = u / 18 := by field_simp [hlog_pos.ne']
      _ ≤ (1 / 20) / 18 := by linarith
      _ = 1 / 360 := by norm_num
  have hmass_ν : (1 / 2 : ℝ) * Real.exp (-(1 / 360 : ℝ)) ≤ ∑ x ∈ A, abelianWalkLaw ν t x := by
    have hpt : ∀ x ∈ A, abelianWalkLaw σ (θ * t) 0 *
        abelianWalkLaw (abelianConv ξ μ) ((1 - θ) * t) x ≤ abelianWalkLaw ν t x := by
      intro x _
      rw [hlaw_eq, abelianConv_comm (abelianWalkLaw (abelianConv ξ μ) ((1 - θ) * t)),
        abelianConv_apply]
      have h0 := Finset.single_le_sum (f := fun y : ZMod (n + 1) ↦
          abelianWalkLaw σ (θ * t) y * abelianWalkLaw (abelianConv ξ μ) ((1 - θ) * t) (x - y))
        (fun y _ ↦ mul_nonneg ((isProbDist_abelianWalkLaw hσ_prob (mul_nonneg hθ0 ht0)).nonneg y)
          ((isProbDist_abelianWalkLaw hξμ_prob (mul_nonneg (sub_nonneg.mpr hθ1) ht0)).nonneg _))
        (Finset.mem_univ (0 : ZMod (n + 1)))
      simpa using h0
    have hsum_ge : abelianWalkLaw σ (θ * t) 0 *
        ∑ x ∈ A, abelianWalkLaw (abelianConv ξ μ) ((1 - θ) * t) x ≤
        ∑ x ∈ A, abelianWalkLaw ν t x := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    have hexp_le : Real.exp (-(1 / 360 : ℝ)) ≤ abelianWalkLaw σ (θ * t) 0 :=
      (Real.exp_le_exp.mpr (neg_le_neg hθt_le)).trans hσ_0
    calc (1 / 2 : ℝ) * Real.exp (-(1 / 360 : ℝ))
        ≤ abelianWalkLaw σ (θ * t) 0 * (1 / 2 : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (by norm_num)
      _ ≤ abelianWalkLaw σ (θ * t) 0 *
            ∑ x ∈ A, abelianWalkLaw (abelianConv ξ μ) ((1 - θ) * t) x :=
          mul_le_mul_of_nonneg_left hmass_ξμ
            ((isProbDist_abelianWalkLaw hσ_prob (mul_nonneg hθ0 ht0)).nonneg 0)
      _ ≤ ∑ x ∈ A, abelianWalkLaw ν t x := hsum_ge
  have hdist_gt : 1 / (2 * Real.exp 1) < abelianWalkDist ν t := by
    have hmax := abelianWalkDist_eq_max_finset hν_prob t
    have hle := Finset.le_sup' (fun B : Finset (ZMod (n + 1)) ↦
      |∑ x ∈ B, abelianWalkLaw ν t x - (B.card : ℝ) / (Fintype.card (ZMod (n + 1)) : ℝ)|)
      (Finset.mem_univ A)
    rw [← hmax, ZMod.card] at hle
    push_cast at hle
    have h1 : ∑ x ∈ A, abelianWalkLaw ν t x - (A.card : ℝ) / (n + 1 : ℝ) ≤
        abelianWalkDist ν t := (le_abs_self _).trans hle
    have hexp_1360 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 360 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 360 : ℝ)); linarith
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hbot : (1 : ℝ) / (2 * Real.exp 1) < 1 / 5 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
    linarith
  by_contra hlt
  have hle : abelianWalkStdMixTime ν ≤ t := (not_le.mp hlt).le
  have hanti := abelianWalkDist_antitone hν_prob hle
  have hmix_le : abelianWalkDist ν (abelianWalkStdMixTime ν) ≤ 1 / (2 * Real.exp 1) := by
    rw [abelianWalkStdMixTime_def]
    exact abelianWalkDist_abelianWalkMixTime_le hν_prob
      (isIrreducibleAbelianWalk_polySharpnessSet α hα0 hα1 n) (by positivity)
  linarith

theorem polySharpness_dist_limsup_lt_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {u : ℝ} (hu : 0 < u) :
    ∃ c : ℝ, c < 1 ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      abelianWalkDist (cayleyWalkDist (polySharpnessSet α hα0 hα1 n))
        (u * Real.log (n + 1 : ℝ)) ≤ c := by
  let r : ℕ := Nat.floor (1 / α)
  have hr_gt : 1 < α * ((r + 1 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / α)
    have : 1 / α < ((r + 1 : ℕ) : ℝ) := by push_cast [r]; linarith
    exact (div_lt_iff₀' hα0).mp this
  have hlog := tendsto_log_nat_add_one_atTop
  have hd_ratio := tendsto_natFloor_div_atTop
    (Tendsto.const_mul_atTop (r := (10 : ℝ)) (by norm_num) hlog)
  have h40 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ))) atTop atTop :=
    ((tendsto_rpow_div_log_atTop hα0).const_mul_atTop
      (by norm_num : (0 : ℝ) < (40 : ℝ)⁻¹)).congr fun n ↦ by ring
  have hm_ratio := tendsto_natFloor_div_atTop h40
  have hm_tend : Tendsto (fun n : ℕ ↦ (polySharpnessM α n : ℝ)) atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((n + 1 : ℝ) ^ α / (40 * Real.log (n + 1 : ℝ))) / 2 ≤ (polySharpnessM α n : ℝ) := by
      filter_upwards [hm_ratio.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        h40.eventually_gt_atTop 0] with n hn hpos
      have := (le_div_iff₀ hpos).mp hn
      change _ ≤ (polySharpnessM α n : ℝ) at this
      linarith
    exact tendsto_atTop_mono' atTop hev (h40.atTop_div_const (by norm_num))
  have hθlog_lim : Tendsto (fun n : ℕ ↦
      (2 * (polySharpnessM α n : ℝ)) /
        (2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1) : ℝ)) *
          (u * Real.log (n + 1 : ℝ)))
      atTop (𝓝 (u / 20)) := by
    have hden : Tendsto (fun n : ℕ ↦
        (Real.log (n + 1 : ℝ))⁻¹ +
          ((polySharpnessD n : ℝ) / Real.log (n + 1 : ℝ)) * (2 + (polySharpnessM α n : ℝ)⁻¹))
        atTop (𝓝 (0 + 10 * (2 + 0))) := by
      have h1 : Tendsto (fun n : ℕ ↦ (Real.log (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog).congr
          fun n ↦ one_div (Real.log (n + 1 : ℝ))
      have h2 : Tendsto (fun n : ℕ ↦ (polySharpnessD n : ℝ) / Real.log (n + 1 : ℝ))
          atTop (𝓝 10) := by
        simpa using (hd_ratio.const_mul (10 : ℝ)).congr fun n ↦ by
          dsimp only [polySharpnessD]; ring
      have h3 : Tendsto (fun n : ℕ ↦ 2 + (polySharpnessM α n : ℝ)⁻¹) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hm_tend |>.congr
          fun n ↦ one_div _)
      exact h1.add (h2.mul h3)
    rw [zero_add, add_zero, mul_two] at hden
    have hinv : Tendsto (fun n : ℕ ↦
        u * ((Real.log (n + 1 : ℝ))⁻¹ +
          ((polySharpnessD n : ℝ) / Real.log (n + 1 : ℝ)) *
            (2 + (polySharpnessM α n : ℝ)⁻¹))⁻¹)
        atTop (𝓝 (u * (10 + 10)⁻¹)) :=
      tendsto_const_nhds.mul (hden.inv₀ (by norm_num))
    rw [show u * (10 + 10 : ℝ)⁻¹ = u / 20 by ring] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (polySharpnessThreshold α hα0 hα1),
      hlog.eventually_gt_atTop 0] with n hn hln
    have hg := polyGoodAt_of_ge_threshold hα0 hα1 hn
    have hm_pos : (0 : ℝ) < polySharpnessM α n := Nat.cast_pos.mpr hg.2.2.1
    field_simp [hln.ne', hm_pos.ne']
  let P : ℝ → ℝ := fun x ↦
    ∑ k ∈ Finset.range (r + 1), Real.exp (-x) * x ^ k / (k.factorial : ℝ)
  have hP_cont : Continuous P := by
    dsimp [P]
    induction Finset.range (r + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact Continuous.add
        (((Real.continuous_exp.comp continuous_neg).mul (continuous_pow a)).div_const _) ih
  have hP_lt : P (u / 20) < 1 := by
    let s : ℝ := u / 20
    have hs : 0 < s := by positivity
    have hexp : HasSum (fun k : ℕ ↦ Real.exp (-s) * s ^ k / (k.factorial : ℝ)) 1 := by
      have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) s).mul_left (Real.exp (-s))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      exact h1.congr_fun fun k ↦ by rw [smul_eq_mul, div_eq_mul_inv]; ring
    have hsum_le := sum_le_hasSum (Finset.range (r + 2))
      (fun k _ ↦ by positivity) hexp
    rw [Finset.sum_range_succ] at hsum_le
    have hterm_pos : 0 < Real.exp (-s) * s ^ (r + 1) / ((r + 1).factorial : ℝ) := by positivity
    change P s + _ ≤ 1 at hsum_le
    linarith
  have hP_tend : Tendsto (fun n : ℕ ↦
      P ((2 * (polySharpnessM α n : ℝ)) /
        (2 * (polySharpnessM α n + polySharpnessD n * (2 * polySharpnessM α n + 1) : ℝ)) *
          (u * Real.log (n + 1 : ℝ))))
      atTop (𝓝 (P (u / 20))) := (hP_cont.tendsto _).comp hθlog_lim
  have hrem_tend : Tendsto (fun n : ℕ ↦
      18 ^ (r + 1) * ((Real.log (n + 1 : ℝ)) ^ (r + 1) *
        (n + 1 : ℝ) ^ ((1 - α * ((r + 1 : ℕ) : ℝ)) / 2))) atTop (𝓝 0) := by
    push_cast at hr_gt
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_log_mul_rpow_atTop (r + 1) (by linarith))
  let c : ℝ := (1 + P (u / 20)) / 2
  have hc_lt : c < 1 := by dsimp [c]; linarith
  have hδ : 0 < (1 - P (u / 20)) / 4 := by linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (polySharpnessThreshold α hα0 hα1)).and
      ((hP_tend.eventually (Iio_mem_nhds
        (by linarith : P (u / 20) < P (u / 20) + (1 - P (u / 20)) / 4))).and
        (hrem_tend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < (1 - P (u / 20)) / 4)))))
  refine ⟨c, hc_lt, N₁, fun n hn ↦ ?_⟩
  obtain ⟨hn_th, hPn, hrem_n⟩ := hN₁ n hn
  have hg := polyGoodAt_of_ge_threshold hα0 hα1 hn_th
  have hsp := polySharpnessWitness_spec hα0 hα1 hn_th
  let m := polySharpnessM α n
  let d := polySharpnessD n
  let ω := polySharpnessWitness α hα0 hα1 n hn_th
  let μ := randomSymmMeasure fun i ↦ ω (Fin.castAdd m i)
  let σ := randomSymmMeasure fun j ↦ ω (Fin.natAdd d j)
  let ξ := symmIntervalDist (n + 1) m
  let ν := cayleyWalkDist (polySharpnessSet α hα0 hα1 n)
  let θ : ℝ := (2 * m : ℝ) / (2 * (m + d * (2 * m + 1)) : ℝ)
  let t : ℝ := u * Real.log (n + 1 : ℝ)
  have hμ_prob : IsProbDist μ := isProbDist_randomSymmMeasure hg.2.1 _
  have hσ_prob : IsProbDist σ := isProbDist_randomSymmMeasure hg.2.2.1 _
  have hξ_prob : IsProbDist ξ := isProbDist_symmIntervalDist m hg.2.2.2.1
  have hξμ_prob : IsProbDist (abelianConv ξ μ) := isProbDist_abelianConv hξ_prob hμ_prob
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by have := hg.2.1; nlinarith) (by positivity)
  have hlog_nn : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
  have ht0 : 0 ≤ t := mul_nonneg hu.le hlog_nn
  have hν_eq : ν = fun x ↦ (1 - θ) * abelianConv ξ μ x + θ * σ x := by
    ext x; simp only [ν, polySharpnessSet, hn_th, ↓reduceDIte]
    exact cayleyWalkDist_signedElem_eq hg.2.1 hsp.1 x
  have hdist_le : abelianWalkDist ν t ≤ abelianWalkDist σ (θ * t) := by
    rw [abelianWalkDist_def, abelianWalkDist_def, hν_eq, abelianWalkLaw_convex_comb]
    exact tvDistVec_abelianConv_le_right
      (isProbDist_abelianWalkLaw hξμ_prob (mul_nonneg (sub_nonneg.mpr hθ1) ht0))
  have hσ_tail := zmod_tvDist_le_poisson_tail hσ_prob (mul_nonneg hθ0 ht0) r
  rw [← abelianWalkDist_eq_zmod_ctmcMaxTvDist] at hσ_tail
  have hρ_ub : spectralRadiusZMod σ ≤ 18 * Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-α / 2) := by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have h1 : Real.log (n + 1 : ℝ) / m ≤ 80 * (Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (-α) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hg.2.2.1
      have hge := hg.2.2.2.2.1
      rw [div_le_iff₀ hm_pos]
      have hmul : (Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (-α) * (n + 1 : ℝ) ^ α =
          (Real.log (n + 1 : ℝ)) ^ 2 := by
        rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hdiv : Real.log (n + 1 : ℝ) =
          (80 * (Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (-α)) *
            ((n + 1 : ℝ) ^ α / (80 * Real.log (n + 1 : ℝ))) := by
        have hln_pos : 0 < Real.log (n + 1 : ℝ) := by
          have : 3 ≤ n := hg.1
          have h1e : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          have hn4 : (4 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
          have h1lt : 1 < Real.log (n + 1 : ℝ) :=
            (Real.log_exp 1).symm.trans_lt
              (Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1e hn4))
          linarith
        calc Real.log (n + 1 : ℝ)
            = (Real.log (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ (-α) * (n + 1 : ℝ) ^ α) /
                Real.log (n + 1 : ℝ) := by rw [hmul, sq, mul_div_cancel_right₀ _ hln_pos.ne']
          _ = (80 * (Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (-α)) *
                ((n + 1 : ℝ) ^ α / (80 * Real.log (n + 1 : ℝ))) := by
              field_simp [hln_pos.ne']
      exact hdiv.le.trans (mul_le_mul_of_nonneg_left hge (by positivity))
    have hsqrt : Real.sqrt (Real.log (n + 1 : ℝ) / m) ≤
        9 * Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-α / 2) := by
      have h81 : 80 * (Real.log (n + 1 : ℝ)) ^ 2 * (n + 1 : ℝ) ^ (-α) ≤
          (9 * Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-α / 2)) ^ 2 := by
        have hsq : ((n + 1 : ℝ) ^ (-α / 2)) ^ 2 = (n + 1 : ℝ) ^ (-α) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        nlinarith [hsq, sq_nonneg (Real.log (n + 1 : ℝ)), Real.rpow_pos_of_pos hn_pos (-α)]
      have hsq := Real.sqrt_le_sqrt (h1.trans h81)
      rwa [Real.sqrt_sq (by positivity)] at hsq
    linarith [hsp.2.2]
  have hfirst_le : Real.sqrt (n + 1 : ℝ) * spectralRadiusZMod σ ^ (r + 1) ≤
      18 ^ (r + 1) * ((Real.log (n + 1 : ℝ)) ^ (r + 1) *
        (n + 1 : ℝ) ^ ((1 - α * ((r + 1 : ℕ) : ℝ)) / 2)) := by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hpow := pow_le_pow_left₀ (spectralRadiusZMod_nonneg σ) hρ_ub (r + 1)
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg (n + 1 : ℝ))
    have hrew : Real.sqrt (n + 1 : ℝ) *
        (18 * Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-α / 2)) ^ (r + 1) =
        18 ^ (r + 1) * ((Real.log (n + 1 : ℝ)) ^ (r + 1) *
          (n + 1 : ℝ) ^ ((1 - α * ((r + 1 : ℕ) : ℝ)) / 2)) := by
      rw [mul_pow, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n + 1 : ℝ) ^ (-α / 2)),
        ← Real.rpow_mul hn_pos.le]
      have hrp_eq : (n + 1 : ℝ) ^ (1 / 2 : ℝ) * (n + 1 : ℝ) ^ (-α / 2 * ((r + 1 : ℕ) : ℝ)) =
          (n + 1 : ℝ) ^ ((1 - α * ((r + 1 : ℕ) : ℝ)) / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc (n + 1 : ℝ) ^ (1 / 2 : ℝ) *
            (18 ^ (r + 1) * Real.log (n + 1 : ℝ) ^ (r + 1) *
              (n + 1 : ℝ) ^ (-α / 2 * ((r + 1 : ℕ) : ℝ)))
          = 18 ^ (r + 1) * (Real.log (n + 1 : ℝ) ^ (r + 1) *
              ((n + 1 : ℝ) ^ (1 / 2 : ℝ) *
                (n + 1 : ℝ) ^ (-α / 2 * ((r + 1 : ℕ) : ℝ)))) := by ring
        _ = _ := by rw [hrp_eq]
    exact hmul.trans_eq hrew
  have hPn' : P (θ * t) < P (u / 20) + (1 - P (u / 20)) / 4 := hPn
  have hσ_le : abelianWalkDist σ (θ * t) ≤
      Real.sqrt (n + 1 : ℝ) * spectralRadiusZMod σ ^ (r + 1) + P (θ * t) := by
    refine hσ_tail.trans_eq ?_
    push_cast
    rfl
  have hc_eq : P (u / 20) + (1 - P (u / 20)) / 4 + (1 - P (u / 20)) / 4 = c := by dsimp [c]; ring
  linarith [hdist_le, hσ_le, hfirst_le, hrem_n, hPn', hc_eq]

theorem not_abelianWalkHasCutoff_polySharpnessSet (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ¬ AbelianWalkHasCutoff (fun n ↦ ZMod (n + 1))
      (fun n ↦ cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) := by
  intro hcut
  obtain ⟨c_mix, hc_mix, N₁, hN₁⟩ := polySharpness_stdMixTime_lower α hα0 hα1
  obtain ⟨c_u, hc_u, N₂, hN₂⟩ := polySharpness_dist_limsup_lt_one α hα0 hα1 (half_pos hc_mix)
  have htmix : Tendsto (fun n ↦
      abelianWalkStdMixTime (cayleyWalkDist (polySharpnessSet α hα0 hα1 n))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop hc_mix tendsto_log_nat_add_one_atTop)
    filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
    exact hN₁ n hn
  have hcont := hasContCutoff_of_abelianWalkHasCutoff (fun n ↦ ZMod (n + 1))
    (fun n ↦ cayleyWalkDist (polySharpnessSet α hα0 hα1 n))
    (fun n ↦ isProbDist_cayleyWalkDist (polySharpnessSet_nonempty α hα0 hα1 n))
    (isIrreducibleAbelianWalk_polySharpnessSet α hα0 hα1) hcut htmix
  have hlim := hcont.2.2 (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hδ : 0 < (1 - c_u) / 2 := by linarith
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hlim ((1 - c_u) / 2) hδ
  let n := max N₁ (max N₂ N₃)
  have hn1 : N₁ ≤ n := le_max_left _ _
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hdist_lt : 1 - (1 - c_u) / 2 <
      abelianWalkDist (cayleyWalkDist (polySharpnessSet α hα0 hα1 n))
        ((1 - 1 / 2 : ℝ) *
          abelianWalkStdMixTime (cayleyWalkDist (polySharpnessSet α hα0 hα1 n))) := by
    have hd := (abs_lt.mp (Real.dist_eq _ _ ▸ hN₃ n hn3)).1
    linarith
  have hanti : abelianWalkDist (cayleyWalkDist (polySharpnessSet α hα0 hα1 n))
        ((1 - 1 / 2 : ℝ) *
          abelianWalkStdMixTime (cayleyWalkDist (polySharpnessSet α hα0 hα1 n))) ≤
      abelianWalkDist (cayleyWalkDist (polySharpnessSet α hα0 hα1 n))
        ((c_mix / 2) * Real.log (n + 1 : ℝ)) :=
    abelianWalkDist_antitone (isProbDist_cayleyWalkDist (polySharpnessSet_nonempty α hα0 hα1 n))
      (by linarith [hN₁ n hn1])
  have hle_cu := hN₂ n hn2
  linarith

theorem proposition_four_poly_sharpness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ S : ∀ n : ℕ, Finset (ZMod (n + 1)),
      (∀ n, (S n).Nonempty) ∧
      (∀ n, ∀ s ∈ S n, -s ∈ S n) ∧
      (∀ n, IsIrreducibleAbelianWalk (cayleyWalkDist (S n))) ∧
      Tendsto (fun n ↦ ((S n).card : ℝ) / (n + 1 : ℝ) ^ α) atTop (𝓝 1) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ abelianWalkSpectralGap (cayleyWalkDist (S n))) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        c₁ * Real.log (n + 1 : ℝ) ≤ abelianWalkStdMixTime (cayleyWalkDist (S n)) ∧
        abelianWalkStdMixTime (cayleyWalkDist (S n)) ≤ c₂ * Real.log (n + 1 : ℝ)) ∧
      (∀ u > 0, ∃ c < 1, ∃ N₁ : ℕ, ∀ n ≥ N₁,
        abelianWalkDist (cayleyWalkDist (S n)) (u * Real.log (n + 1 : ℝ)) ≤ c) ∧
      Tendsto (fun n ↦ abelianWalkSpectralGap (cayleyWalkDist (S n)) *
        abelianWalkStdMixTime (cayleyWalkDist (S n))) atTop atTop ∧
      ¬ AbelianWalkHasCutoff (fun n ↦ ZMod (n + 1)) (fun n ↦ cayleyWalkDist (S n)) := by
  refine ⟨polySharpnessSet α hα0 hα1, polySharpnessSet_nonempty α hα0 hα1,
    polySharpnessSet_symm α hα0 hα1, isIrreducibleAbelianWalk_polySharpnessSet α hα0 hα1,
    polySharpness_card_tendsto α hα0 hα1, polySharpness_spectralGap_lower α hα0 hα1, ?_,
    fun _ hu ↦ polySharpness_dist_limsup_lt_one α hα0 hα1 hu, ?_,
    not_abelianWalkHasCutoff_polySharpnessSet α hα0 hα1⟩
  · obtain ⟨c₁, hc₁, N₁, hN₁⟩ := polySharpness_stdMixTime_lower α hα0 hα1
    obtain ⟨c₂, hc₂, N₂, hN₂⟩ := polySharpness_stdMixTime_upper α hα0 hα1
    exact ⟨c₁, c₂, hc₁, hc₂, max N₁ N₂, fun n hn ↦
      ⟨hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)⟩⟩
  · obtain ⟨c_gap, hc_gap, hgap⟩ := polySharpness_spectralGap_lower α hα0 hα1
    obtain ⟨c_mix, hc_mix, N₁, hmix⟩ := polySharpness_stdMixTime_lower α hα0 hα1
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (mul_pos hc_gap hc_mix) tendsto_log_nat_add_one_atTop)
    filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
    have hg := hgap n
    have hm := hmix n hn
    have hlog_nn : 0 ≤ Real.log (n + 1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
    have h0 : 0 ≤ abelianWalkSpectralGap (cayleyWalkDist (polySharpnessSet α hα0 hα1 n)) :=
      le_trans hc_gap.le hg
    have h1 : 0 ≤ c_mix * Real.log (n + 1 : ℝ) := mul_nonneg hc_mix.le hlog_nn
    exact (mul_le_mul hg hm h1 h0).trans_eq' (by ring)

end PropFour

end Papers.arxiv_2611_23180
