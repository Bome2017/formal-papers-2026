module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Papers.arxiv_2604_15042.PowerMomentBounds

/-!
# Large-Deviation Bounds (`prop:largedeviations`) and Prime-Power Helpers

This module proves Proposition `\label{prop:largedeviations}` (equations `(5.2)`–`(5.5)`) in
`main__1_.tex` (v3) from
`Papers.arxiv_2604_15042.eventually_moment_medium_large`, together with Markov and
support-monotonicity lemmas and prime-power product factorization helpers used downstream.

## Main declarations

- `Papers.arxiv_2604_15042.sieveMeasure_real_ge_le_integral_div`,
  `Papers.arxiv_2604_15042.sieveMeasure_real_le_of_support_subset`: Markov inequality and
  support-restricted monotonicity under `sieveMeasure σ x A`.
- `Papers.arxiv_2604_15042.eventually_prop_largedeviations`: Proposition
  `\label{prop:largedeviations}` for both signs `σ : Bool` and absolute implied constant `K_impl`.
- `Papers.arxiv_2604_15042.prod_finset_pow_factorization`,
  `Papers.arxiv_2604_15042.prod_finset_pow_cardFactors`: factorization and total prime factor
  count `Ω` for products of prime powers over a `Finset`.

## Source correspondence

- `main__1_.tex` (v3), Section 5, Proposition
  `\label{prop:largedeviations}` (equations `(5.2)`–`(5.5)`):
  `Papers.arxiv_2604_15042.eventually_prop_largedeviations`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

/-! ### 1. Markov and Support-Monotonicity Helpers -/

section MarkovHelpers

/-- Markov inequality for a nonnegative function `f : ℕ → ℝ` under `sieveMeasure σ x A`. -/
lemma sieveMeasure_real_ge_le_integral_div {σ : Bool} {x A r : ℝ} (hr : 0 < r)
    {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n) :
    (sieveMeasure σ x A).real {n : ℕ | r ≤ f n} ≤
      (∫ n, f n ∂(sieveMeasure σ x A)) / r := by
  let S : Set ℕ := {n : ℕ | r ≤ f n}
  have h1 : r * (sieveMeasure σ x A).real S ≤ ∫ n, f n ∂(sieveMeasure σ x A) := by
    calc r * (sieveMeasure σ x A).real S
        = (sieveMeasure σ x A).real S * r := mul_comm _ _
      _ = ∫ _ in S, r ∂(sieveMeasure σ x A) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ n in S, f n ∂(sieveMeasure σ x A) := by
          refine setIntegral_mono_on (integrable_const r).integrableOn
            (integrable_sieveMeasure f σ x A).integrableOn MeasurableSet.of_discrete ?_
          intro n hn
          exact hn
      _ ≤ ∫ n, f n ∂(sieveMeasure σ x A) :=
          setIntegral_le_integral (integrable_sieveMeasure f σ x A) (Eventually.of_forall hf)
  exact (le_div_iff₀ hr).mpr (by linarith)

private lemma sieveMeasure_real_ge_le_integral_abs_pow_div {σ : Bool} {x A r : ℝ} (hr : 0 < r)
    {s : ℕ} (f : ℕ → ℝ) :
    (sieveMeasure σ x A).real {n : ℕ | r ≤ |f n|} ≤
      (∫ n, |f n| ^ s ∂(sieveMeasure σ x A)) / r ^ s := by
  let S : Set ℕ := {n : ℕ | r ≤ |f n|}
  have hrpow_pos : 0 < r ^ s := pow_pos hr s
  have h1 : r ^ s * (sieveMeasure σ x A).real S ≤ ∫ n, |f n| ^ s ∂(sieveMeasure σ x A) := by
    calc r ^ s * (sieveMeasure σ x A).real S
        = (sieveMeasure σ x A).real S * r ^ s := mul_comm _ _
      _ = ∫ _ in S, r ^ s ∂(sieveMeasure σ x A) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ n in S, |f n| ^ s ∂(sieveMeasure σ x A) := by
          refine setIntegral_mono_on (integrable_const (r ^ s)).integrableOn
            (integrable_sieveMeasure _ σ x A).integrableOn MeasurableSet.of_discrete ?_
          intro n hn
          exact pow_le_pow_left₀ hr.le hn s
      _ ≤ ∫ n, |f n| ^ s ∂(sieveMeasure σ x A) :=
          setIntegral_le_integral (integrable_sieveMeasure _ σ x A)
            (Eventually.of_forall fun n ↦ pow_nonneg (abs_nonneg _) s)
  exact (le_div_iff₀ hrpow_pos).mpr (by linarith)

/-- Monotonicity of `(sieveMeasure σ x A).real` relative to a full-measure support set `S`. -/
lemma sieveMeasure_real_le_of_support_subset {σ : Bool} {x A : ℝ} {S E B : Set ℕ}
    (hS : sieveMeasure σ x A S = 1) (hsub : ∀ n ∈ S, n ∈ E → n ∈ B) :
    (sieveMeasure σ x A).real E ≤ (sieveMeasure σ x A).real B := by
  have hS_compl : sieveMeasure σ x A Sᶜ = 0 := by
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ, hS]
    simp
  have hEB : E ⊆ B ∪ Sᶜ := fun n hnE ↦ by
    by_cases hnS : n ∈ S
    · exact Or.inl (hsub n hnS hnE)
    · exact Or.inr hnS
  have hμ : sieveMeasure σ x A E ≤ sieveMeasure σ x A B :=
    (measure_mono hEB).trans ((measure_union_le B Sᶜ).trans (by simp [hS_compl]))
  exact ENNReal.toReal_mono (measure_ne_top _ _) hμ

end MarkovHelpers

/-! ### 2. Combinatorial and Calculus Helpers for `(5.5)` -/

section TinyTailHelpers

private lemma exists_finset_fun_sum_eq_of_le_sum (Q : Finset ℕ) (f : ℕ → ℕ) :
    ∀ m : ℕ, m ≤ ∑ p ∈ Q, f p →
      ∃ g : ℕ → ℕ, (∀ p, g p ≤ f p) ∧ (∀ p ∉ Q, g p = 0) ∧ ∑ p ∈ Q, g p = m := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.sum_empty] at hm
    refine ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, by simp; omega⟩
  | insert a t hat ih =>
    intro m hm
    rw [Finset.sum_insert hat] at hm
    let ga : ℕ := min m (f a)
    have hm' : m - ga ≤ ∑ p ∈ t, f p := by omega
    obtain ⟨g', hg'_le, hg'_out, hg'_sum⟩ := ih (m - ga) hm'
    let g : ℕ → ℕ := fun p ↦ if p = a then ga else g' p
    refine ⟨g, ?_, ?_, ?_⟩
    · intro p
      dsimp only [g]
      by_cases hp : p = a
      · subst hp; rw [ite_eq_left rfl]; exact min_le_right m (f p)
      · rw [ite_eq_right hp]; exact hg'_le p
    · intro p hp
      rw [Finset.mem_insert, not_or] at hp
      dsimp only [g]
      rw [ite_eq_right hp.1]
      exact hg'_out p hp.2
    · rw [Finset.sum_insert hat]
      have ha_val : g a = ga := ite_eq_left rfl
      have hsub : ∑ p ∈ t, g p = ∑ p ∈ t, g' p :=
        Finset.sum_congr rfl fun p hp ↦ by
          dsimp only [g]
          exact ite_eq_right fun (h : p = a) ↦ hat (h ▸ hp)
      rw [ha_val, hsub, hg'_sum]
      omega

private lemma strictMono_image_eq_imp {r : ℕ} {f₁ f₂ : Fin r → ℕ}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) :
    f₁ = f₂ := by
  have hval : ∀ k : ℕ, ∀ hk : k < r, f₁ ⟨k, hk⟩ = f₂ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let T₀ : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ i.1 < k)
      let T₁ : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ k ≤ i.1)
      have himg_lt : T₀.image f₁ = T₀.image f₂ := by
        refine Finset.image_congr fun i hi ↦ ?_
        exact ih i.1 (Finset.mem_filter.mp hi).2 i.2
      have hdecomp : ∀ (f : Fin r → ℕ), StrictMono f →
          T₁.image f = (Finset.univ.image f) \ (T₀.image f) := fun f hf ↦ by
        ext x
        simp only [T₁, T₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, not_exists, not_and]
        constructor
        · rintro ⟨i, hik, rfl⟩
          refine ⟨⟨i, rfl⟩, fun j hjk hji ↦ ?_⟩
          have heq := hf.injective hji
          subst heq
          omega
        · rintro ⟨⟨i, rfl⟩, hnot⟩
          refine ⟨i, ?_, rfl⟩
          by_contra! hik
          exact hnot i hik rfl
      have hT₁_eq : T₁.image f₁ = T₁.image f₂ := by
        rw [hdecomp f₁ hf₁, hdecomp f₂ hf₂, himg, himg_lt]
      have hk_mem : ⟨k, hk⟩ ∈ T₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have hne₁ : (T₁.image f₁).Nonempty := ⟨f₁ ⟨k, hk⟩, Finset.mem_image_of_mem _ hk_mem⟩
      have hne₂ : (T₁.image f₂).Nonempty := ⟨f₂ ⟨k, hk⟩, Finset.mem_image_of_mem _ hk_mem⟩
      have hmin₁ : (T₁.image f₁).min' hne₁ = f₁ ⟨k, hk⟩ := by
        refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk_mem)) ?_
        refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact hf₁.monotone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2)
      have hmin₂ : (T₁.image f₂).min' hne₂ = f₂ ⟨k, hk⟩ := by
        refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk_mem)) ?_
        refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact hf₂.monotone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2)
      rw [← hmin₁, ← hmin₂]
      simp only [hT₁_eq]
  ext i
  exact hval i.1 i.2

private lemma card_finset_fun_sum_eq_le_choose (Q : Finset ℕ) (m : ℕ) :
    ((Finset.univ : Finset (Q → Fin (m + 1))).filter
        (fun h ↦ ∑ p : Q, (h p : ℕ) = m)).card ≤
      (m + Q.card).choose Q.card := by
  classical
  let r : ℕ := Q.card
  let e : Fin r ≃ Q := (Q.equivFinOfCardEq rfl).symm
  let H : Finset (Q → Fin (m + 1)) :=
    Finset.univ.filter (fun h ↦ ∑ p : Q, (h p : ℕ) = m)
  let φ : (Q → Fin (m + 1)) → Fin r → ℕ :=
    fun h j ↦ (∑ i ∈ Finset.univ.filter (· ≤ j), (h (e i) : ℕ)) + j.1
  have hstrict : ∀ h : Q → Fin (m + 1), StrictMono (φ h) := fun h j₁ j₂ hj ↦ by
    have hsub : Finset.univ.filter (· ≤ j₁) ⊆ Finset.univ.filter (· ≤ j₂) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hj.le⟩
    have hsum : ∑ i ∈ Finset.univ.filter (· ≤ j₁), (h (e i) : ℕ) ≤
        ∑ i ∈ Finset.univ.filter (· ≤ j₂), (h (e i) : ℕ) :=
      Finset.sum_le_sum_of_subset hsub
    have hjv : j₁.1 < j₂.1 := hj
    dsimp only [φ]
    omega
  have hmaps : ∀ h ∈ H, Finset.univ.image (φ h) ∈ (Finset.range (m + r)).powersetCard r := by
    intro h hh
    have hsum_h : ∑ i : Fin r, (h (e i) : ℕ) = m := by
      rw [Fintype.sum_equiv e _ (fun p : Q ↦ (h p : ℕ)) (fun _ ↦ rfl)]
      exact (Finset.mem_filter.mp hh).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      have hle_m : ∑ i ∈ Finset.univ.filter (· ≤ j), (h (e i) : ℕ) ≤ m :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hsum_h
      have hjr : j.1 < r := j.2
      exact Finset.mem_range.mpr (by dsimp only [φ]; omega)
    · rw [Finset.card_image_of_injective _ (hstrict h).injective, Finset.card_univ,
        Fintype.card_fin]
  have hinj : Set.InjOn (fun h ↦ Finset.univ.image (φ h)) (H : Set (Q → Fin (m + 1))) := by
    intro h₁ _ h₂ _ himg
    have hφ : φ h₁ = φ h₂ := strictMono_image_eq_imp (hstrict h₁) (hstrict h₂) himg
    have hpref : ∀ j : Fin r,
        ∑ i ∈ Finset.univ.filter (· ≤ j), (h₁ (e i) : ℕ) =
          ∑ i ∈ Finset.univ.filter (· ≤ j), (h₂ (e i) : ℕ) := fun j ↦ by
      have hj := congrFun hφ j
      dsimp only [φ] at hj
      omega
    have heval : ∀ k : ℕ, ∀ hk : k < r, (h₁ (e ⟨k, hk⟩) : ℕ) = (h₂ (e ⟨k, hk⟩) : ℕ) := by
      intro k hk
      cases k with
      | zero =>
        have hfilt : Finset.univ.filter (· ≤ (⟨0, hk⟩ : Fin r)) = {⟨0, hk⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_def]
          omega
        have hp := hpref ⟨0, hk⟩
        simpa [hfilt] using hp
      | succ k' =>
        have hk' : k' < r := by omega
        have hfilt :
            Finset.univ.filter (· ≤ (⟨k' + 1, hk⟩ : Fin r)) =
              insert ⟨k' + 1, hk⟩ (Finset.univ.filter (· ≤ (⟨k', hk'⟩ : Fin r))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.le_def]
          omega
        have hnot : (⟨k' + 1, hk⟩ : Fin r) ∉ Finset.univ.filter (· ≤ (⟨k', hk'⟩ : Fin r)) := by
          simp [Fin.le_def]
        have hp1 := hpref ⟨k' + 1, hk⟩
        have hp0 := hpref ⟨k', hk'⟩
        rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot] at hp1
        omega
    ext p
    have hp := heval (e.symm p).1 (e.symm p).2
    simpa [Fin.eta] using hp
  have hc := Finset.card_le_card_of_injOn (fun h ↦ Finset.univ.image (φ h)) hmaps hinj
  simpa only [Finset.card_powersetCard, Finset.card_range] using hc

private lemma choose_le_exp_div_pow (n r : ℕ) (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hexp_ge : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
    have hhas : HasSum (fun q : ℕ ↦ (r : ℝ) ^ q / (q.factorial : ℝ)) (Real.exp (r : ℝ)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r : ℝ)
    have hterm := le_hasSum hhas r fun q _ ↦ by positivity
    have hexp_eq : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
      rw [← Real.exp_nat_mul, mul_one]
    exact hterm.trans_eq hexp_eq
  have hfac_inv : (r.factorial : ℝ)⁻¹ ≤ (Real.exp 1) ^ r / (r : ℝ) ^ r := by
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    rw [inv_eq_one_div, div_le_div_iff₀ hfac_pos (pow_pos hr_pos r)]
    calc 1 * (r : ℝ) ^ r
        = ((r : ℝ) ^ r / (r.factorial : ℝ)) * (r.factorial : ℝ) := by
          field_simp [hfac_pos.ne']
      _ ≤ (Real.exp 1) ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_ge hfac_pos.le
  calc (n.choose r : ℝ)
      ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r n
    _ = (n : ℝ) ^ r * (r.factorial : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (n : ℝ) ^ r * ((Real.exp 1) ^ r / (r : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hfac_inv (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by
        rw [div_pow, mul_pow]; ring

private lemma r_mul_log_exp_add_div_le {M u U : ℝ} (hM : 0 < M) (hu : 0 < u) (hU : u ≤ U) :
    u * Real.log (Real.exp 1 * (M + u) / u) ≤ U * Real.log (Real.exp 1 * (M + U) / U) := by
  let f : ℝ → ℝ := fun t ↦ t * (1 + Real.log (M + t) - Real.log t)
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    refine continuousOn_id.mul ((continuousOn_const.add ?_).sub ?_)
    · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦ by
        linarith [Set.mem_Ioi.mp ht]
    · exact ContinuousOn.log continuousOn_id fun t ht ↦ (Set.mem_Ioi.mp ht).ne'
  have hderiv_at : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (1 * (1 + Real.log (M + t) - Real.log t) + t * (1 / (M + t) - 1 / t)) t :=
    fun t ht ↦ by
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hd1 : HasDerivAt (fun x : ℝ ↦ M + x) 1 t := by
        simpa using (hasDerivAt_id' t).const_add M
      have hd_log1 : HasDerivAt (fun x : ℝ ↦ Real.log (M + x)) (1 / (M + t)) t := by
        simpa [one_div] using hd1.log (by linarith)
      have hd_log2 : HasDerivAt Real.log (1 / t) t := by
        simpa [one_div] using (hasDerivAt_id' t).log ht0.ne'
      have hd_rhs :
          HasDerivAt (fun x : ℝ ↦ 1 + Real.log (M + x) - Real.log x) (1 / (M + t) - 1 / t) t :=
        (hd_log1.const_add 1).sub hd_log2
      exact (hasDerivAt_id' t).mul hd_rhs
  have hmono : MonotoneOn f (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont ?_ ?_
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hderiv_at t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      rw [(hderiv_at t ht).deriv]
      have hlog_nn : 0 ≤ Real.log (M + t) - Real.log t :=
        sub_nonneg.mpr (Real.log_le_log ht0 (by linarith))
      have hsimp : 1 * (1 + Real.log (M + t) - Real.log t) + t * (1 / (M + t) - 1 / t) =
          (Real.log (M + t) - Real.log t) + t / (M + t) := by
        field_simp [ht0.ne', (by linarith : M + t ≠ 0)]
        ring
      rw [hsimp]
      exact add_nonneg hlog_nn (div_nonneg ht0.le (by linarith))
  have hfeq : ∀ t : ℝ, 0 < t → f t = t * Real.log (Real.exp 1 * (M + t) / t) := fun t ht ↦ by
    dsimp only [f]
    rw [Real.log_div (mul_pos (Real.exp_pos 1) (by linarith)).ne' ht.ne',
      Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
  rw [← hfeq u hu, ← hfeq U (hu.trans_le hU)]
  exact hmono hu (hu.trans_le hU) hU

private lemma choose_add_card_le_pow_three {kStar r m : ℕ} (hk16 : 16 ≤ kStar) (hr1 : 1 ≤ r)
    (hr_le : (r : ℝ) ≤ (1 / (4 * Real.log 2)) * Real.log kStar)
    (hm_le : (m : ℝ) ≤ 46 * Real.log kStar) :
    ((m + r).choose r : ℝ) ≤ (kStar : ℝ) ^ 3 := by
  have hk_pos : (0 : ℝ) < (kStar : ℝ) := by exact_mod_cast (by omega : 0 < kStar)
  have hlogk_pos : 0 < Real.log (kStar : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < kStar))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α : ℝ := 1 / (4 * Real.log 2)
  let M : ℝ := 46 * Real.log kStar
  let U : ℝ := α * Real.log kStar
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hchoose_le :
      ((m + r).choose r : ℝ) ≤ (Real.exp 1 * (M + (r : ℝ)) / (r : ℝ)) ^ r := by
    have h1 := choose_le_exp_div_pow (m + r) r hr1
    have hmr : ((m + r : ℕ) : ℝ) ≤ M + (r : ℝ) := by push_cast; linarith
    calc ((m + r).choose r : ℝ)
        ≤ (Real.exp 1 * ((m + r : ℕ) : ℝ) / (r : ℝ)) ^ r := h1
      _ ≤ (Real.exp 1 * (M + (r : ℝ)) / (r : ℝ)) ^ r := by
          gcongr
  have hbase_pos : 0 < Real.exp 1 * (M + (r : ℝ)) / (r : ℝ) := by positivity
  have hexp_eq :
      (Real.exp 1 * (M + (r : ℝ)) / (r : ℝ)) ^ r =
        Real.exp ((r : ℝ) * Real.log (Real.exp 1 * (M + (r : ℝ)) / (r : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
  have hmono := r_mul_log_exp_add_div_le hM_pos hr_pos hr_le
  have harg_eq : Real.exp 1 * (M + U) / U = Real.exp 1 * ((46 + α) / α) := by
    dsimp only [M, U]
    field_simp [hlogk_pos.ne', (by positivity : α ≠ 0)]
  have hnum_lt : Real.exp 1 * ((46 + α) / α) < Real.exp 6 := by
    have hlog2_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
    have hratio_lt : (46 + α) / α < 129 := by
      have heq : (46 + α) / α = 184 * Real.log 2 + 1 := by
        dsimp only [α]; field_simp [hlog2_pos.ne']; ring
      linarith
    have hexp_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hexp_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow6 : (2.71 : ℝ) ^ 6 < Real.exp 6 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    nlinarith
  have hlog_lt6 : Real.log (Real.exp 1 * ((46 + α) / α)) < 6 := by
    have h := Real.log_lt_log (by positivity) hnum_lt
    rwa [Real.log_exp] at h
  have hα_lt : α < 0.361 := by
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp only [α]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hU_le3 : U * Real.log (Real.exp 1 * (M + U) / U) ≤ 3 * Real.log kStar := by
    rw [harg_eq]
    have h1 : α * Real.log (Real.exp 1 * ((46 + α) / α)) ≤ 3 := by
      have hpos : 0 ≤ Real.log (Real.exp 1 * ((46 + α) / α)) := by
        refine Real.log_nonneg ?_
        have h_gt1 : 1 ≤ (46 + α) / α := by
          rw [one_le_div (by positivity)]; linarith [(by positivity : 0 < α)]
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        nlinarith
      nlinarith
    dsimp only [U]
    calc (α * Real.log kStar) * Real.log (Real.exp 1 * ((46 + α) / α))
        = (α * Real.log (Real.exp 1 * ((46 + α) / α))) * Real.log kStar := by ring
      _ ≤ 3 * Real.log kStar := mul_le_mul_of_nonneg_right h1 hlogk_pos.le
  calc ((m + r).choose r : ℝ)
      ≤ Real.exp ((r : ℝ) * Real.log (Real.exp 1 * (M + (r : ℝ)) / (r : ℝ))) :=
        hchoose_le.trans_eq hexp_eq
    _ ≤ Real.exp (U * Real.log (Real.exp 1 * (M + U) / U)) := Real.exp_le_exp.mpr hmono
    _ ≤ Real.exp (3 * Real.log kStar) := Real.exp_le_exp.mpr hU_le3
    _ = (kStar : ℝ) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hk_pos]

private lemma tiny_valuation_large_deviation_le {σ : Bool} {x A C₁ : ℝ} {kStar : ℕ}
    (hx1 : 1 ≤ x) (hk2 : 2 ≤ kStar) (hkPlus : (kStar : ℝ) ≤ KPlusParam x) (hC₁ : 46 ≤ C₁)
    (htiny : ∀ (P : Finset ℕ) (h : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar ∧ 1 ≤ h p) →
      (sieveMeasure σ x A).real
          {n : ℕ | ∀ p ∈ P,
            padicValNat p (signedShift σ n kStar) - padicValNat p kStar ≥ h p} ≤
        (∏ p ∈ P, ((p : ℝ) ^ h p)⁻¹) + x ^ (-(3 / 10 : ℝ))) :
    (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤
      ∑ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ^ 4 ∣ kStar),
        ((padicValNat p (signedShift σ n kStar) : ℝ) - (padicValNat p kStar : ℝ))} ≤
      3 / (2 * Real.pi ^ 2 * (kStar : ℝ) ^ 2) := by
  classical
  let Q : Finset ℕ :=
    (Finset.Icc 1 ⌊wParam x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ^ 4 ∣ kStar)
  have hQ_pr : ∀ p ∈ Q, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hQ_w : ∀ p ∈ Q, (p : ℝ) ≤ wParam x := fun p hp ↦ by
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact (Nat.le_floor_iff (wParam_nonneg hx1)).mp hpI.2
  have hQ_dvd : ∀ p ∈ Q, p ^ 4 ∣ kStar := fun p hp ↦ (Finset.mem_filter.mp hp).2.2
  have hk_pos_nat : 0 < kStar := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log (kStar : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < kStar))
  by_cases hr0 : Q.card = 0
  · have hQ_empty : Q = ∅ := Finset.card_eq_zero.mp hr0
    have hC₁_pos : 0 < C₁ * Real.log (kStar : ℝ) := mul_pos (by linarith) hlogk_pos
    have hset_empty :
        {n : ℕ | C₁ * Real.log kStar ≤
          ∑ p ∈ Q, ((padicValNat p (signedShift σ n kStar) : ℝ) -
            (padicValNat p kStar : ℝ))} = ∅ := by
      ext n
      simp only [hQ_empty, Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_le]
      exact hC₁_pos
    rw [hset_empty, MeasureTheory.measureReal_empty]
    positivity
  · have hr1 : 1 ≤ Q.card := Nat.pos_of_ne_zero hr0
    have hprod_dvd_gen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ^ 4 ∣ kStar) →
        (∏ p ∈ T, p ^ 4) ∣ kStar := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a t hat ih =>
        intro hT
        have ha := hT a (Finset.mem_insert_self a t)
        have ht : ∀ p ∈ t, p.Prime ∧ p ^ 4 ∣ kStar := fun p hp ↦
          hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ 4) (∏ p ∈ t, p ^ 4) := by
          refine Nat.Coprime.prod_right fun p hp ↦ ?_
          exact ((Nat.coprime_primes ha.1 (ht p hp).1).mpr fun h ↦ hat (h ▸ hp)).pow 4 4
        rw [Finset.prod_insert hat]
        exact hcop.mul_dvd_of_dvd_of_dvd ha.2 (ih ht)
    have hprod_dvd : (∏ p ∈ Q, p ^ 4) ∣ kStar :=
      hprod_dvd_gen Q fun p hp ↦ ⟨hQ_pr p hp, hQ_dvd p hp⟩
    have hpow_le_k : 2 ^ (4 * Q.card) ≤ kStar := by
      have hprod_ge : 2 ^ (4 * Q.card) ≤ ∏ p ∈ Q, p ^ 4 := by
        calc 2 ^ (4 * Q.card)
            = (2 ^ 4) ^ Q.card := by rw [pow_mul]
          _ = ∏ _p ∈ Q, 2 ^ 4 := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ Q, p ^ 4 :=
              Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hQ_pr p hp).two_le 4
      exact hprod_ge.trans (Nat.le_of_dvd hk_pos_nat hprod_dvd)
    have hk16 : 16 ≤ kStar := by
      have h16 : 2 ^ 4 ≤ 2 ^ (4 * Q.card) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hr_le_log : (Q.card : ℝ) ≤ (1 / (4 * Real.log 2)) * Real.log (kStar : ℝ) := by
      have hpowR : (2 : ℝ) ^ (4 * Q.card) ≤ (kStar : ℝ) := by exact_mod_cast hpow_le_k
      have hlog := Real.log_le_log (by positivity) hpowR
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    let m : ℕ := ⌈44 * Real.log (kStar : ℝ)⌉₊
    have hm_ge : 44 * Real.log (kStar : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hk_pos_R : (0 : ℝ) < (kStar : ℝ) := by exact_mod_cast hk_pos_nat
    have hlogk_ge1 : 1 ≤ Real.log (kStar : ℝ) := by
      have hek : Real.exp 1 ≤ (kStar : ℝ) := by
        have hk16R : (16 : ℝ) ≤ (kStar : ℝ) := by exact_mod_cast hk16
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le hk_pos_R).mpr hek
    have hm_le46 : (m : ℝ) ≤ 46 * Real.log (kStar : ℝ) := by
      have h1 : (m : ℝ) < 44 * Real.log (kStar : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hm_le_C1 : (m : ℝ) ≤ C₁ * Real.log (kStar : ℝ) :=
      hm_le46.trans (mul_le_mul_of_nonneg_right hC₁ hlogk_pos.le)
    let H : Finset (Q → Fin (m + 1)) :=
      Finset.univ.filter (fun h ↦ ∑ p : Q, (h p : ℕ) = m)
    let E_h : (Q → Fin (m + 1)) → Set ℕ := fun h ↦
      {n : ℕ | ∀ p ∈ Q.filter (fun p ↦ ∃ hp : p ∈ Q, 1 ≤ (h ⟨p, hp⟩ : ℕ)),
        padicValNat p (signedShift σ n kStar) - padicValNat p kStar ≥
          if hp : p ∈ Q then (h ⟨p, hp⟩ : ℕ) else 0}
    have hsub_union :
        {n : ℕ | C₁ * Real.log kStar ≤
          ∑ p ∈ Q, ((padicValNat p (signedShift σ n kStar) : ℝ) -
            (padicValNat p kStar : ℝ))} ⊆ ⋃ h ∈ H, E_h h := by
      intro n hn
      have hreal_m : (m : ℝ) ≤ ∑ p ∈ Q,
          ((padicValNat p (signedShift σ n kStar) - padicValNat p kStar : ℕ) : ℝ) := by
        have hnat_le : ∀ p ∈ Q,
            ((padicValNat p (signedShift σ n kStar) : ℝ) - (padicValNat p kStar : ℝ)) ≤
              ((padicValNat p (signedShift σ n kStar) - padicValNat p kStar : ℕ) : ℝ) :=
          fun p _ ↦ by
            by_cases hle : padicValNat p kStar ≤ padicValNat p (signedShift σ n kStar)
            · rw [Nat.cast_sub hle]
            · have hsub0 : padicValNat p (signedShift σ n kStar) - padicValNat p kStar = 0 := by
                omega
              rw [hsub0, Nat.cast_zero]
              have hlt : (padicValNat p (signedShift σ n kStar) : ℝ) < (padicValNat p kStar : ℝ) :=
                by exact_mod_cast Nat.lt_of_not_ge hle
              linarith
        exact hm_le_C1.trans (hn.trans (Finset.sum_le_sum hnat_le))
      have hnat_m : m ≤ ∑ p ∈ Q, (padicValNat p (signedShift σ n kStar) - padicValNat p kStar) := by
        exact_mod_cast hreal_m.trans_eq (Nat.cast_sum _ _).symm
      obtain ⟨g, hg_le, _, hg_sum⟩ := exists_finset_fun_sum_eq_of_le_sum Q
        (fun p ↦ padicValNat p (signedShift σ n kStar) - padicValNat p kStar) m hnat_m
      have hg_lt : ∀ p : Q, g p.1 < m + 1 := fun p ↦ by
        have h1 : g p.1 ≤ ∑ q ∈ Q, g q := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) p.2
        omega
      let h : Q → Fin (m + 1) := fun p ↦ ⟨g p.1, hg_lt p⟩
      have hh_mem : h ∈ H := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Finset.sum_coe_sort Q g).trans hg_sum⟩
      refine Set.mem_iUnion₂.mpr ⟨h, hh_mem, fun p hp ↦ ?_⟩
      rcases Finset.mem_filter.mp hp with ⟨hpQ, _⟩
      rw [dite_eq_left hpQ]
      exact hg_le p
    have hEh_le : ∀ h ∈ H, (sieveMeasure σ x A).real (E_h h) ≤
        (2 : ℝ) ^ (-(m : ℝ)) + x ^ (-(3 / 10 : ℝ)) := fun h hh ↦ by
      let P : Finset ℕ := Q.filter (fun p ↦ ∃ hp : p ∈ Q, 1 ≤ (h ⟨p, hp⟩ : ℕ))
      let hfun : ℕ → ℕ := fun p ↦ if hp : p ∈ Q then (h ⟨p, hp⟩ : ℕ) else 0
      have hP_spec : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar ∧ 1 ≤ hfun p := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpQ, _, hp1⟩
        refine ⟨hQ_pr p hpQ, hQ_w p hpQ, hQ_dvd p hpQ, ?_⟩
        dsimp only [hfun]
        rw [dite_eq_left hpQ]
        exact hp1
      have hbd := htiny P hfun hP_spec
      have hprod_le : ∏ p ∈ P, ((p : ℝ) ^ hfun p)⁻¹ ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
        have hsum_hfun : ∑ p ∈ P, hfun p = m := by
          have hsub : P ⊆ Q := Finset.filter_subset _ _
          have hsum_Q : ∑ p ∈ P, hfun p = ∑ p ∈ Q, hfun p := by
            refine Finset.sum_subset hsub fun p hpQ hpnot ↦ ?_
            simp only [P, Finset.mem_filter, not_and, not_exists] at hpnot
            have h0 : (h ⟨p, hpQ⟩ : ℕ) = 0 := by
              have := hpnot hpQ hpQ
              omega
            dsimp only [hfun]
            rw [dite_eq_left hpQ, h0]
          rw [hsum_Q, ← Finset.sum_coe_sort Q hfun]
          calc ∑ p : Q, hfun p.1
              = ∑ p : Q, (h p : ℕ) := Finset.sum_congr rfl fun p _ ↦ by
                  dsimp only [hfun]; rw [dite_eq_left p.2]
            _ = m := (Finset.mem_filter.mp hh).2
        calc ∏ p ∈ P, ((p : ℝ) ^ hfun p)⁻¹
            ≤ ∏ p ∈ P, (2 : ℝ)⁻¹ ^ hfun p := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_spec p hp).1.two_le
              rw [← inv_pow]
              exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hp2) _
          _ = (2 : ℝ)⁻¹ ^ ∑ p ∈ P, hfun p := Finset.prod_pow_eq_pow_sum P hfun (2 : ℝ)⁻¹
          _ = (2 : ℝ) ^ (-(m : ℝ)) := by
              rw [hsum_hfun, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact hbd.trans (add_le_add hprod_le le_rfl)
    have h2m_le : (2 : ℝ) ^ (-(m : ℝ)) ≤ ((kStar : ℝ) ^ 30)⁻¹ := by
      have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h30_le : 30 * Real.log (kStar : ℝ) ≤ (m : ℝ) * Real.log 2 := by nlinarith
      have hpow : (kStar : ℝ) ^ 30 ≤ (2 : ℝ) ^ m := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (kStar : ℝ) ^ 30), Real.log_pow,
          ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), Real.log_pow]
        push_cast
        exact Real.exp_le_exp.mpr h30_le
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow
    have hx_le : x ^ (-(3 / 10 : ℝ)) ≤ ((kStar : ℝ) ^ 30)⁻¹ := by
      have hk30 : (kStar : ℝ) ^ 30 ≤ x ^ (3 / 10 : ℝ) := by
        calc (kStar : ℝ) ^ 30
            ≤ (KPlusParam x) ^ 30 := pow_le_pow_left₀ (by positivity) hkPlus 30
          _ = x ^ (3 / 10 : ℝ) := by
              rw [KPlusParam_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              congr 1; norm_num
      rw [Real.rpow_neg (by linarith), inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hk30
    have hH_card : (H.card : ℝ) ≤ (kStar : ℝ) ^ 3 := by
      have hH_le : (H.card : ℝ) ≤ ((m + Q.card).choose Q.card : ℝ) := by
        exact_mod_cast card_finset_fun_sum_eq_le_choose Q m
      exact hH_le.trans (choose_add_card_le_pow_three hk16 hr1 hr_le_log hm_le46)
    have hpi_le : 2 * ((kStar : ℝ) ^ 27)⁻¹ ≤ 3 / (2 * Real.pi ^ 2 * (kStar : ℝ) ^ 2) := by
      have hk_pos : (0 : ℝ) < (kStar : ℝ) := by positivity
      have hk16R : (16 : ℝ) ≤ (kStar : ℝ) := by exact_mod_cast hk16
      have h25 : (64 : ℝ) ≤ (kStar : ℝ) ^ 25 := by
        have h1 : (64 : ℝ) ≤ (16 : ℝ) ^ 2 := by norm_num
        have h2 : (16 : ℝ) ^ 2 ≤ (kStar : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hk16R 2
        have h3 : (kStar : ℝ) ^ 2 ≤ (kStar : ℝ) ^ 25 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hpi2_pos : 0 < 2 * Real.pi ^ 2 * (kStar : ℝ) ^ 2 := by positivity
      have hcoef : (1 / 32 : ℝ) ≤ 3 / (2 * Real.pi ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_pos]
      calc 2 * ((kStar : ℝ) ^ 27)⁻¹
          = (2 / (kStar : ℝ) ^ 25) * ((kStar : ℝ) ^ 2)⁻¹ := by
            rw [show (27 : ℕ) = 25 + 2 by norm_num, pow_add, mul_inv, div_eq_mul_inv]; ring
        _ ≤ (2 / 64 : ℝ) * ((kStar : ℝ) ^ 2)⁻¹ := by
            gcongr
        _ = (1 / 32 : ℝ) * ((kStar : ℝ) ^ 2)⁻¹ := by norm_num
        _ ≤ (3 / (2 * Real.pi ^ 2)) * ((kStar : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = 3 / (2 * Real.pi ^ 2 * (kStar : ℝ) ^ 2) := by ring
    calc (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤
            ∑ p ∈ Q, ((padicValNat p (signedShift σ n kStar) : ℝ) -
              (padicValNat p kStar : ℝ))}
        ≤ (sieveMeasure σ x A).real (⋃ h ∈ H, E_h h) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_union)
      _ ≤ ∑ h ∈ H, (sieveMeasure σ x A).real (E_h h) :=
          MeasureTheory.measureReal_biUnion_finset_le H E_h
      _ ≤ ∑ _h ∈ H, (2 * ((kStar : ℝ) ^ 30)⁻¹) :=
          Finset.sum_le_sum fun h hh ↦ (hEh_le h hh).trans (by linarith [h2m_le, hx_le])
      _ = (H.card : ℝ) * (2 * ((kStar : ℝ) ^ 30)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (kStar : ℝ) ^ 3 * (2 * ((kStar : ℝ) ^ 30)⁻¹) :=
          mul_le_mul_of_nonneg_right hH_card (by positivity)
      _ = 2 * ((kStar : ℝ) ^ 27)⁻¹ := by
          rw [show (30 : ℕ) = 3 + 27 by norm_num, pow_add, mul_inv]
          have hk3_ne : (kStar : ℝ) ^ 3 ≠ 0 := by positivity
          field_simp [hk3_ne]
      _ ≤ 3 / (2 * Real.pi ^ 2 * (kStar : ℝ) ^ 2) := hpi_le

end TinyTailHelpers

/-! ### 3. Large-Deviation Bounds (`prop:largedeviations`) -/

section LargeDeviations

/-- Proposition `\label{prop:largedeviations}` (`main__1_.tex` v3,
equations `(5.2)`–`(5.5)`): for every `C₂ ≥ 16`, there exist `A ≥ 334` and `C₁₀ > 0` such that
for every `C₁ ≥ C₁₀`, eventually as `x → ∞`, for both signs `σ : Bool` and every
`2 ≤ kStar ≤ K₊(x)`, `sieveMeasure σ x A` concentrates full probability on `[x, 2x]` divisible by
`p^4` (`p ≤ w(x)`), the first three large-deviation probabilities are bounded by
`K_impl / (C₂ * kStar^2)` for an absolute constant `K_impl > 0` independent of `A`, `C₁`, and `C₂`,
and the tiny-prime excess valuation probability is bounded by `3 / (2 * π^2 * kStar^2)`. -/
theorem eventually_prop_largedeviations :
    ∃ K_impl > 0, ∀ {C₂ : ℝ}, 16 ≤ C₂ →
      ∃ A : ℝ, 334 ≤ A ∧ ∃ C₁₀ > 0, ∀ {C₁ : ℝ}, C₁₀ ≤ C₁ →
        ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ),
          2 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
          (sieveMeasure σ x A {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n} = 1) ∧
          (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤
            ∑ p ∈ (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
                (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
              if p ∣ signedShift σ n kStar then (1 : ℝ) else 0} ≤
            K_impl / (C₂ * (kStar : ℝ) ^ 2) ∧
          (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤
            ∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
                (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
              ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)} ≤
            K_impl / (C₂ * (kStar : ℝ) ^ 2) ∧
          (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤
            ∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
                (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
              ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0} ≤
            K_impl / (C₂ * (kStar : ℝ) ^ 2) ∧
          (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤
            ∑ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ^ 4 ∣ kStar),
              ((padicValNat p (signedShift σ n kStar) : ℝ) - (padicValNat p kStar : ℝ))} ≤
            3 / (2 * Real.pi ^ 2 * (kStar : ℝ) ^ 2) := by
  obtain ⟨A₀, D₁, D₂, D₃, hA₀, hD₁, hD₂, hD₃, hmom⟩ := eventually_moment_medium_large
  refine ⟨1, by norm_num, fun {C₂} hC₂ ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B₂ : ℝ := 2 + (Real.log C₂ + 1) / Real.log 2
  let A : ℝ := max (max A₀ 334) B₂
  have hA334 : 334 ≤ A := (le_max_right A₀ 334).trans (le_max_left _ _)
  have hA_A₀ : A₀ ≤ A := (le_max_left A₀ 334).trans (le_max_left _ _)
  have hB₂_le_A : B₂ ≤ A := le_max_right _ _
  let C₁₀ : ℝ := max 46 (Real.exp 1 * max (D₁ * A) (max (D₂ * A) (D₃ * A)))
  have hC₁₀_pos : 0 < C₁₀ := (by norm_num : (0 : ℝ) < 46).trans_le (le_max_left _ _)
  refine ⟨A, hA334, C₁₀, hC₁₀_pos, fun {C₁} hC₁ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmom hA_A₀] with x hx1 hmom_x σ kStar hk2 hkPlus
  have hk_real2 : (2 : ℝ) ≤ (kStar : ℝ) := by exact_mod_cast hk2
  have hlogk_ge : Real.log 2 ≤ Real.log (kStar : ℝ) := Real.log_le_log (by norm_num) hk_real2
  have hlogk_pos : 0 < Real.log (kStar : ℝ) := hlog2_pos.trans_le hlogk_ge
  have hC₁_46 : 46 ≤ C₁ := (le_max_left _ _).trans hC₁
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC₁₀_pos hC₁
  have hr_pos : 0 < C₁ * Real.log (kStar : ℝ) := mul_pos hC₁_pos hlogk_pos
  have hCk64 : 64 ≤ C₂ * (kStar : ℝ) ^ 2 := by nlinarith
  have hlogCk_gt3 : 3 < Real.log (C₂ * (kStar : ℝ) ^ 2) := by
    have hexp3 : Real.exp 3 < C₂ * (kStar : ℝ) ^ 2 := by
      have hexp1 : Real.exp 1 < 2.75 := by linarith [Real.exp_one_lt_d9]
      have hexp3_lt : (Real.exp 1) ^ 3 < 64 :=
        (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp3
  let s : ℕ := ⌈Real.log (C₂ * (kStar : ℝ) ^ 2)⌉₊
  have hs_ge3 : 3 ≤ s := by
    have : 3 < s := Nat.lt_ceil.mpr (by exact_mod_cast hlogCk_gt3)
    omega
  have hs_le_exp : Real.log (C₂ * (kStar : ℝ) ^ 2) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le_A : (s : ℝ) ≤ A * Real.log (kStar : ℝ) := by
    have hlogC₂_nn : 0 ≤ Real.log C₂ := Real.log_nonneg (by linarith)
    have hceil_lt : (s : ℝ) < Real.log (C₂ * (kStar : ℝ) ^ 2) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hlog_eq : Real.log (C₂ * (kStar : ℝ) ^ 2) = Real.log C₂ + 2 * Real.log (kStar : ℝ) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hdiv_le : Real.log C₂ + 1 ≤ ((Real.log C₂ + 1) / Real.log 2) * Real.log (kStar : ℝ) := by
      calc Real.log C₂ + 1
          = ((Real.log C₂ + 1) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ ((Real.log C₂ + 1) / Real.log 2) * Real.log (kStar : ℝ) :=
            mul_le_mul_of_nonneg_left hlogk_ge (by positivity)
    calc (s : ℝ)
        ≤ Real.log (C₂ * (kStar : ℝ) ^ 2) + 1 := hceil_lt.le
      _ = (Real.log C₂ + 1) + 2 * Real.log (kStar : ℝ) := by linarith
      _ ≤ B₂ * Real.log (kStar : ℝ) := by dsimp only [B₂]; linarith
      _ ≤ A * Real.log (kStar : ℝ) := mul_le_mul_of_nonneg_right hB₂_le_A hlogk_pos.le
  have hexp_s_le : Real.exp (-(s : ℝ)) ≤ 1 / (C₂ * (kStar : ℝ) ^ 2) := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc C₂ * (kStar : ℝ) ^ 2
        = Real.exp (Real.log (C₂ * (kStar : ℝ) ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (s : ℝ) := Real.exp_le_exp.mpr hs_le_exp
  obtain ⟨⟨hsupp_eq, _⟩, hmom_k⟩ := hmom_x σ
  obtain ⟨hm_med, hm_large, hm_pow, hm_tiny⟩ := hmom_k kStar hk2 hkPlus
  have hC₁_e : Real.exp 1 * max (D₁ * A) (max (D₂ * A) (D₃ * A)) ≤ C₁ :=
    (le_max_right _ _).trans hC₁
  refine ⟨hsupp_eq, ?_, ?_, ?_, ?_⟩
  · -- (5.2): medium primes
    let f : ℕ → ℝ := fun n ↦ ∑ p ∈ (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
      if p ∣ signedShift σ n kStar then (1 : ℝ) else 0
    have hsub_abs : (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤ f n} ≤
        (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤ |f n|} :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ hn ↦ hn.trans (le_abs_self _)))
    have hmark := sieveMeasure_real_ge_le_integral_abs_pow_div (σ := σ) (x := x) (A := A) hr_pos
      (s := s) f
    have hint := hm_med s hs_ge3 hs_le_A
    have hD₁_C₁ : D₁ * A ≤ C₁ / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos 1).le).trans hC₁_e
    have hratio : D₁ * (s : ℝ) / (C₁ * Real.log (kStar : ℝ)) ≤ Real.exp (-1) := by
      calc D₁ * (s : ℝ) / (C₁ * Real.log (kStar : ℝ))
          ≤ D₁ * (A * Real.log (kStar : ℝ)) / (C₁ * Real.log (kStar : ℝ)) := by gcongr
        _ = D₁ * A / C₁ := by field_simp [hlogk_pos.ne']
        _ ≤ (C₁ / Real.exp 1) / C₁ := div_le_div_of_nonneg_right hD₁_C₁ hC₁_pos.le
        _ = Real.exp (-1) := by rw [Real.exp_neg]; field_simp [hC₁_pos.ne']
    have hpow_le : (D₁ * (s : ℝ)) ^ s / (C₁ * Real.log (kStar : ℝ)) ^ s ≤
        1 / (C₂ * (kStar : ℝ) ^ 2) := by
      rw [← div_pow]
      calc (D₁ * (s : ℝ) / (C₁ * Real.log (kStar : ℝ))) ^ s
          ≤ (Real.exp (-1)) ^ s := pow_le_pow_left₀ (by positivity) hratio s
        _ = Real.exp (-(s : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ 1 / (C₂ * (kStar : ℝ) ^ 2) := hexp_s_le
    exact hsub_abs.trans (hmark.trans ((div_le_div_of_nonneg_right hint
      (pow_nonneg hr_pos.le s)).trans hpow_le))
  · -- (5.3): centered large primes
    let f : ℕ → ℝ := fun n ↦ ∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
      ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)
    have hsub_abs : (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤ f n} ≤
        (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤ |f n|} :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ hn ↦ hn.trans (le_abs_self _)))
    have hmark := sieveMeasure_real_ge_le_integral_abs_pow_div (σ := σ) (x := x) (A := A) hr_pos
      (s := 2 * s) f
    have hint := hm_large s hs_ge3 hs_le_A
    have hD₂_C₁ : D₂ * A ≤ C₁ / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]
      exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
        (Real.exp_pos 1).le).trans hC₁_e
    have hratio : D₂ * A * Real.log (kStar : ℝ) / (C₁ * Real.log (kStar : ℝ)) ≤ Real.exp (-1) := by
      calc D₂ * A * Real.log (kStar : ℝ) / (C₁ * Real.log (kStar : ℝ))
          = D₂ * A / C₁ := by field_simp [hlogk_pos.ne']
        _ ≤ (C₁ / Real.exp 1) / C₁ := div_le_div_of_nonneg_right hD₂_C₁ hC₁_pos.le
        _ = Real.exp (-1) := by rw [Real.exp_neg]; field_simp [hC₁_pos.ne']
    have hpow_le : (D₂ * A * Real.log (kStar : ℝ)) ^ (2 * s) /
          (C₁ * Real.log (kStar : ℝ)) ^ (2 * s) ≤ 1 / (C₂ * (kStar : ℝ) ^ 2) := by
      rw [← div_pow]
      calc (D₂ * A * Real.log (kStar : ℝ) / (C₁ * Real.log (kStar : ℝ))) ^ (2 * s)
          ≤ (Real.exp (-1)) ^ (2 * s) := pow_le_pow_left₀ (by positivity) hratio (2 * s)
        _ = Real.exp (-((2 * s : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (-(s : ℝ)) := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ ≤ 1 / (C₂ * (kStar : ℝ) ^ 2) := hexp_s_le
    exact hsub_abs.trans (hmark.trans ((div_le_div_of_nonneg_right hint
      (pow_nonneg hr_pos.le (2 * s))).trans hpow_le))
  · -- (5.4): medium/large prime powers
    let f : ℕ → ℝ := fun n ↦ ∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
      ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0
    have hsub_abs : (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤ f n} ≤
        (sieveMeasure σ x A).real {n : ℕ | C₁ * Real.log kStar ≤ |f n|} :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ hn ↦ hn.trans (le_abs_self _)))
    have hmark := sieveMeasure_real_ge_le_integral_abs_pow_div (σ := σ) (x := x) (A := A) hr_pos
      (s := s) f
    have hint := hm_pow s hs_ge3 hs_le_A
    have hD₃_C₁ : D₃ * A ≤ C₁ / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]
      exact (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_pos 1).le).trans hC₁_e
    have hratio : D₃ * (s : ℝ) / (C₁ * Real.log (kStar : ℝ)) ≤ Real.exp (-1) := by
      calc D₃ * (s : ℝ) / (C₁ * Real.log (kStar : ℝ))
          ≤ D₃ * (A * Real.log (kStar : ℝ)) / (C₁ * Real.log (kStar : ℝ)) := by gcongr
        _ = D₃ * A / C₁ := by field_simp [hlogk_pos.ne']
        _ ≤ (C₁ / Real.exp 1) / C₁ := div_le_div_of_nonneg_right hD₃_C₁ hC₁_pos.le
        _ = Real.exp (-1) := by rw [Real.exp_neg]; field_simp [hC₁_pos.ne']
    have hpow_le : (D₃ * (s : ℝ)) ^ s / (C₁ * Real.log (kStar : ℝ)) ^ s ≤
        1 / (C₂ * (kStar : ℝ) ^ 2) := by
      rw [← div_pow]
      calc (D₃ * (s : ℝ) / (C₁ * Real.log (kStar : ℝ))) ^ s
          ≤ (Real.exp (-1)) ^ s := pow_le_pow_left₀ (by positivity) hratio s
        _ = Real.exp (-(s : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ 1 / (C₂ * (kStar : ℝ) ^ 2) := hexp_s_le
    exact hsub_abs.trans (hmark.trans ((div_le_div_of_nonneg_right hint
      (pow_nonneg hr_pos.le s)).trans hpow_le))
  · -- (5.5): tiny prime excess valuation
    exact tiny_valuation_large_deviation_le hx1 hk2 hkPlus hC₁_46 hm_tiny

end LargeDeviations

/-! ### 4. Prime-Power Product Factorization Helpers -/

section PrimePowerHelpers

/-- Factorization of a product `∏ q ∈ S, q ^ e q` over a `Finset` of primes `S`. -/
lemma prod_finset_pow_factorization {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ t, q ^ e q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (ht q hq).ne_zero
    rw [Finset.prod_insert hat, Nat.factorization_mul (pow_ne_zero _ ha.ne_zero) hprod_ne,
      Finsupp.coe_add, Pi.add_apply, ha.factorization_pow, Finsupp.single_apply, ih ht]
    by_cases hpa : p = a
    · subst hpa
      simp [hat]
    · simp [Finset.mem_insert, hpa, Ne.symm hpa]

/-- Total prime factor count `Ω` of a product `∏ p ∈ S, p ^ e p` over distinct primes `S`. -/
lemma prod_finset_pow_cardFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) :
    ArithmeticFunction.cardFactors (∏ p ∈ S, p ^ e p) = ∑ p ∈ S, e p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ t, q ^ e q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (ht q hq).ne_zero
    rw [Finset.prod_insert hat,
      ArithmeticFunction.cardFactors_mul (pow_ne_zero _ ha.ne_zero) hprod_ne,
      ArithmeticFunction.cardFactors_apply_prime_pow ha, ih ht, Finset.sum_insert hat]

end PrimePowerHelpers

end Papers.arxiv_2604_15042
