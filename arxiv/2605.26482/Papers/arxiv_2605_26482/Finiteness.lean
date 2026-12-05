module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2605_26482.Defs
public import Papers.arxiv_2605_26482.FinitenessSetup
public import Papers.arxiv_2605_26482.FinitenessThreshold
public import Papers.arxiv_2605_26482.PrimePower
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Finiteness of connected components for real characters and `r > 1`

This module completes the proof of finiteness of connected components for real Dirichlet
characters and `r > 1` in Sophie Zhu's paper *Connected components of the ranges of twisted
divisor functions on number fields*, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_26482.closure_coprimeFromIdeals_pred`: inductive decomposition of
  `\overline{\sigma_{r,K,\chi}(\mathcal{N}_{j-1})}` from
  `\overline{\sigma_{r,K,\chi}(\mathcal{N}_j)}`.
* `Papers.arxiv_2605_26482.exists_least_primePowerSum_ratio_le`,
  `Papers.arxiv_2605_26482.biUnion_primePower_Icc_of_chi_re_eq_one`, and
  `Papers.arxiv_2605_26482.enatCard_connectedComponents_biUnion_primePower_Icc_of_chi_re_eq_one`:
  separated decomposition into `a₀ + 1` closed intervals and exact connected-component count when
  `\chi(N(\mathfrak{p}_j)) = 1`.
* `Papers.arxiv_2605_26482.biUnion_primePower_Icc`: finite closed-interval decomposition for
  all `a \in \mathbb{Z}_{\ge 0} \cup \{\infty\}`.
* `Papers.arxiv_2605_26482.connectedComponentCount_lt_top_of_isRealCharacter`: finiteness of
  `C_{r,K,\chi}` for every `r > 1`, number field `K`, and real Dirichlet character `χ`.

## Source correspondence

* Section 2 (`arXiv:2605.26482`, Lemmas 2.6–2.7 and Theorem 1.2; cf. `[S17, Lemmas 2.4–2.5]`):
  `closure_coprimeFromIdeals_pred`, `biUnion_primePower_Icc`,
  `enatCard_connectedComponents_biUnion_primePower_Icc_of_chi_re_eq_one`, and
  `connectedComponentCount_lt_top_of_isRealCharacter`.
-/

@[expose] public section

open Filter Topology IsDedekindDomain
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Lemma 2.6 (`closure_coprimeFromIdeals_pred`) -/

private theorem isCoprime_primeIdealPow_of_coprimeFromIdeals {K : Type*} [Field K] [NumberField K]
    {j : ℕ+} {J : (Ideal (𝓞 K))⁰} (hJ : J ∈ coprimeFromIdeals K j) (a : ℕ) :
    IsCoprime (((primeOrder K j).primeIdealPow a : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
      (J : Ideal (𝓞 K)) := by
  rw [HeightOneSpectrum.coe_primeIdealPow, Ideal.isCoprime_iff_sup_eq]
  have hndvd : ¬ (primeOrder K j).asIdeal ∣ (J : Ideal (𝓞 K)) := fun hd ↦
    (mem_coprimeFromIdeals_iff.mp hJ) j le_rfl hd
  have hsup : (primeOrder K j).asIdeal ⊔ (J : Ideal (𝓞 K)) = ⊤ := by
    by_contra hne
    exact hndvd (Ideal.dvd_iff_le.mpr ((primeOrder K j).isMaximal.eq_of_le hne le_sup_left ▸
      le_sup_right))
  exact (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow_left.sup_eq

private theorem primeIdealPow_mul_coprimePred {K : Type*} [Field K] [NumberField K]
    {j : ℕ+} {J : (Ideal (𝓞 K))⁰} (hJ : J ∈ coprimeFromIdeals K j) (a : ℕ) :
    (primeOrder K j).primeIdealPow a * J ∈ coprimeFromIdeals K ((j : ℕ) - 1) := by
  rw [mem_coprimeFromIdeals_iff]
  intro i hi hdvd
  rw [Submonoid.coe_mul, HeightOneSpectrum.coe_primeIdealPow] at hdvd
  rcases (primeOrder K i).prime.dvd_mul.mp hdvd with hpow | hJ'
  · have hle := Ideal.dvd_iff_le.mp ((primeOrder K i).prime.dvd_of_dvd_pow hpow)
    have heq := (primeOrder K).injective (HeightOneSpectrum.asIdeal_injective
      ((primeOrder K j).isMaximal.eq_of_le (primeOrder K i).isPrime.ne_top hle).symm)
    subst heq
    have hi_pos : 0 < (i : ℕ) := i.2
    omega
  · exact (mem_coprimeFromIdeals_iff.mp hJ) i (by omega) hJ'

private theorem exists_strictMono_subseq_ge (a : ℕ → ℕ) (hbdd : ¬ BddAbove (Set.range a)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ n : ℕ, n ≤ a (sub n) := by
  classical
  have hstep : ∀ m n : ℕ, ∃ i, m < i ∧ n ≤ a i := by
    intro m n
    by_contra hnot
    push Not at hnot
    let M := Finset.sup (Finset.range (m + 1)) a
    refine hbdd ⟨max M n, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ≤ m
    · exact le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
        (le_max_left _ _)
    · exact le_trans (hnot i (not_le.mp hi)).le (le_max_right _ _)
  let sub : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 0)) fun n prev ↦ Classical.choose (hstep prev (n + 1))
  refine ⟨sub, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hstep (sub n) (n + 1))).1,
    fun n ↦ ?_⟩
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact (Classical.choose_spec (hstep (sub n) (n + 1))).2

/-- For `1 < r`, real `χ : DirichletCharacter ℂ m`, and `j : ℕ+`, the closure of
`idealDivisorSumReal r K χ '' coprimeFromIdeals K ((j : ℕ) - 1)` is the union of translates
`primePowerValue r K χ (primeOrder K j) a * ·` of the closure for `coprimeFromIdeals K j`. -/
theorem closure_coprimeFromIdeals_pred {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (j : ℕ+) :
    closure (idealDivisorSumReal r K χ '' coprimeFromIdeals K ((j : ℕ) - 1)) =
      ⋃ a : ℕ∞, (fun y ↦ primePowerValue r K χ (primeOrder K j) a * y) ''
        closure (idealDivisorSumReal r K χ '' coprimeFromIdeals K j) := by
  classical
  have hr0 := zero_lt_one.trans hr
  refine subset_antisymm ?_ ?_
  · intro x hx
    rw [Metric.mem_closure_iff] at hx
    have hseq : ∀ i : ℕ, ∃ I ∈ coprimeFromIdeals K ((j : ℕ) - 1),
        dist (idealDivisorSumReal r K χ I) x < 1 / ((i : ℝ) + 1) := fun i ↦ by
      obtain ⟨y, ⟨I, hI, rfl⟩, hy⟩ := hx (1 / ((i : ℝ) + 1)) (by positivity)
      exact ⟨I, hI, dist_comm x _ ▸ hy⟩
    choose I hI_mem hI_dist using hseq
    have hI_lim : Tendsto (fun i : ℕ ↦ idealDivisorSumReal r K χ (I i)) atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun i ↦ (hI_dist i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hsplit : ∀ i : ℕ, ∃ a : ℕ, ∃ J ∈ coprimeFromIdeals K j,
        I i = (primeOrder K j).primeIdealPow a * J ∧
          idealDivisorSumReal r K χ (I i) =
            primePowerSum r K χ (primeOrder K j) a * idealDivisorSumReal r K χ J := by
      intro i
      obtain ⟨a, J, hJ, hIeq⟩ := exists_primeIdealPow_mul_coprimeFromIdeals j (hI_mem i)
      refine ⟨a, J, hJ, hIeq, ?_⟩
      rw [hIeq, idealDivisorSumReal_mul_of_isCoprime r K χ hχ
        (isCoprime_primeIdealPow_of_coprimeFromIdeals hJ a), idealDivisorSumReal_primeIdealPow]
    choose a J hJ_mem _ hJ_eq using hsplit
    by_cases hbdd : BddAbove (Set.range a)
    · obtain ⟨M, hM⟩ := hbdd
      let f : ℕ → Fin (M + 1) := fun i ↦ ⟨a i, Nat.lt_succ_of_le (hM (Set.mem_range_self i))⟩
      obtain ⟨a₀, ha₀_inf⟩ := Finite.exists_infinite_fiber f
      let S : Set ℕ := {i : ℕ | a i = a₀.1}
      have hS_inf : S.Infinite := by
        intro hfin
        have hsub : f ⁻¹' {a₀} ⊆ S := fun i hi ↦ by simpa [S, f] using congrArg Fin.val hi
        exact (Set.infinite_coe_iff.mp ha₀_inf) (hfin.subset hsub)
      let sub : ℕ → ℕ := Nat.nth (· ∈ S)
      have hsub_mono : StrictMono sub := Nat.nth_strictMono hS_inf
      have hsub_mem : ∀ n : ℕ, a (sub n) = a₀.1 := fun n ↦
        Nat.nth_mem_of_infinite hS_inf n
      have hc_pos : 0 < primePowerSum r K χ (primeOrder K j) a₀.1 :=
        primePowerSum_pos hr0 K hχ _ _
      have hJ_lim : Tendsto (fun n : ℕ ↦ idealDivisorSumReal r K χ (J (sub n))) atTop
          (𝓝 ((primePowerSum r K χ (primeOrder K j) a₀.1)⁻¹ * x)) := by
        have hI_sub := hI_lim.comp hsub_mono.tendsto_atTop
        have heq_sub : (fun n : ℕ ↦ idealDivisorSumReal r K χ (J (sub n))) =
            fun n : ℕ ↦ (primePowerSum r K χ (primeOrder K j) a₀.1)⁻¹ *
              idealDivisorSumReal r K χ (I (sub n)) := by
          ext n
          rw [hJ_eq (sub n), hsub_mem n, inv_mul_cancel_left₀ hc_pos.ne']
        rw [heq_sub]
        exact (tendsto_const_nhds (x := (primePowerSum r K χ (primeOrder K j) a₀.1)⁻¹)).mul hI_sub
      have hy_cl : (primePowerSum r K χ (primeOrder K j) a₀.1)⁻¹ * x ∈
          closure (idealDivisorSumReal r K χ '' coprimeFromIdeals K j) :=
        mem_closure_of_tendsto hJ_lim
          (Eventually.of_forall fun n ↦ ⟨J (sub n), hJ_mem (sub n), rfl⟩)
      refine Set.mem_iUnion.mpr ⟨(a₀.1 : ℕ∞), _, hy_cl, ?_⟩
      dsimp only
      rw [primePowerValue_coe, mul_inv_cancel_left₀ hc_pos.ne']
    · obtain ⟨sub, hsub_mono, hsub_ge⟩ := exists_strictMono_subseq_ge a hbdd
      have ha_lim : Tendsto (fun n ↦ a (sub n)) atTop atTop :=
        tendsto_atTop_mono hsub_ge tendsto_id
      have hL_pos := primePowerLimit_pos hr0 K hχ (primeOrder K j)
      have hs_lim : Tendsto (fun n ↦ primePowerSum r K χ (primeOrder K j) (a (sub n))) atTop
          (𝓝 (primePowerLimit r K χ (primeOrder K j))) :=
        (tendsto_primePowerSum_atTop hr0 K hχ (primeOrder K j)).comp ha_lim
      have hI_sub := hI_lim.comp hsub_mono.tendsto_atTop
      have hJ_lim : Tendsto (fun n ↦ idealDivisorSumReal r K χ (J (sub n))) atTop
          (𝓝 ((primePowerLimit r K χ (primeOrder K j))⁻¹ * x)) := by
        have hdiv : Tendsto (fun n : ℕ ↦ idealDivisorSumReal r K χ (J (sub n))) atTop
            (𝓝 (x / primePowerLimit r K χ (primeOrder K j))) :=
          (hI_sub.div hs_lim hL_pos.ne').congr fun n ↦ by
            dsimp only [Pi.div_apply, Function.comp_apply]
            rw [hJ_eq (sub n), mul_div_cancel_left₀ _ (primePowerSum_pos hr0 K hχ _ _).ne']
        rwa [div_eq_inv_mul] at hdiv
      have hy_cl : (primePowerLimit r K χ (primeOrder K j))⁻¹ * x ∈
          closure (idealDivisorSumReal r K χ '' coprimeFromIdeals K j) :=
        mem_closure_of_tendsto hJ_lim
          (Eventually.of_forall fun n ↦ ⟨J (sub n), hJ_mem (sub n), rfl⟩)
      refine Set.mem_iUnion.mpr ⟨⊤, _, hy_cl, ?_⟩
      dsimp only
      rw [primePowerValue_top, mul_inv_cancel_left₀ hL_pos.ne']
  · refine Set.iUnion_subset fun a ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_ne a ⊤ with rfl | ha_ne
    · rw [primePowerValue_top, Metric.mem_closure_iff]
      intro ε hε
      have hL_lim := tendsto_primePowerSum_atTop hr0 K hχ (primeOrder K j)
      obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp hL_lim (ε / (2 * (|y| + 1))) (by positivity)
      have hA_dist := hA A le_rfl
      have hsA_pos := primePowerSum_pos hr0 K hχ (primeOrder K j) A
      obtain ⟨z, ⟨J, hJ, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hy
        (ε / (2 * primePowerSum r K χ (primeOrder K j) A)) (by positivity)
      refine ⟨idealDivisorSumReal r K χ ((primeOrder K j).primeIdealPow A * J),
        ⟨_, primeIdealPow_mul_coprimePred hJ A, rfl⟩, ?_⟩
      rw [idealDivisorSumReal_mul_of_isCoprime r K χ hχ
        (isCoprime_primeIdealPow_of_coprimeFromIdeals hJ A), idealDivisorSumReal_primeIdealPow]
      have h1 : |primePowerLimit r K χ (primeOrder K j) * y -
          primePowerSum r K χ (primeOrder K j) A * y| < ε / 2 := by
        rw [Real.dist_eq] at hA_dist
        rw [← sub_mul, abs_mul]
        calc |primePowerLimit r K χ (primeOrder K j) - primePowerSum r K χ (primeOrder K j) A| * |y|
            ≤ |primePowerSum r K χ (primeOrder K j) A -
                primePowerLimit r K χ (primeOrder K j)| * (|y| + 1) := by
              rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
          _ < (ε / (2 * (|y| + 1))) * (|y| + 1) := by gcongr
          _ = ε / 2 := by
              have hne : |y| + 1 ≠ 0 := by positivity
              field_simp [hne]
      have h2 : |primePowerSum r K χ (primeOrder K j) A * y -
          primePowerSum r K χ (primeOrder K j) A * idealDivisorSumReal r K χ J| < ε / 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos hsA_pos]
        rw [Real.dist_eq] at hz
        calc primePowerSum r K χ (primeOrder K j) A * |y - idealDivisorSumReal r K χ J|
            < primePowerSum r K χ (primeOrder K j) A *
                (ε / (2 * primePowerSum r K χ (primeOrder K j) A)) :=
              mul_lt_mul_of_pos_left hz hsA_pos
          _ = ε / 2 := by field_simp [hsA_pos.ne']
      rw [Real.dist_eq]
      exact (abs_sub_le _ (primePowerSum r K χ (primeOrder K j) A * y) _).trans_lt (by linarith)
    · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha_ne
      rw [primePowerValue_coe]
      have hcont : Continuous fun z : ℝ ↦ primePowerSum r K χ (primeOrder K j) n * z :=
        continuous_const.mul continuous_id
      have himg : (fun z ↦ primePowerSum r K χ (primeOrder K j) n * z) ''
          closure (idealDivisorSumReal r K χ '' coprimeFromIdeals K j) ⊆
          closure ((fun z ↦ primePowerSum r K χ (primeOrder K j) n * z) ''
            (idealDivisorSumReal r K χ '' coprimeFromIdeals K j)) :=
        image_closure_subset_closure_image hcont
      refine closure_mono ?_ (himg ⟨y, hy, rfl⟩)
      rintro _ ⟨_, ⟨J, hJ, rfl⟩, rfl⟩
      refine ⟨(primeOrder K j).primeIdealPow n * J,
        primeIdealPow_mul_coprimePred hJ n, ?_⟩
      rw [idealDivisorSumReal_mul_of_isCoprime r K χ hχ
        (isCoprime_primeIdealPow_of_coprimeFromIdeals hJ n), idealDivisorSumReal_primeIdealPow]

/-! ### Lemma 2.7 (`biUnion_primePower_Icc`) and Theorem 1.2 -/

private theorem image_mul_Icc_of_pos {v α β : ℝ} (hv : 0 < v) :
    (fun y ↦ v * y) '' Set.Icc α β = Set.Icc (v * α) (v * β) := by
  ext x
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left hy1 hv.le, mul_le_mul_of_nonneg_left hy2 hv.le⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨x / v, ⟨(le_div_iff₀ hv).mpr (by linarith), (div_le_iff₀ hv).mpr (by linarith)⟩,
      mul_div_cancel₀ x hv.ne'⟩

/-- For `1 < r`, real `χ`, `(χ (N(𝔭_j))).re = 1`, and `0 < α < β`, there exists a least `a₀ : ℕ`
such that the consecutive prime-power ratio `s(a₀ + 1) / s(a₀)` is at most `β / α`. -/
theorem exists_least_primePowerSum_ratio_le {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (j : ℕ+)
    (_h1 : (χ (Ideal.absNorm (primeOrder K j).asIdeal)).re = 1)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ a₀ : ℕ, IsLeast {a : ℕ |
      primePowerSum r K χ (primeOrder K j) (a + 1) /
        primePowerSum r K χ (primeOrder K j) a ≤ β / α} a₀ := by
  have hr0 := zero_lt_one.trans hr
  let p := primeOrder K j
  have hlim := tendsto_primePowerSum_atTop hr0 K hχ p
  have hL_pos := primePowerLimit_pos hr0 K hχ p
  have hratio : Tendsto (fun a : ℕ ↦ primePowerSum r K χ p (a + 1) / primePowerSum r K χ p a)
      atTop (𝓝 1) := by
    have hdiv := (hlim.comp (tendsto_add_atTop_nat 1)).div hlim hL_pos.ne'
    rw [div_self hL_pos.ne'] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hratio.eventually_lt_const ((one_lt_div hα).mpr hαβ))
  have hex : ∃ a : ℕ, primePowerSum r K χ p (a + 1) / primePowerSum r K χ p a ≤ β / α :=
    ⟨A, (hA A le_rfl).le⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun b hb ↦ Nat.find_min' hex hb⟩

/-- For `1 < r`, real `χ`, `(χ (N(𝔭_j))).re = 1`, `0 < α < β`, and least threshold `a₀ : ℕ`,
the union of `primePowerValue r K χ (primeOrder K j) c * ·` on `[α, β]` splits into `a₀ + 1`
pairwise separated nonempty closed bounded intervals. -/
theorem biUnion_primePower_Icc_of_chi_re_eq_one {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (j : ℕ+)
    (h1 : (χ (Ideal.absNorm (primeOrder K j).asIdeal)).re = 1)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {a₀ : ℕ}
    (ha₀ : IsLeast {a : ℕ |
      primePowerSum r K χ (primeOrder K j) (a + 1) /
        primePowerSum r K χ (primeOrder K j) a ≤ β / α} a₀) :
    let p := primeOrder K j
    let A : Fin (a₀ + 1) → ℝ := fun k ↦ primePowerSum r K χ p k.1 * α
    let B : Fin (a₀ + 1) → ℝ := fun k ↦
      if k.1 = a₀ then primePowerLimit r K χ p * β else primePowerSum r K χ p k.1 * β
    (∀ k, 0 < A k ∧ A k < B k) ∧
      (∀ i k : Fin (a₀ + 1), i < k → B i < A k) ∧
      (⋃ c : ℕ∞, (fun y ↦ primePowerValue r K χ p c * y) '' Set.Icc α β) =
        ⋃ k : Fin (a₀ + 1), Set.Icc (A k) (B k) := by
  have hr0 := zero_lt_one.trans hr
  let p := primeOrder K j
  let s := primePowerSum r K χ p
  let L := primePowerLimit r K χ p
  let A : Fin (a₀ + 1) → ℝ := fun k ↦ s k.1 * α
  let B : Fin (a₀ + 1) → ℝ := fun k ↦ if k.1 = a₀ then L * β else s k.1 * β
  have hs_mono := primePowerSum_strictMono_of_chi_re_eq_one hr0 K hχ h1
  have hs_pos : ∀ a, 0 < s a := fun a ↦ primePowerSum_pos hr0 K hχ p a
  have hL_pos := primePowerLimit_pos hr0 K hχ p
  have hs_lt_L : ∀ a, s a < L := fun a ↦
    primePowerSum_lt_primePowerLimit_of_chi_re_eq_one hr0 K hχ h1 a
  have hratio_anti := primePowerSum_ratio_strictAnti_of_chi_re_eq_one hr0 K hχ h1
  refine ⟨fun k ↦ ?_, fun i k hik ↦ ?_, ?_⟩
  · refine ⟨mul_pos (hs_pos k.1) hα, ?_⟩
    dsimp only [B, A]
    split_ifs
    · exact mul_lt_mul' (hs_lt_L k.1).le hαβ hα.le hL_pos
    · exact mul_lt_mul_of_pos_left hαβ (hs_pos k.1)
  · have hi_lt : i.1 < a₀ := by omega
    have hi1_le : i.1 + 1 ≤ k.1 := hik
    dsimp only [B, A]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_lt.ne]
    have hnot : ¬ s (i.1 + 1) / s i.1 ≤ β / α := fun hmem ↦ (ha₀.2 hmem).not_gt hi_lt
    have hlt_ratio : s i.1 * β < s (i.1 + 1) * α := by
      have := (div_lt_div_iff₀ hα (hs_pos i.1)).mp (not_le.mp hnot)
      linarith
    exact hlt_ratio.trans_le (mul_le_mul_of_nonneg_right (hs_mono.monotone hi1_le) hα.le)
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc⟩
      rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p c), Set.mem_Icc] at hc
      rcases eq_or_ne c ⊤ with rfl | hc_ne
      · rw [primePowerValue_top] at hc
        refine ⟨⟨a₀, Nat.lt_succ_self _⟩, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩
        · exact (mul_le_mul_of_nonneg_right (hs_lt_L a₀).le hα.le).trans hc.1
        · dsimp only [B]; simp only [↓reduceIte]; exact hc.2
      · obtain ⟨a, rfl⟩ := ENat.ne_top_iff_exists.mp hc_ne
        rw [primePowerValue_coe] at hc
        by_cases ha : a < a₀
        · refine ⟨⟨a, Nat.lt_succ_of_lt ha⟩, Set.mem_Icc.mpr ⟨hc.1, ?_⟩⟩
          dsimp only [B]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha.ne]; exact hc.2
        · refine ⟨⟨a₀, Nat.lt_succ_self _⟩, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · exact (mul_le_mul_of_nonneg_right (hs_mono.monotone (not_lt.mp ha)) hα.le).trans hc.1
          · dsimp only [B]; simp only [↓reduceIte]
            exact hc.2.trans (mul_le_mul_of_nonneg_right (hs_lt_L a).le (hα.trans hαβ).le)
    · rintro ⟨k, hk⟩
      rw [Set.mem_Icc] at hk
      by_cases hk_lt : k.1 < a₀
      · change s k.1 * α ≤ x ∧ x ≤ (if k.1 = a₀ then L * β else s k.1 * β) at hk
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_lt.ne] at hk
        refine ⟨(k.1 : ℕ∞), ?_⟩
        rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p (k.1 : ℕ∞)),
          primePowerValue_coe]
        exact hk
      · have hk_eq : k.1 = a₀ := by omega
        change s k.1 * α ≤ x ∧ x ≤ (if k.1 = a₀ then L * β else s k.1 * β) at hk
        rw [hk_eq] at hk; simp only [↓reduceIte] at hk
        by_cases hxL : L * α ≤ x
        · refine ⟨⊤, ?_⟩
          rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p ⊤), primePowerValue_top]
          exact ⟨hxL, hk.2⟩
        · have hx_lt : x < L * α := not_le.mp hxL
          have hlim_α : Tendsto (fun a : ℕ ↦ s a * α) atTop (𝓝 (L * α)) :=
            (tendsto_primePowerSum_atTop hr0 K hχ p).mul_const α
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_α (lt_mem_nhds hx_lt))
          have hex : ∃ a : ℕ, x < s a * α := ⟨N, hN N le_rfl⟩
          let a₁ := Nat.find hex
          have ha₁_gt : a₀ < a₁ := by
            by_contra hle
            have hs_le : s a₁ * α ≤ s a₀ * α :=
              mul_le_mul_of_nonneg_right (hs_mono.monotone (not_lt.mp hle)) hα.le
            exact (Nat.find_spec hex).not_ge (hs_le.trans hk.1)
          let b := a₁ - 1
          have hb_ge : a₀ ≤ b := by omega
          have hb_lt : s b * α ≤ x := by
            have hmin : ¬ (b < a₁ ∧ x < s b * α) := fun hlt ↦ Nat.find_min hex hlt.1 hlt.2
            push Not at hmin
            exact hmin (by omega)
          have hb_succ : x < s (b + 1) * α := by
            rw [show b + 1 = a₁ by omega]; exact Nat.find_spec hex
          have hratio_b : s (b + 1) / s b ≤ β / α := (hratio_anti.antitone hb_ge).trans ha₀.1
          have hmul_b : s (b + 1) * α ≤ s b * β := by
            have h1' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hs_pos b)).mp hratio_b) hα.le
            calc s (b + 1) * α ≤ (β / α * s b) * α := h1'
              _ = s b * β := by field_simp [hα.ne']
          refine ⟨(b : ℕ∞), ?_⟩
          rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p (b : ℕ∞)), primePowerValue_coe]
          exact ⟨hb_lt, hb_succ.le.trans hmul_b⟩

/-- For `1 < r`, real `χ`, `(χ (N(𝔭_j))).re = 1`, `0 < α < β`, and least threshold `a₀ : ℕ`,
the union of `primePowerValue r K χ (primeOrder K j) c * ·` on `[α, β]` has exactly `a₀ + 1`
connected components. -/
theorem enatCard_connectedComponents_biUnion_primePower_Icc_of_chi_re_eq_one
    {r : ℝ} (hr : 1 < r) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ) (j : ℕ+)
    (h1 : (χ (Ideal.absNorm (primeOrder K j).asIdeal)).re = 1)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {a₀ : ℕ}
    (ha₀ : IsLeast {a : ℕ |
      primePowerSum r K χ (primeOrder K j) (a + 1) /
        primePowerSum r K χ (primeOrder K j) a ≤ β / α} a₀) :
    ENat.card (ConnectedComponents (⋃ c : ℕ∞,
      (fun y ↦ primePowerValue r K χ (primeOrder K j) c * y) '' Set.Icc α β)) = a₀ + 1 := by
  obtain ⟨hpos, hsep, heq⟩ := biUnion_primePower_Icc_of_chi_re_eq_one hr K hχ j h1 hα hαβ ha₀
  rw [heq]
  exact enatCard_connectedComponents_eq_of_separated_intervals _ _ (fun k ↦ (hpos k).2.le) hsep

/-- For `1 < r`, real `χ : DirichletCharacter ℂ m`, `j : ℕ+`, and `0 < α < β`, the union of
`primePowerValue r K χ (primeOrder K j) c * ·` over `c : ℕ∞` applied to `[α, β]` is a finite
union of nonempty closed bounded intervals. -/
theorem biUnion_primePower_Icc {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (j : ℕ+) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 < a i ∧ a i < b i) ∧
      (⋃ c : ℕ∞, (fun y ↦ primePowerValue r K χ (primeOrder K j) c * y) '' Set.Icc α β) =
        ⋃ i : Fin n, Set.Icc (a i) (b i) := by
  have hr0 := zero_lt_one.trans hr
  let p := primeOrder K j
  rcases hχ.re_mem (Ideal.absNorm p.asIdeal) with hm1 | h0 | h1
  · let s := primePowerSum r K χ p
    let L := primePowerLimit r K χ p
    have hs_pos : ∀ a, 0 < s a := fun a ↦ primePowerSum_pos hr0 K hχ p a
    have hL_pos := primePowerLimit_pos hr0 K hχ p
    have hlim : Tendsto s atTop (𝓝 L) := tendsto_primePowerSum_atTop hr0 K hχ p
    have hlo_lt : L * α / β < L := (div_lt_iff₀ (hα.trans hαβ)).mpr
      (mul_lt_mul_of_pos_left hαβ hL_pos)
    have hhi_gt : L < L * β / α := (lt_div_iff₀ hα).mpr
      (mul_lt_mul_of_pos_left hαβ hL_pos)
    obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (hlim (lt_mem_nhds hlo_lt))
    obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp (hlim.eventually_lt_const hhi_gt)
    let K₀ := max A₁ A₂
    let x : ℝ := (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)
    have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
    have hx1 : x < 1 := absNorm_primeOrder_rpow_lt_one K hr0 j
    have hs_even : ∀ k : ℕ, s (2 * k) = (1 + x ^ (2 * k + 1)) / (1 + x) := fun k ↦ by
      dsimp only [s]
      rw [primePowerSum_eq_geom_closed hr0 K hχ p, hm1, neg_one_mul, sub_neg_eq_add,
        Odd.neg_pow ⟨k, rfl⟩, sub_neg_eq_add]
    have hs_odd : ∀ k : ℕ, s (2 * k + 1) = (1 - x ^ (2 * k + 2)) / (1 + x) := fun k ↦ by
      dsimp only [s]
      rw [primePowerSum_eq_geom_closed hr0 K hχ p, hm1, neg_one_mul, sub_neg_eq_add,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Even.neg_pow ⟨k + 1, by omega⟩]
    have hs_range : ∀ a : ℕ, 2 * K₀ ≤ a → s (2 * K₀ + 1) ≤ s a ∧ s a ≤ s (2 * K₀) := by
      intro a ha
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_ge : K₀ ≤ k := by omega
        rw [hk, ← two_mul, hs_even k, hs_even K₀, hs_odd K₀]
        have hpow_le : x ^ (2 * k + 1) ≤ x ^ (2 * K₀ + 1) :=
          pow_le_pow_of_le_one hx0.le hx1.le (by omega)
        have hpow_nn : 0 ≤ x ^ (2 * k + 1) := by positivity
        have hpow_nn2 : 0 ≤ x ^ (2 * K₀ + 2) := by positivity
        exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
          div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
      · have hk_ge : K₀ ≤ k := by omega
        rw [hk, hs_odd k, hs_even K₀, hs_odd K₀]
        have hpow_le : x ^ (2 * k + 2) ≤ x ^ (2 * K₀ + 2) :=
          pow_le_pow_of_le_one hx0.le hx1.le (by omega)
        have hpow_nn : 0 ≤ x ^ (2 * k + 2) := by positivity
        have hpow_nn1 : 0 ≤ x ^ (2 * K₀ + 1) := by positivity
        exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
          div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
    have hL_eq : L = 1 / (1 + x) := by
      dsimp only [L]; rw [primePowerLimit_def, hm1, neg_one_mul, sub_neg_eq_add, one_div]
    have hL_range : s (2 * K₀ + 1) ≤ L ∧ L ≤ s (2 * K₀) := by
      rw [hs_odd K₀, hs_even K₀, hL_eq]
      exact ⟨div_le_div_of_nonneg_right (by linarith [pow_nonneg hx0.le (2 * K₀ + 2)])
        (by positivity), div_le_div_of_nonneg_right (by linarith [pow_nonneg hx0.le (2 * K₀ + 1)])
        (by positivity)⟩
    have hoverlap1 : L * α ≤ s (2 * K₀ + 1) * β :=
      (div_le_iff₀ (hα.trans hαβ)).mp
        (hA₁ (2 * K₀ + 1) ((le_max_left A₁ A₂).trans (by omega))).le
    have hoverlap2 : s (2 * K₀) * α ≤ L * β :=
      (le_div_iff₀ hα).mp (hA₂ (2 * K₀) ((le_max_right A₁ A₂).trans (by omega))).le
    let aFun : Fin (2 * K₀ + 1) → ℝ := fun i ↦
      if i.1 = 2 * K₀ then s (2 * K₀ + 1) * α else s i.1 * α
    let bFun : Fin (2 * K₀ + 1) → ℝ := fun i ↦
      if i.1 = 2 * K₀ then s (2 * K₀) * β else s i.1 * β
    refine ⟨2 * K₀ + 1, aFun, bFun, fun i ↦ ?_, ?_⟩
    · dsimp only [aFun, bFun]
      split_ifs
      · exact ⟨mul_pos (hs_pos _) hα,
          mul_lt_mul' (hL_range.1.trans hL_range.2) hαβ hα.le (hs_pos _)⟩
      · exact ⟨mul_pos (hs_pos _) hα, mul_lt_mul_of_pos_left hαβ (hs_pos _)⟩
    · ext z
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc⟩
        rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p c), Set.mem_Icc] at hc
        rcases eq_or_ne c ⊤ with rfl | hc_ne
        · rw [primePowerValue_top] at hc
          refine ⟨⟨2 * K₀, Nat.lt_succ_self _⟩, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · dsimp only [aFun]; simp only [↓reduceIte]
            exact (mul_le_mul_of_nonneg_right hL_range.1 hα.le).trans hc.1
          · dsimp only [bFun]; simp only [↓reduceIte]
            exact hc.2.trans (mul_le_mul_of_nonneg_right hL_range.2 (hα.trans hαβ).le)
        · obtain ⟨a, rfl⟩ := ENat.ne_top_iff_exists.mp hc_ne
          rw [primePowerValue_coe] at hc
          by_cases ha : a < 2 * K₀
          · refine ⟨⟨a, Nat.lt_succ_of_lt ha⟩, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩
            · dsimp only [aFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha.ne]; exact hc.1
            · dsimp only [bFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha.ne]; exact hc.2
          · refine ⟨⟨2 * K₀, Nat.lt_succ_self _⟩, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩
            · dsimp only [aFun]; simp only [↓reduceIte]
              exact (mul_le_mul_of_nonneg_right (hs_range a (not_lt.mp ha)).1 hα.le).trans hc.1
            · dsimp only [bFun]; simp only [↓reduceIte]
              exact hc.2.trans (mul_le_mul_of_nonneg_right (hs_range a (not_lt.mp ha)).2
                (hα.trans hαβ).le)
      · rintro ⟨i, hi⟩
        rw [Set.mem_Icc] at hi
        by_cases hi_lt : i.1 < 2 * K₀
        · dsimp only [aFun, bFun] at hi
          simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hi_lt.ne] at hi
          refine ⟨(i.1 : ℕ∞), ?_⟩
          rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p (i.1 : ℕ∞)), primePowerValue_coe]
          exact hi
        · have hi_eq : i.1 = 2 * K₀ := by omega
          dsimp only [aFun, bFun] at hi
          rw [hi_eq] at hi; simp only [↓reduceIte] at hi
          by_cases hz1 : z ≤ s (2 * K₀ + 1) * β
          · refine ⟨((2 * K₀ + 1 : ℕ) : ℕ∞), ?_⟩
            rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p _), primePowerValue_coe]
            exact ⟨hi.1, hz1⟩
          · by_cases hz2 : s (2 * K₀) * α ≤ z
            · refine ⟨((2 * K₀ : ℕ) : ℕ∞), ?_⟩
              rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p _), primePowerValue_coe]
              exact ⟨hz2, hi.2⟩
            · refine ⟨⊤, ?_⟩
              rw [image_mul_Icc_of_pos (primePowerValue_pos hr0 K hχ p ⊤), primePowerValue_top]
              exact ⟨hoverlap1.trans (not_le.mp hz1).le, (not_le.mp hz2).le.trans hoverlap2⟩
  · refine ⟨1, fun _ ↦ α, fun _ ↦ β, fun _ ↦ ⟨hα, hαβ⟩, ?_⟩
    have heq1 : ∀ c : ℕ∞, primePowerValue r K χ p c = 1 := fun c ↦ by
      rcases eq_or_ne c ⊤ with rfl | hc_ne
      · rw [primePowerValue_top, primePowerLimit_of_chi_re_eq_zero _ _ h0]
      · obtain ⟨a, rfl⟩ := ENat.ne_top_iff_exists.mp hc_ne
        rw [primePowerValue_coe, primePowerSum_of_chi_re_eq_zero _ _ hχ h0]
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Icc, Fin.exists_fin_one]
    constructor
    · rintro ⟨c, y, hy, rfl⟩
      change α ≤ primePowerValue r K χ p c * y ∧ primePowerValue r K χ p c * y ≤ β
      simpa [heq1 c] using hy
    · intro hx
      exact ⟨0, x, hx, by rw [heq1 0, one_mul]⟩
  · obtain ⟨a₀, ha₀⟩ := exists_least_primePowerSum_ratio_le hr K hχ j h1 hα hαβ
    obtain ⟨hpos, _, heq⟩ := biUnion_primePower_Icc_of_chi_re_eq_one hr K hχ j h1 hα hαβ ha₀
    exact ⟨a₀ + 1, _, _, hpos, heq⟩

/-- For every `r > 1`, every number field `K`, and every real Dirichlet character `χ`, the
connected component count `connectedComponentCount (r : ℂ) K χ` is finite. -/
theorem connectedComponentCount_lt_top_of_isRealCharacter {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ}
    {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ) :
    connectedComponentCount (r : ℂ) K χ < ⊤ := by
  rw [connectedComponentCount_eq_real χ hχ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hrange : Set.range (idealDivisorSumReal r K χ) =
        ⋃ _ : Fin 1, Set.Icc (1 : ℝ) 1 := by
      ext x
      simp only [Set.mem_range, Set.mem_iUnion, Set.Icc_self, Fin.exists_fin_one,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨I, rfl⟩
        rw [idealDivisorSumReal_def]
        refine Finset.sum_eq_single_of_mem 1 (mem_divisorIdeals.mpr (one_dvd _))
          (fun J _ hJ1 ↦ ?_) |>.trans (by simp)
        have hgt : Ideal.absNorm (J : Ideal (𝓞 K)) ≠ 1 := fun heq ↦
          hJ1 (Subtype.ext (by
            simpa only [Submonoid.coe_one, Ideal.one_eq_top] using
              Ideal.absNorm_eq_one_iff.mp heq))
        have hnu : ¬ IsUnit ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ZMod 0) := by
          rw [ZMod.isUnit_iff_coprime, Nat.coprime_zero_right]
          exact hgt
        rw [χ.map_nonunit hnu, Complex.zero_re, mul_zero]
      · rintro rfl; exact ⟨1, idealDivisorSumReal_one r K χ⟩
    rw [hrange]
    have hcl : closure (⋃ _ : Fin 1, Set.Icc (1 : ℝ) 1) = ⋃ _ : Fin 1, Set.Icc (1 : ℝ) 1 := by
      simp [Set.Icc_self]
    rw [hcl]
    exact enatCard_connectedComponents_biUnion_Icc_lt_top (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
  · let j₀ := finitenessThreshold K χ r
    have hstep : ∀ d : ℕ, d ≤ (j₀ : ℕ) →
        ∃ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 < a i ∧ a i < b i) ∧
          closure (idealDivisorSumReal r K χ '' coprimeFromIdeals K ((j₀ : ℕ) - d)) =
            ⋃ i : Fin n, Set.Icc (a i) (b i) := by
      intro d
      induction d with
      | zero =>
          intro _
          rw [Nat.sub_zero]
          refine ⟨1, fun _ ↦ finitenessLowerEndpoint r K χ j₀,
            fun _ ↦ finitenessUpperEndpoint r K χ j₀, fun _ ↦ ?_, ?_⟩
          · exact ⟨finitenessLowerEndpoint_pos hr K χ j₀,
              (finitenessLowerEndpoint_le_one hr K χ j₀).trans_lt
                (one_lt_finitenessUpperEndpoint hr K hm χ j₀)⟩
          · rw [show (j₀ : ℕ) = (finitenessThreshold K χ r : ℕ) from rfl,
              closure_coprimeFromIdeals_threshold hr K hm hχ]
            ext x
            simp
      | succ d ih =>
          intro hd
          obtain ⟨n, a, b, hpos, heq⟩ := ih (Nat.le_of_succ_le hd)
          let j : ℕ+ := ⟨(j₀ : ℕ) - d, by omega⟩
          have hj_sub : (j₀ : ℕ) - d = (j : ℕ) := rfl
          have hj_pred : ((j : ℕ) - 1) = (j₀ : ℕ) - (d + 1) := rfl
          rw [hj_sub] at heq
          rw [← hj_pred, closure_coprimeFromIdeals_pred hr K hχ j, heq]
          have hinner : ∀ i : Fin n,
              ∃ (m_i : ℕ) (ai bi : Fin m_i → ℝ), (∀ k, 0 < ai k ∧ ai k < bi k) ∧
                (⋃ c : ℕ∞, (fun y ↦ primePowerValue r K χ (primeOrder K j) c * y) ''
                  Set.Icc (a i) (b i)) = ⋃ k : Fin m_i, Set.Icc (ai k) (bi k) := fun i ↦
            biUnion_primePower_Icc hr K hχ j (hpos i).1 (hpos i).2
          choose m_i ai bi hpos_i heq_i using hinner
          have hswap : (⋃ c : ℕ∞, (fun y ↦ primePowerValue r K χ (primeOrder K j) c * y) ''
                ⋃ i : Fin n, Set.Icc (a i) (b i)) =
              ⋃ i : Fin n, ⋃ k : Fin (m_i i), Set.Icc (ai i k) (bi i k) := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_image]
            constructor
            · rintro ⟨c, y, ⟨i, hy⟩, rfl⟩
              have hx : primePowerValue r K χ (primeOrder K j) c * y ∈
                  ⋃ c' : ℕ∞, (fun y' ↦ primePowerValue r K χ (primeOrder K j) c' * y') ''
                    Set.Icc (a i) (b i) :=
                Set.mem_iUnion.mpr ⟨c, y, hy, rfl⟩
              rw [heq_i i, Set.mem_iUnion] at hx
              exact ⟨i, hx⟩
            · rintro ⟨i, k, hxk⟩
              have hx : x ∈ ⋃ k' : Fin (m_i i), Set.Icc (ai i k') (bi i k') :=
                Set.mem_iUnion.mpr ⟨k, hxk⟩
              rw [← heq_i i, Set.mem_iUnion] at hx
              rcases hx with ⟨c, y, hy, rfl⟩
              exact ⟨c, y, ⟨i, hy⟩, rfl⟩
          rw [hswap]
          let N := ∑ i : Fin n, m_i i
          let e : (Σ i : Fin n, Fin (m_i i)) ≃ Fin N := finSigmaFinEquiv
          refine ⟨N, fun k ↦ ai (e.symm k).1 (e.symm k).2,
            fun k ↦ bi (e.symm k).1 (e.symm k).2, fun k ↦ hpos_i (e.symm k).1 (e.symm k).2, ?_⟩
          ext x
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨i, k, hx⟩
            refine ⟨e ⟨i, k⟩, ?_⟩
            rw [Equiv.symm_apply_apply]; exact hx
          · rintro ⟨k, hx⟩
            exact ⟨(e.symm k).1, (e.symm k).2, hx⟩
    obtain ⟨n, a, b, _, heq⟩ := hstep (j₀ : ℕ) le_rfl
    rw [Nat.sub_self, coprimeFromIdeals_zero, Set.image_univ] at heq
    rw [heq]
    exact enatCard_connectedComponents_biUnion_Icc_lt_top a b

end Papers.arxiv_2605_26482
