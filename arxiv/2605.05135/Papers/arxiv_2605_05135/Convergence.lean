module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "de la Vallée Poussin
   Means of Walsh-Fourier Expansions", arXiv:2605.05135, https://arxiv.org/abs/2605.05135.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WalshFourier.Rodin
public import Papers.arxiv_2605_05135.DeLaValleePoussin
public import Papers.arxiv_2605_05135.Divergence
public import Papers.arxiv_2605_05135.Orlicz
public import Papers.arxiv_2605_05135.WindowSeq

/-!
# Almost Everywhere Convergence of Walsh de la Vallée Poussin Means and Dichotomy

Formalization of the maximal operator `walshVPMaximal`, the pointwise domination
`\eqref{eq:maximal-dominated}` by the strong Cesàro maximal operator plus a finite initial head,
the weak-type `(1, 1)` inequality `\eqref{eq:Mlambda-weak}`, Theorem 1.1(a) on almost everywhere
convergence in `L¹([0, 1))` when `n = O(λ_n)`, and the complete Theorem 1.1 convergence/divergence
dichotomy for Ushangi Goginava, *"de la Vallée Poussin Means of Walsh-Fourier Expansions"*
(arXiv:2605.05135).

## Main declarations

* `Papers.arxiv_2605_05135.walshVPMaximal`,
  `Papers.arxiv_2605_05135.measurable_walshVPMaximal`,
  `Papers.arxiv_2605_05135.walshVPMaximal_zero_fun`,
  `Papers.arxiv_2605_05135.walshVPMaximal_sub_le`: maximal operator
  `M_λ f(x) = ⨆ n ≥ 1, |V_n^{(λ)}(f; x)|` and its basic properties.
* `Papers.arxiv_2605_05135.abs_walshVPMean_le_mul_integral`,
  `Papers.arxiv_2605_05135.walshVPMaximal_le_mul_walshStrongCesaroMaximal_add_fin`,
  `Papers.arxiv_2605_05135.mul_volume_walshVPMaximal_gt_le`: finite-head `L^∞` bound,
  pointwise domination (`\eqref{eq:maximal-dominated}`), and weak-type `(1, 1)` inequality for
  `M_λ` (`\eqref{eq:Mlambda-weak}`).
* `Papers.arxiv_2605_05135.tendsto_walshVPMean_ae_of_isBigO`: Theorem 1.1(a)
  (`\label{thm:main}` part (a)).
* `Papers.arxiv_2605_05135.walshVPMean_dichotomy`: full Theorem 1.1
  combining parts (a) and (b).
* `Papers.arxiv_2605_05135.tendsto_walshVPMean_id_ae`,
  `Papers.arxiv_2605_05135.tendsto_walshVPMean_divTwo_ae`: concrete convergence witnesses.

## Source correspondence

Corresponds to `walshVP.tex`:
* Theorem 1.1 (`\label{thm:main}`, lines 122–155): `tendsto_walshVPMean_ae_of_isBigO`,
  `walshVPMean_dichotomy`.
* Section 3, proof of Theorem 1.1(a) (`\eqref{eq:maximal-dominated}`, `\eqref{eq:Rodin}`,
  `\eqref{eq:Mlambda-weak}`, lines 407–468): `walshVPMaximal`,
  `walshVPMaximal_le_mul_walshStrongCesaroMaximal_add_fin`, `mul_volume_walshVPMaximal_gt_le`,
  `tendsto_walshVPMean_ae_of_isBigO`.

## Formalization Notes

None.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open PaperLib.Analysis.WalshFourier
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2605_05135

section MaximalOperator

/-- Maximal operator `M_λ f(x) = ⨆ n ≥ 1, ENNReal.ofReal |V_n^{(λ)}(f; x)|` associated with
a window sequence `lam`. -/
def walshVPMaximal (lam : ℕ → ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), ENNReal.ofReal |walshVPMean lam f n x|

theorem walshVPMaximal_def (lam : ℕ → ℕ) (f : ℝ → ℝ) (x : ℝ) :
    walshVPMaximal lam f x = ⨆ (n : ℕ) (_ : 1 ≤ n), ENNReal.ofReal |walshVPMean lam f n x| :=
  (rfl)

/-- Measurability of `walshVPMaximal lam f`. -/
theorem measurable_walshVPMaximal (lam : ℕ → ℕ) (f : ℝ → ℝ) :
    Measurable (walshVPMaximal lam f) :=
  Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦
    (measurable_walshVPMean lam f n).norm.ennreal_ofReal

/-- The Walsh de la Vallée Poussin maximal operator vanishes on the zero function. -/
@[simp] theorem walshVPMaximal_zero_fun (lam : ℕ → ℕ) (x : ℝ) :
    walshVPMaximal lam (fun _ ↦ 0) x = 0 := by
  simp [walshVPMaximal_def, walshVPMean_zero_fun]

/-- Subadditivity of `walshVPMaximal` for differences of `L¹([0, 1))` functions. -/
theorem walshVPMaximal_sub_le (lam : ℕ → ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (x : ℝ) :
    walshVPMaximal lam (fun y ↦ f y - g y) x ≤
      walshVPMaximal lam f x + walshVPMaximal lam g x := by
  rw [walshVPMaximal_def]
  refine iSup₂_le fun n hn ↦ ?_
  have hsub : |walshVPMean lam (fun y ↦ f y - g y) n x| ≤
      |walshVPMean lam f n x| + |walshVPMean lam g n x| := by
    rw [walshVPMean_sub lam hf hg, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  calc ENNReal.ofReal |walshVPMean lam (fun y ↦ f y - g y) n x|
      ≤ ENNReal.ofReal (|walshVPMean lam f n x| + |walshVPMean lam g n x|) :=
        ENNReal.ofReal_le_ofReal hsub
    _ ≤ ENNReal.ofReal |walshVPMean lam f n x| + ENNReal.ofReal |walshVPMean lam g n x| :=
        ENNReal.ofReal_add_le
    _ ≤ walshVPMaximal lam f x + walshVPMaximal lam g x :=
        add_le_add (le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) ↦
          ENNReal.ofReal |walshVPMean lam f n x|) n hn)
          (le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) ↦
            ENNReal.ofReal |walshVPMean lam g n x|) n hn)

/-- Pointwise bound on each individual de la Vallée Poussin mean:
`|V_n^{(λ)}(f; x)| ≤ n * ∫_{[0, 1)} |f|` for every `n : ℕ` and `x : ℝ`. -/
theorem abs_walshVPMean_le_mul_integral (lam : ℕ → ℕ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    |walshVPMean lam f n x| ≤ (n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y| := by
  rw [walshVPMean_def, abs_mul, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (lam n : ℝ) + 1))]
  have hI_nn : 0 ≤ ∫ y in Set.Ico (0 : ℝ) 1, |f y| :=
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _
  have hsum_le : |∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x| ≤
      ((Finset.Icc (n - lam n) n).card : ℝ) * ((n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|) := by
    calc |∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x|
        ≤ ∑ k ∈ Finset.Icc (n - lam n) n, |walshFunPartialSum f k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc (n - lam n) n, ((n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).2
          exact (abs_walshFunPartialSum_le f k x).trans (mul_le_mul_of_nonneg_right hkn hI_nn)
      _ = ((Finset.Icc (n - lam n) n).card : ℝ) *
            ((n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|) := by
          simp
  have hcard : (Finset.Icc (n - lam n) n).card ≤ lam n + 1 := by
    rw [Nat.card_Icc]; omega
  have hcard_le : ((Finset.Icc (n - lam n) n).card : ℝ) ≤ (lam n : ℝ) + 1 := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < (lam n : ℝ) + 1 := by positivity
  calc ((lam n : ℝ) + 1)⁻¹ * |∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x|
      ≤ ((lam n : ℝ) + 1)⁻¹ * (((Finset.Icc (n - lam n) n).card : ℝ) *
          ((n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hpos.le)
    _ ≤ ((lam n : ℝ) + 1)⁻¹ * (((lam n : ℝ) + 1) *
          ((n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (Nat.cast_nonneg _) hI_nn))
          (inv_nonneg.2 hpos.le)
    _ = (n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y| := inv_mul_cancel_left₀ hpos.ne' _

/-- Pointwise Cesàro comparison: if `1 ≤ n` and `(n : ℝ) ≤ C * ((lam n : ℝ) + 1)` with `0 < C`,
then `|V_n^{(λ)}(f; x)| ≤ C * (n⁻¹ * ∑ k ∈ Finset.Icc 1 n, |S_k(f; x)|)`. -/
theorem abs_walshVPMean_le_mul_strongCesaro {lam : ℕ → ℕ} {C : ℝ} (hC : 0 < C) {n : ℕ}
    (hn : 1 ≤ n) (hnC : (n : ℝ) ≤ C * ((lam n : ℝ) + 1)) (f : ℝ → ℝ) (x : ℝ) :
    |walshVPMean lam f n x| ≤
      C * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hlam_pos : (0 : ℝ) < (lam n : ℝ) + 1 := by positivity
  have hsum_le : ∑ k ∈ Finset.Icc (n - lam n) n, |walshFunPartialSum f k x| ≤
      ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x| := by
    have hsub : Finset.Icc (n - lam n) n ⊆ insert 0 (Finset.Icc 1 n) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_insert, Finset.mem_Icc]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hkpos, hk.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k ↦ |walshFunPartialSum f k x|) hsub fun _ _ _ ↦ abs_nonneg _
    have h0 : 0 ∉ Finset.Icc 1 n := by simp
    rwa [Finset.sum_insert h0, walshFunPartialSum_zero_index, abs_zero, zero_add] at h1
  have hinv_le : ((lam n : ℝ) + 1)⁻¹ ≤ C * (n : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hlam_pos]
    calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
      _ ≤ (C * ((lam n : ℝ) + 1)) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hnC (inv_nonneg.2 hn_pos.le)
      _ = C * (n : ℝ)⁻¹ * ((lam n : ℝ) + 1) := by ring
  calc |walshVPMean lam f n x|
      = ((lam n : ℝ) + 1)⁻¹ * |∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x| := by
        rw [walshVPMean_def, abs_mul, abs_of_pos (inv_pos.2 hlam_pos)]
    _ ≤ ((lam n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (n - lam n) n, |walshFunPartialSum f k x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hlam_pos.le)
    _ ≤ (C * (n : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x| :=
        mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hC.le (inv_nonneg.2 hn_pos.le))
    _ = C * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|) := by ring

/-- Pointwise maximal domination `\eqref{eq:maximal-dominated}`: if `(n : ℝ) ≤ C * (lam n + 1)`
for all `n ≥ n₀` (`C > 0`), then
`M_λ f(x) ≤ C * σ^* f(x) + ⨆ n ∈ Finset.Ico 1 n₀, |V_n^{(λ)}(f; x)|`. -/
theorem walshVPMaximal_le_mul_walshStrongCesaroMaximal_add_fin {lam : ℕ → ℕ} {C : ℝ} {n₀ : ℕ}
    (hC : 0 < C) (hbound : ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ C * ((lam n : ℝ) + 1))
    (f : ℝ → ℝ) (x : ℝ) :
    walshVPMaximal lam f x ≤
      ENNReal.ofReal C * walshStrongCesaroMaximal f x +
        ⨆ (n : ℕ) (_ : n ∈ Finset.Ico 1 n₀), ENNReal.ofReal |walshVPMean lam f n x| := by
  rw [walshVPMaximal_def]
  refine iSup₂_le fun n hn1 ↦ ?_
  by_cases hn_ge : n₀ ≤ n
  · have hreal := abs_walshVPMean_le_mul_strongCesaro hC hn1 (hbound n hn_ge) f x
    calc ENNReal.ofReal |walshVPMean lam f n x|
        ≤ ENNReal.ofReal (C * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal C *
            ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|) :=
          ENNReal.ofReal_mul hC.le
      _ ≤ ENNReal.ofReal C * walshStrongCesaroMaximal f x := by
          gcongr
          rw [walshStrongCesaroMaximal_def]
          exact le_iSup₂ (f := fun (m : ℕ) (_ : 1 ≤ m) ↦ ENNReal.ofReal
            ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, |walshFunPartialSum f k x|)) n hn1
      _ ≤ ENNReal.ofReal C * walshStrongCesaroMaximal f x +
            ⨆ (m : ℕ) (_ : m ∈ Finset.Ico 1 n₀), ENNReal.ofReal |walshVPMean lam f m x| :=
          le_self_add
  · have hn_mem : n ∈ Finset.Ico 1 n₀ := Finset.mem_Ico.2 ⟨hn1, not_le.1 hn_ge⟩
    exact le_add_of_le_right (le_iSup₂ (f := fun (m : ℕ) (_ : m ∈ Finset.Ico 1 n₀) ↦
      ENNReal.ofReal |walshVPMean lam f m x|) n hn_mem)

/-- Weak-type `(1, 1)` estimate (`\eqref{eq:Mlambda-weak}`) deduced from
`\eqref{eq:maximal-dominated}` and Rodin's inequality (`\eqref{eq:Rodin}`): whenever
`C > 0` and `(n : ℝ) ≤ C * (lam n + 1)` for all `n ≥ n₀`, one has
`t * |{x ∈ [0, 1) : M_λ f(x) > t}| ≤ (2048 C + 2 n₀) * ∫_{[0, 1)} |f|` for all `t > 0`. -/
theorem mul_volume_walshVPMaximal_gt_le_of_eventually_le {lam : ℕ → ℕ} {C : ℝ} {n₀ : ℕ}
    (hC : 0 < C) (hbound : ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ C * ((lam n : ℝ) + 1))
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshVPMaximal lam f x} ≤
      ENNReal.ofReal (2048 * C + 2 * (n₀ : ℝ)) * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ := by
  let I_f := ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ
  change _ ≤ ENNReal.ofReal (2048 * C + 2 * (n₀ : ℝ)) * I_f
  by_cases hfin : I_f = ∞
  · have hc_pos : 0 < 2048 * C + 2 * (n₀ : ℝ) := by positivity
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne']
    exact le_top
  · have hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
      ⟨hf_meas.aestronglyMeasurable, Ne.lt_top hfin⟩
    have hlint_eq : I_f = ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |f x|) := by
      dsimp only [I_f]; simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hf.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp [Real.norm_eq_abs]
    let finMax := fun x : ℝ ↦
      ⨆ (n : ℕ) (_ : n ∈ Finset.Ico 1 n₀), ENNReal.ofReal |walshVPMean lam f n x|
    have hfinMax_le : ∀ x : ℝ,
        finMax x ≤ ENNReal.ofReal ((n₀ : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|) :=
      fun x ↦ iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal <|
        (abs_walshVPMean_le_mul_integral lam f n x).trans <|
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.1 hn).2.le)
            (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _)
    by_cases ht_small : t ≤ 2 * (n₀ : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|
    · have hvol : volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshVPMaximal lam f x} ≤ 1 :=
        (measure_mono (fun x (hx : x ∈ {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal t < walshVPMaximal lam f x}) ↦ hx.1)).trans
          (by rw [Real.volume_Ico]; simp)
      calc ENNReal.ofReal t *
              volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshVPMaximal lam f x}
          ≤ ENNReal.ofReal t * 1 := mul_le_mul_of_nonneg_left hvol zero_le
        _ = ENNReal.ofReal t := mul_one _
        _ ≤ ENNReal.ofReal (2 * (n₀ : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y|) :=
            ENNReal.ofReal_le_ofReal ht_small
        _ = ENNReal.ofReal (2 * (n₀ : ℝ)) * I_f := by
            rw [hlint_eq, ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2048 * C + 2 * (n₀ : ℝ)) * I_f := by
            gcongr; linarith
    · push Not at ht_small
      have hsub : {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshVPMaximal lam f x} ⊆
          {x ∈ Set.Ico (0 : ℝ) 1 |
            ENNReal.ofReal (t / (2 * C)) < walshStrongCesaroMaximal f x} := by
        rintro x ⟨hxIco, hx_gt⟩
        refine ⟨hxIco, ?_⟩
        have hdom := walshVPMaximal_le_mul_walshStrongCesaroMaximal_add_fin hC hbound f x
        have hfin_lt : finMax x < ENNReal.ofReal (t / 2) :=
          (hfinMax_le x).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos ht)).2 (by linarith))
        by_contra hnot
        have hle_sc : walshStrongCesaroMaximal f x ≤ ENNReal.ofReal (t / (2 * C)) := not_lt.1 hnot
        have hle_tot : walshVPMaximal lam f x ≤ ENNReal.ofReal t := by
          calc walshVPMaximal lam f x
              ≤ ENNReal.ofReal C * walshStrongCesaroMaximal f x + finMax x := hdom
            _ ≤ ENNReal.ofReal C * ENNReal.ofReal (t / (2 * C)) + ENNReal.ofReal (t / 2) :=
                add_le_add (mul_le_mul_of_nonneg_left hle_sc zero_le) hfin_lt.le
            _ = ENNReal.ofReal t := by
                rw [← ENNReal.ofReal_mul hC.le]
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; field_simp; ring
        exact not_lt_of_ge hle_tot hx_gt
      have hrodin := mul_volume_walshStrongCesaroMaximal_gt_le
        (t := t / (2 * C)) hf_meas (div_pos ht (by positivity))
      calc ENNReal.ofReal t *
              volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshVPMaximal lam f x}
          ≤ ENNReal.ofReal (2 * C) * (ENNReal.ofReal (t / (2 * C)) *
              volume {x ∈ Set.Ico (0 : ℝ) 1 |
                ENNReal.ofReal (t / (2 * C)) < walshStrongCesaroMaximal f x}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have hmul_eq : 2 * C * (t / (2 * C)) = t := by field_simp
            rw [hmul_eq]
            exact mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
        _ ≤ ENNReal.ofReal (2 * C) * (ENNReal.ofReal 1024 * I_f) :=
            mul_le_mul_of_nonneg_left hrodin zero_le
        _ = ENNReal.ofReal (2048 * C) * I_f := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
        _ ≤ ENNReal.ofReal (2048 * C + 2 * (n₀ : ℝ)) * I_f := by
            gcongr; linarith

/-- Weak-type `(1, 1)` inequality (`\eqref{eq:Mlambda-weak}`) for the de la Vallée Poussin maximal
operator `walshVPMaximal lam` whenever `lam` is a Walsh window sequence satisfying `n = O(λ_n)`. -/
theorem mul_volume_walshVPMaximal_gt_le {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam)
    (hO : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (lam n : ℝ))) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (f : ℝ → ℝ), AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)) →
        ∀ t : ℝ, 0 < t →
          ENNReal.ofReal t *
              volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshVPMaximal lam f x} ≤
            ENNReal.ofReal K * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ := by
  obtain ⟨C, n₀, hC, _, hbound⟩ := hlam.exists_pos_eventually_le_mul_of_isBigO hO
  refine ⟨2048 * C + 2 * (n₀ : ℝ), by positivity, fun f hf t ht ↦
    mul_volume_walshVPMaximal_gt_le_of_eventually_le hC hbound hf ht⟩

end MaximalOperator

section ConvergenceTheorem

/-- **Theorem 1.1(a)** (`\label{thm:main}`, part (a)): if `lam` is a Walsh window sequence with
`n = O(λ_n)` as `n → ∞`, then for every `f ∈ L¹([0, 1))`, the Walsh de la Vallée Poussin means
`V_n^{(λ)}(f; x)` converge to `f(x)` for almost every `x ∈ [0, 1)`. -/
theorem tendsto_walshVPMean_ae_of_isBigO {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam)
    (hO : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (lam n : ℝ)))
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Tendsto (fun n ↦ walshVPMean lam f n x) Filter.atTop (𝓝 (f x)) := by
  obtain ⟨K, hK_pos, hweak⟩ := mul_volume_walshVPMaximal_gt_le hlam hO
  have hlim_lam : Tendsto lam Filter.atTop Filter.atTop := tendsto_atTop_of_natCast_isBigO hO
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let Bad : ℕ → Set ℝ := fun k ↦
    {x ∈ Set.Ico (0 : ℝ) 1 | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 * η k < |walshVPMean lam f n x - f x|}
  have hBad_null : ∀ k : ℕ, volume (Bad k) = 0 := fun k ↦ by
    have hη_pos : 0 < η k := by dsimp [η]; positivity
    refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add]
    obtain ⟨δ, hδ_pos, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧
        ENNReal.ofReal (((K + 1) / η k) * δ) ≤ (ε : ℝ≥0∞) := by
      refine ⟨((ε : ℝ) / 2) * (η k / (K + 1)), ?_, ?_⟩
      · have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
        positivity
      · have hcalc : ((K + 1) / η k) * (((ε : ℝ) / 2) * (η k / (K + 1))) = (ε : ℝ) / 2 := by
          field_simp
        rw [hcalc, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (half_le_self (NNReal.coe_nonneg ε))
    obtain ⟨N, c, hdiff⟩ := exists_walshPoly_integral_abs_sub_lt hf hδ_pos
    let P := walshPoly c N
    have hP_int : IntegrableOn P (Set.Ico (0 : ℝ) 1) volume := integrableOn_walshPoly c N
    have hg_int : IntegrableOn (fun y ↦ f y - P y) (Set.Ico (0 : ℝ) 1) volume := hf.sub hP_int
    have hsub : Bad k ⊆
        {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal (η k) < walshVPMaximal lam (fun y ↦ f y - P y) x} ∪
        {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal (η k) ≤ ENNReal.ofReal |f x - P x|} := by
      rintro x ⟨hxIco, hx_bad⟩
      have hconv : Tendsto (fun n ↦ walshVPMean lam P n x) Filter.atTop (𝓝 (P x)) :=
        tendsto_walshVPMean_walshPoly hlam hlim_lam c N x
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hconv) (η k) hη_pos
      obtain ⟨n, hn_ge, hn_gt⟩ := hx_bad (max 1 N₀)
      have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn_ge
      have hnN : N₀ ≤ n := (le_max_right 1 N₀).trans hn_ge
      have hP_err : |walshVPMean lam P n x - P x| < η k := by simpa [Real.dist_eq] using hN₀ n hnN
      have hdecomp : walshVPMean lam f n x - f x =
          walshVPMean lam (fun y ↦ f y - P y) n x +
            (walshVPMean lam P n x - P x) - (f x - P x) := by
        rw [walshVPMean_sub lam hf hP_int]; ring
      have htri : |walshVPMean lam f n x - f x| ≤
          |walshVPMean lam (fun y ↦ f y - P y) n x| + |walshVPMean lam P n x - P x| +
            |f x - P x| := by
        rw [hdecomp, sub_eq_add_neg _ (f x - P x)]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; gcongr; exact abs_add_le _ _)
      have hsum_gt : 2 * η k < |walshVPMean lam (fun y ↦ f y - P y) n x| + |f x - P x| := by
        linarith
      by_cases h1 : η k < |walshVPMean lam (fun y ↦ f y - P y) n x|
      · refine Or.inl ⟨hxIco, ?_⟩
        have hofReal : ENNReal.ofReal (η k) <
            ENNReal.ofReal |walshVPMean lam (fun y ↦ f y - P y) n x| :=
          (ENNReal.ofReal_lt_ofReal_iff (hη_pos.trans h1)).2 h1
        exact hofReal.trans_le (by
          rw [walshVPMaximal_def]
          exact le_iSup₂ (f := fun (m : ℕ) (_ : 1 ≤ m) ↦
            ENNReal.ofReal |walshVPMean lam (fun y ↦ f y - P y) m x|) n hn1)
      · refine Or.inr ⟨hxIco, ENNReal.ofReal_le_ofReal (by linarith)⟩
    have hlint_diff : ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y - P y‖ₑ =
        ENNReal.ofReal (∫ y in Set.Ico (0 : ℝ) 1, |f y - P y|) := by
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp [Real.norm_eq_abs]
    have h1_vol : volume {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal (η k) < walshVPMaximal lam (fun y ↦ f y - P y) x} ≤
        ENNReal.ofReal ((K / η k) * δ) := by
      have hw := hweak (fun y ↦ f y - P y) hg_int.1.aemeasurable (η k) hη_pos
      rw [hlint_diff] at hw
      calc volume {x ∈ Set.Ico (0 : ℝ) 1 |
              ENNReal.ofReal (η k) < walshVPMaximal lam (fun y ↦ f y - P y) x}
          = ENNReal.ofReal (1 / η k) * (ENNReal.ofReal (η k) * volume _) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hη_pos.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (1 / η k) *
              (ENNReal.ofReal K * ENNReal.ofReal (∫ y in Set.Ico (0 : ℝ) 1, |f y - P y|)) :=
            mul_le_mul_of_nonneg_left hw zero_le
        _ ≤ ENNReal.ofReal (1 / η k) * (ENNReal.ofReal K * ENNReal.ofReal δ) := by
            gcongr
        _ = ENNReal.ofReal ((K / η k) * δ) := by
            rw [← ENNReal.ofReal_mul hK_pos.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have h2_vol : volume {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal (η k) ≤ ENNReal.ofReal |f x - P x|} ≤
        ENNReal.ofReal ((1 / η k) * δ) := by
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
        hg_int.1.aemeasurable.eNorm (ENNReal.ofReal (η k))
      have hset_le : volume {x ∈ Set.Ico (0 : ℝ) 1 |
            ENNReal.ofReal (η k) ≤ ENNReal.ofReal |f x - P x|} ≤
          (volume.restrict (Set.Ico (0 : ℝ) 1))
            {x | ENNReal.ofReal (η k) ≤ ‖f x - P x‖ₑ} := by
        rw [Measure.restrict_apply']
        · refine measure_mono fun x ⟨hxIco, hx_le⟩ ↦ ⟨?_, hxIco⟩
          simpa [Real.eNorm_eq_ofReal_abs] using hx_le
        · exact measurableSet_Ico
      calc volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal (η k) ≤ ENNReal.ofReal |f x - P x|}
          ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)) {x | ENNReal.ofReal (η k) ≤ ‖f x - P x‖ₑ} :=
            hset_le
        _ = ENNReal.ofReal (1 / η k) *
              (ENNReal.ofReal (η k) *
                (volume.restrict (Set.Ico (0 : ℝ) 1))
                  {x | ENNReal.ofReal (η k) ≤ ‖f x - P x‖ₑ}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hη_pos.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (1 / η k) * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y - P y‖ₑ :=
            mul_le_mul_of_nonneg_left hmarkov zero_le
        _ ≤ ENNReal.ofReal (1 / η k) * ENNReal.ofReal δ := by
            rw [hlint_diff]; gcongr
        _ = ENNReal.ofReal ((1 / η k) * δ) := (ENNReal.ofReal_mul (by positivity)).symm
    calc volume (Bad k)
        ≤ volume {x ∈ Set.Ico (0 : ℝ) 1 |
              ENNReal.ofReal (η k) < walshVPMaximal lam (fun y ↦ f y - P y) x} +
            volume {x ∈ Set.Ico (0 : ℝ) 1 |
              ENNReal.ofReal (η k) ≤ ENNReal.ofReal |f x - P x|} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((K / η k) * δ) + ENNReal.ofReal ((1 / η k) * δ) :=
          add_le_add h1_vol h2_vol
      _ = ENNReal.ofReal (((K + 1) / η k) * δ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ (ε : ℝ≥0∞) := hδε
  have hUnion_null : volume (⋃ k : ℕ, Bad k) = 0 :=
    measure_iUnion_null hBad_null
  have hae_not : ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1), x ∉ ⋃ k : ℕ, Bad k :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 hUnion_null)
  filter_upwards [ae_restrict_mem measurableSet_Ico, hae_not] with x hxIco hx_not
  by_contra hnot_tendsto
  rw [Metric.tendsto_atTop] at hnot_tendsto
  push Not at hnot_tendsto
  obtain ⟨ε, hε, hfreq⟩ := hnot_tendsto
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
  have hk_lt : 3 * η k < ε := by
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) < ε / 3 := by simpa [one_div] using hk
    dsimp [η]; linarith
  refine hx_not (Set.mem_iUnion.2 ⟨k, hxIco, fun N ↦ ?_⟩)
  obtain ⟨n, hn, hεn⟩ := hfreq N
  exact ⟨n, hn, hk_lt.trans_le (by simpa [Real.dist_eq] using hεn)⟩

/-- **Theorem 1.1**: sharp dichotomy between almost everywhere convergence in
`L¹([0, 1))` when `n = O(λ_n)` and everywhere divergence in every subcritical Orlicz class below
`t √(log t)` when `⨆ n ≥ 1, n / λ_n = ∞`. -/
theorem walshVPMean_dichotomy {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam) :
    (((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (lam n : ℝ))) →
      ∀ f : ℝ → ℝ, IntegrableOn f (Set.Ico (0 : ℝ) 1) volume →
        ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
          Tendsto (fun n ↦ walshVPMean lam f n x) Filter.atTop (𝓝 (f x))) ∧
    ((⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞ →
      ∀ ω : ℝ → ℝ, IsOrliczFunction ω →
        ω =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t)) →
          ∃ f : ℝ → ℝ, Measurable f ∧ MemOrliczClass ω f ∧
            ∀ x ∈ Set.Ico (0 : ℝ) 1,
              Filter.limsup (fun n ↦ ENNReal.ofReal |walshVPMean lam f n x|)
                Filter.atTop = ∞) :=
  ⟨fun hO _ hf ↦ tendsto_walshVPMean_ae_of_isBigO hlam hO hf,
    fun hsup _ hω hω_sub ↦ exists_memOrliczClass_limsup_walshVPMean_eq_top hlam hsup hω hω_sub⟩

/-- Concrete convergence witness: for the full window `λ_n = n`, `V_n^{(id)}(f; x) → f(x)`
almost everywhere on `[0, 1)` for every `f ∈ L¹([0, 1))`. -/
theorem tendsto_walshVPMean_id_ae {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Tendsto (fun n ↦ walshVPMean id f n x) Filter.atTop (𝓝 (f x)) :=
  tendsto_walshVPMean_ae_of_isBigO isWalshWindowSeq_id isBigO_id_walshWindowSeq hf

/-- Concrete convergence witness: for the half-window `λ_n = ⌈n / 2⌉ = (n + 1) / 2`,
`V_n^{(λ)}(f; x) → f(x)` almost everywhere on `[0, 1)` for every `f ∈ L¹([0, 1))`. -/
theorem tendsto_walshVPMean_divTwo_ae {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Tendsto (fun n ↦ walshVPMean (fun m ↦ (m + 1) / 2) f n x) Filter.atTop (𝓝 (f x)) :=
  tendsto_walshVPMean_ae_of_isBigO isWalshWindowSeq_divTwo isBigO_divTwo_walshWindowSeq hf

end ConvergenceTheorem

end Papers.arxiv_2605_05135
