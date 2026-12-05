module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.POMDPEvaluation

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Counterexample for Theorem 3 with Memory $N \ge 1$ (Section 4.4)

Constructs the concrete finite POMDP counterexample `exists_counterexample_thm3_N_ge_one`
($\mathbb{X} = \mathbb{U} = \mathrm{Fin}\,2$, $\mathbb{Y} = \mathrm{Unit}$, $N = 1$,
$\beta = 1/1000$, $\mu_0 = \pi_X = \frac{5}{7}\delta_0 + \frac{2}{7}\delta_1$,
$\hat{\gamma} \equiv 1$) satisfying 2-step Doeblin minorization (`IsDoeblinMinorized`),
`IsPoissonErgodic`, `IsBasisL2Independent` ($\sigma_{\min} = 1/2$), `IsStationaryPolicyConsistent`,
and Assumption 8 (`IsNearLinearApproxPOMDPValue` with $\lambda = 0$, $L_0 = 0$), yet violating
the published Theorem 3 upper bound in Section 4.4 of `arXiv:2601.00151v1` under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2601.00151».exists_counterexample_thm3_N_ge_one`: concrete `N = 1` POMDP
  counterexample refuting the un-repaired Theorem 3 bound of `arXiv:2601.00151v1` Section 4.4.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.4
  (`\label{near_lin_pomdp}` and Theorem 3).

## Formalization notes

Refutes the un-repaired $N \ge 1$ statement of Theorem 3 in `arXiv:2601.00151v1` Section 4.4,
which omits the stationary-vs-open-loop model discrepancy; see `POMDPEvaluation.lean` for sharp
repairs and `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix

section Theorem3Counterexample

private def cex3HOf (a : Fin 2) : FinMemHistory Unit (Fin 2) 1 :=
  (fun _ ↦ (), fun _ ↦ a)

private lemma cex3HOf_eq (h : FinMemHistory Unit (Fin 2) 1) : h = cex3HOf (h.2 0) :=
  Prod.ext (funext fun _ ↦ Subsingleton.elim _ _)
    (funext fun i ↦ by fin_cases i; rfl)

private lemma cex3HOf_ne : cex3HOf 0 ≠ cex3HOf 1 := fun h ↦ by
  have h1 := congrArg (fun x : FinMemHistory Unit (Fin 2) 1 ↦ x.2 0) h
  dsimp [cex3HOf] at h1; exact absurd h1 (by decide)

private def cex3StepX (x u : Fin 2) : Fin 2 :=
  if u = 0 then 0 else 1 - x

private lemma cex3StepX_zero (x : Fin 2) : cex3StepX x 0 = 0 := rfl

private lemma cex3StepX_one (x : Fin 2) : cex3StepX x 1 = 1 - x := rfl

private noncomputable def cex3Gamma (a : Fin 2) : Measure (Fin 2) :=
  if a = 0 then ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1
  else ENNReal.ofReal (1 / 4) • Measure.dirac 0 + ENNReal.ofReal (3 / 4) • Measure.dirac 1

private instance instIsProbabilityMeasure_cex3Gamma (a : Fin 2) :
    IsProbabilityMeasure (cex3Gamma a) := by
  refine ⟨?_⟩
  by_cases ha : a = 0 <;>
    simp only [cex3Gamma, ha, ↓reduceIte, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one] <;>
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;>
    norm_num

private lemma lintegral_cex3Gamma (a : Fin 2) (f : Fin 2 → ℝ≥0∞) :
    ∫⁻ u, f u ∂(cex3Gamma a) =
      if a = 0 then ENNReal.ofReal (3 / 4) * f 0 + ENNReal.ofReal (1 / 4) * f 1
      else ENNReal.ofReal (1 / 4) * f 0 + ENNReal.ofReal (3 / 4) * f 1 := by
  have hm : Measurable f := measurable_of_countable _
  by_cases ha : a = 0 <;>
    simp only [cex3Gamma, ha, ↓reduceIte] <;>
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' 0 hm, lintegral_dirac' 1 hm] <;> rfl

private noncomputable def cex3POMDP : POMDP (Fin 2) Unit (Fin 2) where
  T := Kernel.deterministic (fun p : Fin 2 × Fin 2 ↦ cex3StepX p.1 p.2) (measurable_of_countable _)
  O := Kernel.deterministic (fun _ : Fin 2 ↦ ()) measurable_const
  c x _ := if x = 1 then 1 else 0
  measurable_c := measurable_of_countable _
  β := 1 / 1000
  hβ_nonneg := by norm_num
  hβ_lt_one := by norm_num

private noncomputable def cex3Policy : Kernel (FinMemHistory Unit (Fin 2) 1) (Fin 2) :=
  ⟨fun h ↦ cex3Gamma (h.2 0), measurable_of_countable _⟩

private instance instIsMarkovKernel_cex3Policy : IsMarkovKernel cex3Policy :=
  ⟨fun h ↦ instIsProbabilityMeasure_cex3Gamma (h.2 0)⟩

private noncomputable def cex3InitPolicy : InitPolicy Unit (Fin 2) 1 :=
  ⟨fun _ _ ↦ Kernel.deterministic (fun _ ↦ 1) measurable_const, fun _ _ ↦ inferInstance⟩

private def cex3Basis : Fin 2 → FinMemHistory Unit (Fin 2) 1 → ℝ :=
  fun i h ↦ if h.2 0 = i then 1 else 0

private lemma isUnitBoundedBasis_cex3Basis : IsUnitBoundedBasis cex3Basis :=
  isUnitBoundedBasis_iff.mpr ⟨fun _ ↦ measurable_of_countable _, fun i h ↦ by
    dsimp [cex3Basis]; split_ifs <;> norm_num⟩

private noncomputable def cex3PiX : ProbabilityMeasure (Fin 2) :=
  ⟨ENNReal.ofReal (5 / 7) • Measure.dirac 0 + ENNReal.ofReal (2 / 7) • Measure.dirac 1, ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (5 / 7 : ℝ) + 2 / 7 = 1 by norm_num, ENNReal.ofReal_one]⟩⟩

private lemma cex3PiX_toMeasure :
    (cex3PiX : Measure (Fin 2)) =
      ENNReal.ofReal (5 / 7) • Measure.dirac 0 + ENNReal.ofReal (2 / 7) • Measure.dirac 1 := rfl

private noncomputable def cex3PiAug : Measure (FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2) :=
  ENNReal.ofReal (21 / 56) • Measure.dirac (cex3HOf 0, (0, 0)) +
    ENNReal.ofReal (7 / 56) • Measure.dirac (cex3HOf 0, (0, 1)) +
    ENNReal.ofReal (3 / 56) • Measure.dirac (cex3HOf 1, (0, 0)) +
    ENNReal.ofReal (9 / 56) • Measure.dirac (cex3HOf 1, (0, 1)) +
    ENNReal.ofReal (4 / 56) • Measure.dirac (cex3HOf 1, (1, 0)) +
    ENNReal.ofReal (12 / 56) • Measure.dirac (cex3HOf 1, (1, 1))

private instance instIsProbabilityMeasure_cex3PiAug : IsProbabilityMeasure cex3PiAug := ⟨by
  simp only [cex3PiAug, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private lemma lintegral_cex3PiAug
    (f : FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2 → ℝ≥0∞) :
    ∫⁻ e, f e ∂cex3PiAug =
      ENNReal.ofReal (21 / 56) * f (cex3HOf 0, (0, 0)) +
        ENNReal.ofReal (7 / 56) * f (cex3HOf 0, (0, 1)) +
        ENNReal.ofReal (3 / 56) * f (cex3HOf 1, (0, 0)) +
        ENNReal.ofReal (9 / 56) * f (cex3HOf 1, (0, 1)) +
        ENNReal.ofReal (4 / 56) * f (cex3HOf 1, (1, 0)) +
        ENNReal.ofReal (12 / 56) * f (cex3HOf 1, (1, 1)) := by
  have hm : Measurable f := measurable_of_countable _
  simp only [cex3PiAug, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hm]
  rfl

private lemma cex3_shiftHistory_eq (h : FinMemHistory Unit (Fin 2) 1) (u : Fin 2) :
    shiftHistory h u () = cex3HOf u := by
  rw [shiftHistory_def]
  apply Prod.ext
  · funext _; exact Subsingleton.elim _ _
  · funext i; fin_cases i; dsimp [cex3HOf, Fin.tail]; exact Fin.snoc_last _ _

private lemma cex3_stateObsStepKernel_apply (p : Fin 2 × Fin 2) :
    stateObsStepKernel cex3POMDP p = Measure.dirac (cex3StepX p.1 p.2, ()) := by
  rw [stateObsStepKernel_def, Kernel.comp_apply]
  dsimp [cex3POMDP]
  rw [Kernel.deterministic_apply, Measure.dirac_bind (Kernel.measurable _)]
  ext A hA
  rw [Kernel.id_prod_apply' _ _ hA, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurable_prodMk_left hA), Measure.dirac_apply' _ hA]; rfl

private lemma cex3Aug_apply (e : FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2) :
    augFinMemKernel cex3POMDP 1 cex3Policy e =
      (cex3Gamma e.2.2).map (fun u' ↦ (cex3HOf e.2.2, (cex3StepX e.2.1 e.2.2, u'))) := by
  let E := FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2
  let f1 : E × (Fin 2 × Unit) → FinMemHistory Unit (Fin 2) 1 × Fin 2 :=
    fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1)
  let f2 : (FinMemHistory Unit (Fin 2) 1 × Fin 2) × Fin 2 → E := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hm1 : Measurable f1 := measurable_of_countable _
  have hm2 : Measurable f2 := measurable_of_countable _
  have hprod : ((Kernel.id ×ₖ (stateObsStepKernel cex3POMDP).comap
      (fun p : E ↦ (p.2.1, p.2.2)) (measurable_of_countable _)) e) =
      Measure.dirac (e, (cex3StepX e.2.1 e.2.2, ())) := by
    ext A hA
    rw [Kernel.id_prod_apply' _ e hA, Kernel.comap_apply, cex3_stateObsStepKernel_apply,
      Measure.dirac_apply' _ (measurable_prodMk_left hA), Measure.dirac_apply' _ hA]; rfl
  ext B hB
  classical
  rw [augFinMemKernel_def, Kernel.map_apply _ hm2, Measure.map_apply hm2 hB,
    Kernel.compProd_apply (hm2 hB), Kernel.map_apply _ hm1, hprod, Measure.map_dirac' hm1,
    lintegral_dirac' _ (measurable_of_countable _),
    Kernel.comap_apply, Measure.map_apply (measurable_of_countable _) hB,
    ← lintegral_indicator_one ((measurable_of_countable _) hB)]
  dsimp only [f1, f2, cex3Policy, Function.comp_apply]
  rw [cex3_shiftHistory_eq, ← lintegral_indicator_one (measurable_prodMk_left (hm2 hB))]
  refine lintegral_congr_ae (.of_forall fun u' ↦ ?_)
  simp only [Set.indicator_apply, Set.mem_preimage]
  rfl

private lemma cex3Aug_pow2_doeblin :
    IsDoeblinMinorized ((augFinMemKernel cex3POMDP 1 cex3Policy) ^ 2) (3 / 16)
      (Measure.dirac (cex3HOf 0, (0, 0))) := by
  let E := FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2
  let κ := augFinMemKernel cex3POMDP 1 cex3Policy
  rw [isDoeblinMinorized_iff]
  refine ⟨by norm_num, inferInstance, fun e B hB ↦ ?_⟩
  by_cases hmem : (cex3HOf 0, ((0 : Fin 2), (0 : Fin 2))) ∈ B
  · have hmB : Measurable (fun e₁ : E ↦ κ e₁ B) := κ.measurable_coe hB
    rw [Kernel.pow_succ_apply_eq_lintegral κ 1 e hB, pow_one,
      Measure.dirac_apply' _ hB, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
      cex3Aug_apply, lintegral_map hmB (measurable_of_countable _)]
    have hstep : ∀ u₁ : Fin 2, κ (cex3HOf e.2.2, (cex3StepX e.2.1 e.2.2, u₁)) B =
        ∫⁻ u₂, B.indicator (1 : E → ℝ≥0∞)
          (cex3HOf u₁, (cex3StepX (cex3StepX e.2.1 e.2.2) u₁, u₂)) ∂(cex3Gamma u₁) := fun u₁ ↦ by
      rw [cex3Aug_apply, Measure.map_apply (measurable_of_countable _) hB,
        ← lintegral_indicator_one ((measurable_of_countable _) hB)]
      rfl
    simp_rw [hstep, lintegral_cex3Gamma]
    have h00 : ∀ u : Fin 2, B.indicator (1 : E → ℝ≥0∞)
        (cex3HOf 0, (cex3StepX (cex3StepX e.2.1 u) 0, 0)) = 1 := fun u ↦ by
      rw [cex3StepX_zero, Set.indicator_of_mem hmem]; rfl
    rcases (by omega : e.2.2 = 0 ∨ e.2.2 = 1) with he | he
    · simp only [he, ↓reduceIte, h00, mul_one]
      have h316 : ENNReal.ofReal (3 / 16) ≤ ENNReal.ofReal (3 / 4) * ENNReal.ofReal (3 / 4) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      exact h316.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (le_add_of_le_of_nonneg le_rfl zero_le) zero_le) zero_le)
    · simp only [he, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, h00, mul_one]
      have h316 : ENNReal.ofReal (3 / 16) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (3 / 4) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      exact h316 ▸ le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (le_add_of_le_of_nonneg le_rfl zero_le) zero_le) zero_le
  · rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem hmem, mul_zero]; exact zero_le

private lemma cex3PiAug_invariant :
    (augFinMemKernel cex3POMDP 1 cex3Policy).Invariant cex3PiAug := by
  let E := FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  have hterm : ∀ e : E, augFinMemKernel cex3POMDP 1 cex3Policy e B =
      ∫⁻ u', B.indicator (1 : E → ℝ≥0∞) (cex3HOf e.2.2, (cex3StepX e.2.1 e.2.2, u'))
        ∂(cex3Gamma e.2.2) := fun e ↦ by
    rw [cex3Aug_apply, Measure.map_apply (measurable_of_countable _) hB,
      ← lintegral_indicator_one ((measurable_of_countable _) hB)]
    rfl
  simp_rw [hterm, lintegral_cex3Gamma]
  rw [lintegral_cex3PiAug]
  dsimp only [cex3StepX]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sub_zero, sub_self]
  rw [show cex3PiAug B =
      ENNReal.ofReal (21 / 56) * B.indicator 1 (cex3HOf 0, (0, 0)) +
        ENNReal.ofReal (7 / 56) * B.indicator 1 (cex3HOf 0, (0, 1)) +
        ENNReal.ofReal (3 / 56) * B.indicator 1 (cex3HOf 1, (0, 0)) +
        ENNReal.ofReal (9 / 56) * B.indicator 1 (cex3HOf 1, (0, 1)) +
        ENNReal.ofReal (4 / 56) * B.indicator 1 (cex3HOf 1, (1, 0)) +
        ENNReal.ofReal (12 / 56) * B.indicator 1 (cex3HOf 1, (1, 1)) by
    simp only [cex3PiAug, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hB]]
  have k1 : ENNReal.ofReal (21 / 56) * ENNReal.ofReal (3 / 4) +
      ENNReal.ofReal (3 / 56) * ENNReal.ofReal (3 / 4) +
      ENNReal.ofReal (4 / 56) * ENNReal.ofReal (3 / 4) = ENNReal.ofReal (21 / 56) := by
    repeat rw [← ENNReal.ofReal_mul (by norm_num)]
    repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have k2 : ENNReal.ofReal (21 / 56) * ENNReal.ofReal (1 / 4) +
      ENNReal.ofReal (3 / 56) * ENNReal.ofReal (1 / 4) +
      ENNReal.ofReal (4 / 56) * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (7 / 56) := by
    repeat rw [← ENNReal.ofReal_mul (by norm_num)]
    repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have k3 : ENNReal.ofReal (7 / 56) * ENNReal.ofReal (1 / 4) +
      ENNReal.ofReal (9 / 56) * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (4 / 56) := by
    repeat rw [← ENNReal.ofReal_mul (by norm_num)]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have k4 : ENNReal.ofReal (7 / 56) * ENNReal.ofReal (3 / 4) +
      ENNReal.ofReal (9 / 56) * ENNReal.ofReal (3 / 4) = ENNReal.ofReal (12 / 56) := by
    repeat rw [← ENNReal.ofReal_mul (by norm_num)]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have k5 : ENNReal.ofReal (12 / 56) * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (3 / 56) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have k6 : ENNReal.ofReal (12 / 56) * ENNReal.ofReal (3 / 4) = ENNReal.ofReal (9 / 56) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hnorm : ∀ a b c d e f : ℝ≥0∞,
      ENNReal.ofReal (21 / 56) * (ENNReal.ofReal (3 / 4) * a + ENNReal.ofReal (1 / 4) * b) +
        ENNReal.ofReal (7 / 56) * (ENNReal.ofReal (1 / 4) * c + ENNReal.ofReal (3 / 4) * d) +
        ENNReal.ofReal (3 / 56) * (ENNReal.ofReal (3 / 4) * a + ENNReal.ofReal (1 / 4) * b) +
        ENNReal.ofReal (9 / 56) * (ENNReal.ofReal (1 / 4) * c + ENNReal.ofReal (3 / 4) * d) +
        ENNReal.ofReal (4 / 56) * (ENNReal.ofReal (3 / 4) * a + ENNReal.ofReal (1 / 4) * b) +
        ENNReal.ofReal (12 / 56) * (ENNReal.ofReal (1 / 4) * e + ENNReal.ofReal (3 / 4) * f) =
      ENNReal.ofReal (21 / 56) * a + ENNReal.ofReal (7 / 56) * b + ENNReal.ofReal (3 / 56) * e +
        ENNReal.ofReal (9 / 56) * f + ENNReal.ofReal (4 / 56) * c +
        ENNReal.ofReal (12 / 56) * d := fun a b c d e f ↦ by
    calc _ = (ENNReal.ofReal (21 / 56) * ENNReal.ofReal (3 / 4) +
            ENNReal.ofReal (3 / 56) * ENNReal.ofReal (3 / 4) +
            ENNReal.ofReal (4 / 56) * ENNReal.ofReal (3 / 4)) * a +
          (ENNReal.ofReal (21 / 56) * ENNReal.ofReal (1 / 4) +
            ENNReal.ofReal (3 / 56) * ENNReal.ofReal (1 / 4) +
            ENNReal.ofReal (4 / 56) * ENNReal.ofReal (1 / 4)) * b +
          (ENNReal.ofReal (7 / 56) * ENNReal.ofReal (1 / 4) +
            ENNReal.ofReal (9 / 56) * ENNReal.ofReal (1 / 4)) * c +
          (ENNReal.ofReal (7 / 56) * ENNReal.ofReal (3 / 4) +
            ENNReal.ofReal (9 / 56) * ENNReal.ofReal (3 / 4)) * d +
          (ENNReal.ofReal (12 / 56) * ENNReal.ofReal (1 / 4)) * e +
          (ENNReal.ofReal (12 / 56) * ENNReal.ofReal (3 / 4)) * f := by ring
      _ = _ := by rw [k1, k2, k3, k4, k5, k6]; ring
  exact hnorm _ _ _ _ _ _

private lemma cex3PiX_eq_map :
    (cex3PiX : Measure (Fin 2)) = cex3PiAug.map (fun e ↦ e.2.1) := by
  ext A hA
  rw [cex3PiX_toMeasure, Measure.map_apply (measurable_of_countable _) hA,
    ← lintegral_indicator_one ((measurable_of_countable _) hA), lintegral_cex3PiAug]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  have ha : ENNReal.ofReal (21 / 56) + ENNReal.ofReal (7 / 56) +
      ENNReal.ofReal (3 / 56) + ENNReal.ofReal (9 / 56) = ENNReal.ofReal (5 / 7) := by
    repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hb : ENNReal.ofReal (4 / 56) + ENNReal.ofReal (12 / 56) = ENNReal.ofReal (2 / 7) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
    simp only [Set.mem_preimage, h0, h1, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_eq_true, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
  · calc ENNReal.ofReal (5 / 7) + ENNReal.ofReal (2 / 7)
        = (ENNReal.ofReal (21 / 56) + ENNReal.ofReal (7 / 56) +
            ENNReal.ofReal (3 / 56) + ENNReal.ofReal (9 / 56)) +
          (ENNReal.ofReal (4 / 56) + ENNReal.ofReal (12 / 56)) := by rw [← ha, ← hb]
      _ = _ := by ring
  · exact ha.symm
  · exact hb.symm

private lemma cex3_statStateMarginal_eq :
    statStateMarginal (augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug) =
      ENNReal.ofReal (1 / 2) • Measure.dirac (cex3HOf 0) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (cex3HOf 1) := by
  rw [statStateMarginal_augFinMemStatZLaw]
  ext A hA
  rw [Measure.map_apply measurable_fst hA, ← lintegral_indicator_one (measurable_fst hA),
    lintegral_cex3PiAug]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  have h12 : ENNReal.ofReal (21 / 56) + ENNReal.ofReal (7 / 56) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h12' : ENNReal.ofReal (3 / 56) + ENNReal.ofReal (9 / 56) +
      ENNReal.ofReal (4 / 56) + ENNReal.ofReal (12 / 56) = ENNReal.ofReal (1 / 2) := by
    repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  by_cases h0 : cex3HOf 0 ∈ A <;> by_cases h1 : cex3HOf 1 ∈ A <;>
    simp only [Set.mem_preimage, h0, h1, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_eq_true, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
  · calc ENNReal.ofReal (21 / 56) + ENNReal.ofReal (7 / 56) +
          ENNReal.ofReal (3 / 56) + ENNReal.ofReal (9 / 56) +
          ENNReal.ofReal (4 / 56) + ENNReal.ofReal (12 / 56)
        = (ENNReal.ofReal (21 / 56) + ENNReal.ofReal (7 / 56)) +
          (ENNReal.ofReal (3 / 56) + ENNReal.ofReal (9 / 56) +
            ENNReal.ofReal (4 / 56) + ENNReal.ofReal (12 / 56)) := by ring
      _ = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by rw [h12, h12']
  · exact h12
  · exact h12'

private lemma cex3_isBasisL2Independent :
    IsBasisL2Independent
      (statStateMarginal (augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug)) cex3Basis := by
  have hGram : featureGramMatrix
      (statStateMarginal (augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug)) cex3Basis =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have hint : ∀ h, Integrable (fun s ↦ cex3Basis i s * cex3Basis j s) (Measure.dirac h) :=
      fun _ ↦ Integrable.of_finite
    rw [featureGramMatrix_apply, cex3_statStateMarginal_eq,
      integral_add_measure ((hint _).smul_measure (by simp)) ((hint _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [cex3Basis, cex3HOf]
  rw [isBasisL2Independent_iff, hGram, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin]
  norm_num

private lemma cex3_statStageCost_at (ha u : Fin 2) :
    statStageCost (augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug) (cex3HOf ha) u =
      if ha = 0 then 0 else 4 / 7 := by
  classical
  let π_Z := augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug
  let Xsu : FinMemHistory Unit (Fin 2) 1 × FinMemHistory Unit (Fin 2) 1 × ℝ × Fin 2 →
      FinMemHistory Unit (Fin 2) 1 × Fin 2 := fun z ↦ (z.2.1, z.2.2.2)
  let Yc : FinMemHistory Unit (Fin 2) 1 × FinMemHistory Unit (Fin 2) 1 × ℝ × Fin 2 → ℝ :=
    fun z ↦ z.2.2.1
  have hX : Measurable Xsu := (measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hY : Measurable Yc := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hmapX : π_Z.map Xsu = cex3PiAug.map (fun e ↦ (e.1, e.2.2)) := by
    rw [← statStateActionMarginal_def, statStateActionMarginal_augFinMemStatZLaw]
  have hmapXY : π_Z.map (fun z ↦ (Xsu z, Yc z)) =
      cex3PiAug.map (fun e ↦ ((e.1, e.2.2), cex3POMDP.c e.2.1 e.2.2)) := by
    dsimp only [π_Z]
    rw [augFinMemStatZLaw_def, Measure.map_map (hX.prodMk hY) (measurable_augFinMemPairMap _ 1)]
    have hc : (fun z ↦ (Xsu z, Yc z)) ∘ augFinMemPairMap cex3POMDP 1 =
        (fun e ↦ ((e.1, e.2.2), cex3POMDP.c e.2.1 e.2.2)) ∘ Prod.fst :=
      funext fun q ↦ by simp [Xsu, Yc, augFinMemPairMap_apply]
    rw [hc, ← Measure.map_map (measurable_of_countable _ |>.prodMk (measurable_of_countable _))
      measurable_fst]
    change Measure.map _ (Measure.fst (cex3PiAug ⊗ₘ augFinMemKernel cex3POMDP 1 cex3Policy)) = _
    rw [Measure.fst_compProd]
  have ha01 : ha = 0 ∨ ha = 1 := by fin_cases ha <;> [left; right] <;> rfl
  have hu01 : u = 0 ∨ u = 1 := by fin_cases u <;> [left; right] <;> rfl
  have hne : π_Z.map Xsu {(cex3HOf ha, u)} ≠ 0 := by
    rw [hmapX, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      ← lintegral_indicator_one ((measurable_of_countable _) (measurableSet_singleton _)),
      lintegral_cex3PiAug]
    rcases ha01 with rfl | rfl <;> rcases hu01 with rfl | rfl <;>
      simp [cex3HOf_ne, cex3HOf_ne.symm]
  have hcd : condDistrib Yc Xsu π_Z (cex3HOf ha, u) =
      if ha = 0 then Measure.dirac 0
      else ENNReal.ofReal (3 / 7) • Measure.dirac 0 +
        ENNReal.ofReal (4 / 7) • Measure.dirac 1 := by
    ext A hA
    rw [condDistrib_apply_of_ne_zero hX hY (cex3HOf ha, u) hne A, hmapX, hmapXY,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      ← lintegral_indicator_one ((measurable_of_countable _) (measurableSet_singleton _)),
      Measure.map_apply (measurable_of_countable _ |>.prodMk (measurable_of_countable _))
        ((measurableSet_singleton _).prod hA),
      ← lintegral_indicator_one ((measurable_of_countable _ |>.prodMk (measurable_of_countable _))
        ((measurableSet_singleton _).prod hA)),
      lintegral_cex3PiAug, lintegral_cex3PiAug]
    have hc0 : cex3POMDP.c 0 0 = 0 := rfl
    have hc1 : cex3POMDP.c 1 0 = 1 := rfl
    have hc0' : cex3POMDP.c 0 1 = 0 := rfl
    have hc1' : cex3POMDP.c 1 1 = 1 := rfl
    have hz0 : ((0 : Fin 2) = 1) ↔ False := by decide
    have hz1 : ((1 : Fin 2) = 0) ↔ False := by decide
    have hden10 : ENNReal.ofReal (3 / 56) + ENNReal.ofReal (4 / 56) =
        ENNReal.ofReal (7 / 56) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hden11 : ENNReal.ofReal (9 / 56) + ENNReal.ofReal (12 / 56) =
        ENNReal.ofReal (21 / 56) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rcases ha01 with rfl | rfl <;> rcases hu01 with rfl | rfl <;>
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Set.indicator_apply, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        Prod.mk.injEq, cex3HOf_ne, cex3HOf_ne.symm, hc0, hc1, hc0', hc1', hz0, hz1,
        Measure.dirac_apply' _ hA, Pi.one_apply, ↓reduceIte, true_and, false_and, and_true,
        mul_one, mul_zero, add_zero, zero_add]
    · by_cases h0 : (0 : ℝ) ∈ A
      · simp only [h0, ↓reduceIte, mul_one]
        rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      · simp [h0]
    · by_cases h0 : (0 : ℝ) ∈ A
      · simp only [h0, ↓reduceIte, mul_one]
        rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      · simp [h0]
    · rw [hden10]
      by_cases h0 : (0 : ℝ) ∈ A <;> by_cases h1 : (1 : ℝ) ∈ A <;>
        simp only [h0, h1, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      · rw [hden10, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    · rw [hden11]
      by_cases h0 : (0 : ℝ) ∈ A <;> by_cases h1 : (1 : ℝ) ∈ A <;>
        simp only [h0, h1, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      · rw [hden11, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  dsimp only [π_Z, Xsu, Yc] at hcd
  rw [statStageCost_def, hcd]
  have hi0 : Integrable (fun r : ℝ ↦ r) (Measure.dirac 0) :=
    integrable_dirac (by norm_num)
  have hi1 : Integrable (fun r : ℝ ↦ r) (Measure.dirac 1) :=
    integrable_dirac (by norm_num)
  by_cases hz : ha = 0
  · simp only [hz, ↓reduceIte, integral_dirac]
  · simp only [hz, ↓reduceIte]
    rw [integral_add_measure (hi0.smul_measure (by simp)) (hi1.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 7)]

private lemma cex3_statStageCost_eq (h : FinMemHistory Unit (Fin 2) 1) (u : Fin 2) :
    statStageCost (augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug) h u =
      if h.2 0 = 0 then 0 else 4 / 7 := by
  rw [cex3HOf_eq h, cex3_statStageCost_at]; rfl

private lemma cex3_abs_statStageCost_le (h : FinMemHistory Unit (Fin 2) 1) (u : Fin 2) :
    |statStageCost (augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug) h u| ≤ 1 := by
  rw [cex3_statStageCost_eq]; split_ifs <;> norm_num

private lemma cex3_Jpi_le :
    let π_Z := augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug
    mdpPolicyValue (statStageCost π_Z) (statTransKernel π_Z) cex3Policy cex3POMDP.β
      (cex3HOf 1) ≤ 4 / 7 + cex3POMDP.β / (1 - cex3POMDP.β) := by
  intro π_Z
  let η := statTransKernel π_Z
  let Pγ := coupledStateKernel η cex3Policy
  let cBar : FinMemHistory Unit (Fin 2) 1 → ℝ := fun h ↦ ∫ u, statStageCost π_Z h u ∂(cex3Policy h)
  let a : ℕ → ℝ := fun t ↦ cex3POMDP.β ^ t * ∫ h, cBar h ∂((Pγ ^ t) (cex3HOf 1))
  have hc_bdd : ∀ h u, |statStageCost π_Z h u| ≤ 1 := cex3_abs_statStageCost_le
  have hterm : ∀ t : ℕ, |a t| ≤ cex3POMDP.β ^ t := fun t ↦ by
    have := isMarkovKernel_coupledStateKernel_pow η cex3Policy t
    dsimp only [a]
    rw [abs_mul, abs_of_nonneg (pow_nonneg cex3POMDP.hβ_nonneg t)]
    refine mul_le_of_le_one_right (pow_nonneg cex3POMDP.hβ_nonneg t) ?_
    exact abs_integral_le_of_ae_le (ae_of_all _ fun h ↦
      abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ hc_bdd h u))
  have hsum_geom : Summable (fun t : ℕ ↦ cex3POMDP.β ^ t) :=
    summable_geometric_of_lt_one cex3POMDP.hβ_nonneg cex3POMDP.hβ_lt_one
  have hsum_a : Summable a := hsum_geom.of_norm_bounded fun t ↦ by
    simpa [Real.norm_eq_abs] using hterm t
  rw [mdpPolicyValue_apply]
  change ∑' t : ℕ, a t ≤ _
  rw [hsum_a.tsum_eq_zero_add]
  have ha0 : a 0 = 4 / 7 := by
    dsimp only [a, cBar]
    rw [pow_zero, one_mul, pow_zero]
    change ∫ h, (∫ u, statStageCost π_Z h u ∂(cex3Policy h)) ∂(Measure.dirac (cex3HOf 1)) = 4 / 7
    rw [integral_dirac' _ _ (StronglyMeasurable.of_discrete)]
    have hc47 : (fun u : Fin 2 ↦ statStageCost π_Z (cex3HOf 1) u) = fun _ ↦ 4 / 7 := funext fun u ↦
      by rw [cex3_statStageCost_eq]; rfl
    rw [hc47, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have htail : ∑' t : ℕ, a (t + 1) ≤ cex3POMDP.β / (1 - cex3POMDP.β) := by
    have hsum1 : Summable (fun t : ℕ ↦ cex3POMDP.β ^ (t + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_geom
    refine ((hsum_a.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).tsum_le_tsum
      (fun t ↦ (le_abs_self _).trans (hterm (t + 1))) hsum1).trans_eq ?_
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one cex3POMDP.hβ_nonneg cex3POMDP.hβ_lt_one,
      div_eq_mul_inv]
  linarith

private lemma eq_dirac_of_measure_singleton_eq_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (x₀ : α)
    (hx₀ : μ {x₀} = 1) : μ = Measure.dirac x₀ := by
  ext B hB
  by_cases hmem : x₀ ∈ B
  · have h1 : (1 : ℝ≥0∞) ≤ μ B := hx₀ ▸ measure_mono (Set.singleton_subset_iff.mpr hmem)
    have h2 : μ B ≤ 1 := (measure_mono (Set.subset_univ B)).trans_eq measure_univ
    rw [le_antisymm h2 h1, Measure.dirac_apply' _ hB, Set.indicator_of_mem hmem, Pi.one_apply]
  · have hsub : B ⊆ ({x₀} : Set α)ᶜ := Set.subset_compl_singleton_iff.mpr hmem
    have hcomp : μ ({x₀}ᶜ) = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton x₀)).mpr hx₀
    rw [measure_mono_null hsub hcomp, Measure.dirac_apply' _ hB,
      Set.indicator_of_notMem hmem]

private lemma cex3_initBelLaw_eq :
    initBelLaw cex3POMDP 1 cex3PiX cex3InitPolicy = Measure.dirac (cex3PiX, cex3HOf 1) := by
  have hobs : initObsLaw cex3POMDP 1 cex3PiX cex3InitPolicy = Measure.dirac (cex3HOf 1) := by
    refine eq_dirac_of_measure_singleton_eq_one _ (cex3HOf 1) ?_
    rw [initObsLaw_def, Measure.map_apply measurable_snd (measurableSet_singleton _),
      initPrefixLaw_succ]
    dsimp only
    let f_out : (((Fin 1 → Fin 2) × FinMemHistory Unit (Fin 2) 0) × Fin 2) × (Fin 2 × Unit) →
        (Fin 2 → Fin 2) × FinMemHistory Unit (Fin 2) 1 := fun q ↦
      (Fin.snoc (α := fun _ ↦ Fin 2) q.1.1.1 q.2.1,
        (Fin.snoc (α := fun _ ↦ Unit) q.1.1.2.1 q.2.2,
          Fin.snoc (α := fun _ ↦ Fin 2) q.1.1.2.2 q.1.2))
    rw [Measure.map_apply (measurable_of_countable _) (measurable_snd (measurableSet_singleton _)),
      Measure.compProd_apply
        (measurable_of_countable _ (measurable_snd (measurableSet_singleton _)))]
    have hstep_dirac : ∀ q : ((Fin 1 → Fin 2) × FinMemHistory Unit (Fin 2) 0) × Fin 2,
        ((stateObsStepKernel cex3POMDP).comap
          (fun p : ((Fin 1 → Fin 2) × FinMemHistory Unit (Fin 2) 0) × Fin 2 ↦
            (p.1.1 (Fin.last 0), p.2)) (measurable_of_countable _)) q
          (Prod.mk q ⁻¹' (f_out ⁻¹' (Prod.snd ⁻¹' {cex3HOf 1}))) =
          if q.2 = 1 then 1 else 0 := fun q ↦ by
      rw [Kernel.comap_apply, cex3_stateObsStepKernel_apply,
        Measure.dirac_apply' _ (measurable_prodMk_left
          (measurable_of_countable _ (measurable_snd (measurableSet_singleton _))))]
      have heq_h : (Fin.snoc (α := fun _ ↦ Unit) q.1.2.1 (),
          Fin.snoc (α := fun _ ↦ Fin 2) q.1.2.2 q.2) = cex3HOf q.2 := by
        apply Prod.ext
        · funext _; exact Subsingleton.elim _ _
        · funext i; fin_cases i; simp [cex3HOf, Fin.snoc]
      by_cases hq : q.2 = 1
      · simp only [hq, ↓reduceIte]
        rw [Set.indicator_of_mem (by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          dsimp only [f_out]
          rw [heq_h, hq]), Pi.one_apply]
      · simp only [hq, ↓reduceIte]
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        intro hc
        have h' : (Fin.snoc (α := fun _ ↦ Unit) q.1.2.1 (),
            Fin.snoc (α := fun _ ↦ Fin 2) q.1.2.2 q.2) = cex3HOf 1 := hc
        rw [heq_h] at h'
        have h2 := congrArg (fun x : FinMemHistory Unit (Fin 2) 1 ↦ x.2 0) h'
        dsimp [cex3HOf] at h2; exact hq h2
    refine (lintegral_congr_ae (.of_forall hstep_dirac)).trans ?_
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    let k_u : Kernel ((Fin 1 → Fin 2) × FinMemHistory Unit (Fin 2) 0) (Fin 2) :=
      (cex3InitPolicy.step 0 (by decide)).comap
        (Prod.snd : (Fin 1 → Fin 2) × FinMemHistory Unit (Fin 2) 0 → FinMemHistory Unit (Fin 2) 0)
        measurable_snd
    have h_u : ∀ p : (Fin 1 → Fin 2) × FinMemHistory Unit (Fin 2) 0,
        ∫⁻ u, (if u = 1 then (1 : ℝ≥0∞) else 0) ∂(k_u p) = 1 := fun p ↦ by
      dsimp only [k_u]
      rw [Kernel.comap_apply]
      dsimp [cex3InitPolicy]
      rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _)]
      simp
    simp_rw [show ∀ p, ((cex3InitPolicy.step 0 (by decide)).comap Prod.snd measurable_snd) p =
      k_u p from fun _ ↦ rfl, h_u, lintegral_const, measure_univ, mul_one]
  rw [initBelLaw_def, hobs]
  exact Measure.map_dirac' measurable_prodMk_left _

private lemma snd_compProd_subsingleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Subsingleton α] (y₀ : α) (ν : Measure α) [IsProbabilityMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] : (ν ⊗ₘ κ).snd = κ y₀ := by
  ext B hB
  rw [Measure.snd_apply hB, Measure.compProd_apply (measurable_snd hB)]
  have hcon : ∀ y : α, κ y (Prod.mk y ⁻¹' (Prod.snd ⁻¹' B)) = κ y₀ B := fun y ↦ by
    rw [Subsingleton.elim y y₀]; rfl
  simp_rw [hcon, lintegral_const, measure_univ, mul_one]

private lemma cex3_filterBelief_one :
    (filterBelief cex3POMDP 1 cex3PiX (cex3HOf 1) : Measure (Fin 2)) =
      ENNReal.ofReal (2 / 7) • Measure.dirac 0 + ENNReal.ofReal (5 / 7) • Measure.dirac 1 := by
  rw [filterBelief_toMeasure, filterKernel_def]
  have hdis := congrArg (fun k : Kernel (ProbabilityMeasure (Fin 2) × (Fin 1 → Fin 2))
      ((Fin 2 → Unit) × Fin 2) ↦ (k (cex3PiX, (cex3HOf 1).2)).snd)
    (Kernel.disintegrate (openLoopLastKernel cex3POMDP 1)
      (openLoopLastKernel cex3POMDP 1).condKernel)
  have hcomp_eq : (((openLoopLastKernel cex3POMDP 1).fst ⊗ₖ
      (openLoopLastKernel cex3POMDP 1).condKernel) (cex3PiX, (cex3HOf 1).2)).snd =
      (openLoopLastKernel cex3POMDP 1).condKernel ((cex3PiX, (cex3HOf 1).2), (cex3HOf 1).1) := by
    have hκ : ((openLoopLastKernel cex3POMDP 1).fst ⊗ₖ
        (openLoopLastKernel cex3POMDP 1).condKernel) (cex3PiX, (cex3HOf 1).2) =
        (openLoopLastKernel cex3POMDP 1 (cex3PiX, (cex3HOf 1).2)).fst ⊗ₘ
          ((openLoopLastKernel cex3POMDP 1).condKernel.comap
            (Prod.mk (cex3PiX, (cex3HOf 1).2)) measurable_prodMk_left) := by
      ext A hA; rw [Kernel.compProd_apply hA, Measure.compProd_apply hA]; rfl
    rw [hκ, snd_compProd_subsingleton (cex3HOf 1).1, Kernel.comap_apply]
  rw [hcomp_eq] at hdis
  rw [hdis, openLoopLastKernel_def, Kernel.map_apply _ (by fun_prop),
    Measure.snd, Measure.map_map measurable_snd (by fun_prop), openLoopStateObsKernel_succ]
  dsimp only
  rw [Kernel.map_apply _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have h_prev_eq : ∀ hm : Measurable (fun p : ProbabilityMeasure (Fin 2) × (Fin 1 → Fin 2) ↦
      (p.1, Fin.init p.2)),
      ((openLoopStateObsKernel cex3POMDP 0).comap
        (fun p : ProbabilityMeasure (Fin 2) × (Fin 1 → Fin 2) ↦ (p.1, Fin.init p.2))
        hm) (cex3PiX, (cex3HOf 1).2) =
      (cex3PiX : Measure (Fin 2)).map (fun x₀ ↦ (fun _ : Fin 1 ↦ x₀, fun _ : Fin 1 ↦ ())) := by
    intro hm
    rw [Kernel.comap_apply, openLoopStateObsKernel_zero,
      Kernel.map_apply _ (by fun_prop)]
    let k0 : Kernel (ProbabilityMeasure (Fin 2) × (Fin 0 → Fin 2)) (Fin 2) :=
      (TauCeti.Probability.samplingKernel (Fin 2)).comap Prod.fst measurable_fst
    have hsamp : (((Kernel.id ×ₖ cex3POMDP.O) ∘ₖ k0) (cex3PiX, Fin.init (cex3HOf 1).2)) =
        (cex3PiX : Measure (Fin 2)).map (fun x₀ ↦ (x₀, ())) := by
      rw [Kernel.comp_apply]
      dsimp only [k0]
      rw [Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
      ext A hA
      rw [Measure.bind_apply hA (Kernel.id ×ₖ cex3POMDP.O).aemeasurable,
        Measure.map_apply (measurable_of_countable _) hA,
        ← lintegral_indicator_one ((measurable_of_countable _) hA)]
      refine lintegral_congr_ae (.of_forall fun x₀ ↦ ?_)
      dsimp only; rw [Kernel.id_prod_apply' cex3POMDP.O x₀ hA]
      dsimp [cex3POMDP]
      rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurable_prodMk_left hA)]
      rfl
    have hinit0 : Fin.init (cex3HOf 1).2 = Fin.elim0 := Subsingleton.elim _ _
    rw [hinit0] at hsamp
    rw [show Fin.init (cex3HOf 1).2 = Fin.elim0 from hinit0]
    change (((Kernel.id ×ₖ cex3POMDP.O) ∘ₖ k0) (cex3PiX, Fin.elim0)).map _ = _
    rw [hsamp, Measure.map_map (by fun_prop) (measurable_of_countable _)]
    rfl
  let prev : Kernel (ProbabilityMeasure (Fin 2) × (Fin 1 → Fin 2))
      ((Fin 1 → Fin 2) × (Fin 1 → Unit)) :=
    (openLoopStateObsKernel cex3POMDP 0).comap (fun p ↦ (p.1, Fin.init p.2))
      (measurable_fst.prodMk
        ((measurable_pi_iff.mpr fun i : Fin 0 ↦ measurable_pi_apply i.castSucc).comp
          measurable_snd))
  let step : Kernel ((ProbabilityMeasure (Fin 2) × (Fin 1 → Fin 2)) ×
      ((Fin 1 → Fin 2) × (Fin 1 → Unit))) (Fin 2 × Unit) :=
    (stateObsStepKernel cex3POMDP).comap
      (fun q ↦ (q.2.1 (Fin.last 0), q.1.2 (Fin.last 0))) (by fun_prop)
  have hprev_sf : IsMarkovKernel prev := Kernel.IsMarkovKernel.comap _ _
  have hstep_sf : IsMarkovKernel step := Kernel.IsMarkovKernel.comap _ _
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    ← lintegral_indicator_one (measurable_of_countable _ hA)]
  change ∫⁻ bc, _ ∂(prev ⊗ₖ step) (cex3PiX, (cex3HOf 1).2) = _
  rw [Kernel.lintegral_compProd prev step (cex3PiX, (cex3HOf 1).2) (measurable_of_countable _)]
  have hstep_x : ∀ x₀ : Fin 2,
      ∫⁻ b, A.indicator 1 (((Prod.snd ∘ fun p ↦ (p.2, p.1 (Fin.last 1))) ∘
        fun q : ((Fin 1 → Fin 2) × (Fin 1 → Unit)) × (Fin 2 × Unit) ↦
          (Fin.snoc (α := fun _ ↦ Fin 2) q.1.1 q.2.1,
            Fin.snoc (α := fun _ ↦ Unit) q.1.2 q.2.2))
        ((fun _ : Fin 1 ↦ x₀, fun _ : Fin 1 ↦ ()), b))
        ∂(step ((cex3PiX, (cex3HOf 1).2), (fun _ : Fin 1 ↦ x₀, fun _ : Fin 1 ↦ ()))) =
        A.indicator 1 (1 - x₀) := fun x₀ ↦ by
    dsimp only [step]
    rw [Kernel.comap_apply]
    dsimp only [Function.comp_apply]
    rw [cex3_stateObsStepKernel_apply, lintegral_dirac' _ (measurable_of_countable _),
      Fin.snoc_last]
    have h1 : (cex3HOf 1).2 (Fin.last 0) = 1 := rfl
    rw [h1, cex3StepX_one]
  dsimp only [prev]
  rw [h_prev_eq, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine (lintegral_congr_ae (.of_forall fun x₀ ↦ hstep_x x₀)).trans ?_
  rw [cex3PiX_toMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _), lintegral_dirac' _ (measurable_of_countable _)]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA, sub_zero, sub_self]
  ring

private lemma cex3_finMemBelCost_one (u : Fin 2) :
    finMemBelCost cex3POMDP 1 (cex3PiX, cex3HOf 1) u = 5 / 7 := by
  rw [finMemBelCost_apply, cex3_filterBelief_one]
  have hi : ∀ x : Fin 2, Integrable (fun y ↦ cex3POMDP.c y u) (Measure.dirac x) :=
    fun _ ↦ Integrable.of_finite
  rw [integral_add_measure ((hi 0).smul_measure (by simp)) ((hi 1).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  dsimp [cex3POMDP]
  simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 7)]

private lemma cex3_belPolicyValue_ge :
    (5 / 7 : ℝ) ≤ belPolicyValue cex3POMDP 1 (cex3Policy.comap Prod.snd measurable_snd)
      (cex3PiX, cex3HOf 1) := by
  rw [belPolicyValue_def, mdpPolicyValue_apply]
  let η := finMemBelKernel cex3POMDP 1
  let γ : Kernel (BelState (Fin 2) Unit (Fin 2) 1) (Fin 2) :=
    cex3Policy.comap Prod.snd measurable_snd
  let Pγ := coupledStateKernel η γ
  let a : ℕ → ℝ := fun t ↦ cex3POMDP.β ^ t *
    ∫ z, (∫ u, finMemBelCost cex3POMDP 1 z u ∂(γ z)) ∂((Pγ ^ t) (cex3PiX, cex3HOf 1))
  have hc_bdd : ∀ x u, |cex3POMDP.c x u| ≤ 1 := fun x u ↦ by
    dsimp [cex3POMDP]; split_ifs <;> norm_num
  have hterm : ∀ t : ℕ, |a t| ≤ cex3POMDP.β ^ t := fun t ↦ by
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    dsimp only [a]
    rw [abs_mul, abs_of_nonneg (pow_nonneg cex3POMDP.hβ_nonneg t)]
    refine mul_le_of_le_one_right (pow_nonneg cex3POMDP.hβ_nonneg t) ?_
    exact abs_integral_le_of_ae_le (ae_of_all _ fun z ↦
      abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ abs_finMemBelCost_le cex3POMDP 1 hc_bdd z u))
  have hsum_a : Summable a :=
    (summable_geometric_of_lt_one cex3POMDP.hβ_nonneg cex3POMDP.hβ_lt_one).of_norm_bounded
      fun t ↦ by simpa [Real.norm_eq_abs] using hterm t
  change 5 / 7 ≤ ∑' t : ℕ, a t
  rw [hsum_a.tsum_eq_zero_add]
  have ha0 : a 0 = 5 / 7 := by
    dsimp only [a]
    rw [pow_zero, one_mul, pow_zero]
    change ∫ z, (∫ u, finMemBelCost cex3POMDP 1 z u ∂(γ z)) ∂(Measure.dirac (cex3PiX, cex3HOf 1)) =
      5 / 7
    have hsm : StronglyMeasurable (fun z : BelState (Fin 2) Unit (Fin 2) 1 ↦
        ∫ u, finMemBelCost cex3POMDP 1 z u ∂(γ z)) :=
      (measurable_finMemBelCost cex3POMDP 1 hc_bdd).stronglyMeasurable.integral_kernel_prod_right
    rw [integral_dirac' _ _ hsm]
    have h57 : (fun u : Fin 2 ↦ finMemBelCost cex3POMDP 1 (cex3PiX, cex3HOf 1) u) =
        fun _ ↦ 5 / 7 := funext cex3_finMemBelCost_one
    rw [h57, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have htail_nn : 0 ≤ ∑' t : ℕ, a (t + 1) := by
    refine tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg cex3POMDP.hβ_nonneg _) ?_
    refine integral_nonneg fun z ↦ integral_nonneg fun u ↦ ?_
    rw [finMemBelCost_apply]
    exact integral_nonneg fun x ↦ by dsimp [cex3POMDP]; split_ifs <;> norm_num
  linarith

private lemma cex3_probFin2_eq_of_zero {μ ν : ProbabilityMeasure (Fin 2)}
    (h0 : (μ : Measure (Fin 2)) {0} = (ν : Measure (Fin 2)) {0}) : μ = ν := by
  refine Subtype.ext (Measure.ext_iff_singleton.mpr fun x ↦ ?_)
  have hunion : ({0} : Set (Fin 2)) ∪ {1} = Set.univ := by ext y; fin_cases y <;> simp
  have hdisj : Disjoint ({0} : Set (Fin 2)) {1} := by simp
  have hsumμ : (μ : Measure (Fin 2)) {0} + (μ : Measure (Fin 2)) {1} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton 1), hunion, measure_univ]
  have hsumν : (ν : Measure (Fin 2)) {0} + (ν : Measure (Fin 2)) {1} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton 1), hunion, measure_univ]
  fin_cases x
  · exact h0
  · rw [h0] at hsumμ
    exact (ENNReal.add_right_inj (measure_ne_top (ν : Measure (Fin 2)) {0})).mp
      (hsumμ.trans hsumν.symm)

private lemma cex3_filterStabilityCoeff_zero :
    filterStabilityCoeff cex3POMDP 1 cex3PiX cex3PiX 0 = 0 := by
  rw [filterStabilityCoeff_def]
  let E_eq : Set (BelState (Fin 2) Unit (Fin 2) 1) :=
    {z | (z.1 : Measure (Fin 2)) {0} = (cex3PiX : Measure (Fin 2)) {0}}
  have hE_meas : MeasurableSet E_eq :=
    (measurableSet_singleton _).preimage
      (((Measure.measurable_coe (measurableSet_singleton 0)).comp measurable_subtype_coe).comp
        measurable_fst)
  have hall : ∀ p : InitPolicy Unit (Fin 2) 1 ×
      HistPolicy (BelState (Fin 2) Unit (Fin 2) 1) (Fin 2),
      ∫ ω, tvDist (filterBelief cex3POMDP 1 (ω 0).1.1 (ω 0).1.2 : Measure (Fin 2))
        (filterBelief cex3POMDP 1 cex3PiX (ω 0).1.2 : Measure (Fin 2))
        ∂(mdpHistLaw (finMemBelKernel cex3POMDP 1) (initBelLaw cex3POMDP 1 cex3PiX p.1) p.2) =
        0 := fun p ↦ by
    have hm01 : Measurable (fun ω : ℕ → BelState (Fin 2) Unit (Fin 2) 1 × Fin 2 ↦ (ω 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    have hae_E : ∀ᵐ ω ∂(mdpHistLaw (finMemBelKernel cex3POMDP 1)
        (initBelLaw cex3POMDP 1 cex3PiX p.1) p.2), (ω 0).1 ∈ E_eq := by
      refine (ae_map_iff hm01.aemeasurable hE_meas).mp ?_
      rw [mdpHistLaw_map_eval_zero, initBelLaw_def]
      refine (ae_map_iff measurable_prodMk_left.aemeasurable hE_meas).mpr ?_
      exact ae_of_all _ fun _ ↦ rfl
    refine integral_eq_zero_of_ae (hae_E.mono fun ω hω ↦ ?_)
    dsimp only
    rw [cex3_probFin2_eq_of_zero hω, tvDist_self]; rfl
  have : Nonempty (InitPolicy Unit (Fin 2) 1 ×
      HistPolicy (BelState (Fin 2) Unit (Fin 2) 1) (Fin 2)) :=
    ⟨⟨cex3InitPolicy, HistPolicy.ofStationary (cex3Policy.comap Prod.snd measurable_snd)⟩⟩
  simp_rw [hall]
  exact ciSup_const

/-- **Counterexample to Theorem 3 for $N \ge 1$**: concrete finite POMDP on
`Fin 2` states/actions with `Unit` observation, memory `N = 1`, `β = 1/1000`,
`μ₀ = π_X = (5/7) δ₀ + (2/7) δ₁`, and `γInit ≡ 1`. All standing hypotheses of
Section 4.4 hold (2-step Doeblin minorization, `IsPoissonErgodic`, `IsBasisL2Independent`,
`IsStationaryPolicyConsistent`, `IsNearLinearApproxPOMDPValue` with `lam = 0`, and `L₀ = 0`),
yet the published Theorem 3 upper bound fails strictly due to the missing
stationary-vs-open-loop model discrepancy (`≥ 1/7 - β/(1 - β)`). -/
theorem exists_counterexample_thm3_N_ge_one :
    ∃ (P : POMDP (Fin 2) Unit (Fin 2)) (μ₀ π_X : ProbabilityMeasure (Fin 2))
      (γInit : InitPolicy Unit (Fin 2) 1)
      (γ1 : Kernel (FinMemHistory Unit (Fin 2) 1) (Fin 2)) (_ : IsMarkovKernel γ1)
      (π_aug : Measure (FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2))
      (_ : IsProbabilityMeasure π_aug)
      (ν_aug : Measure (FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2))
      (φ : Fin 2 → FinMemHistory Unit (Fin 2) 1 → ℝ)
      (hφ : IsUnitBoundedBasis φ)
      (_hind : IsBasisL2Independent (statStateMarginal (augFinMemStatZLaw P 1 γ1 π_aug)) φ)
      (_hinv : (augFinMemKernel P 1 γ1).Invariant π_aug)
      (hcons : IsStationaryPolicyConsistent (augFinMemStatZLaw P 1 γ1 π_aug) γ1)
      (hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂(augFinMemStatZLaw P 1 γ1 π_aug), |z.2.2.1| ≤ M')
      (θStar : EuclideanSpace ℝ (Fin 2)),
      P.β = 1 / 1000 ∧ μ₀ = π_X ∧ (∀ x u, |P.c x u| ≤ 1) ∧
      (π_X : Measure (Fin 2)) = π_aug.map (fun e ↦ e.2.1) ∧
      IsDoeblinMinorized ((augFinMemKernel P 1 γ1) ^ 2) (3 / 16) ν_aug ∧
      (∀ (μ_chain : Measure (FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2))
          [IsProbabilityMeasure μ_chain],
        IsPoissonErgodic (markovChainLaw μ_chain (augFinMemKernel P 1 γ1)) Filtration.piLE
          (augFinMemStatZLaw P 1 γ1 π_aug) (tdMatrixFn φ P.β) (tdClippedVecFn φ 1)
          (augFinMemJointProcess P)) ∧
      IsNearLinearApproxPOMDPValue P 1 π_X γ1 φ 0 ∧
      filterStabilityCoeff P 1 μ₀ π_X 0 = 0 ∧
      projectedPolicyBellmanLp hφ hcons hc_bdd P.β
          (featureToLp (statStateMarginal (augFinMemStatZLaw P 1 γ1 π_aug)) hφ θStar) =
        featureToLp (statStateMarginal (augFinMemStatZLaw P 1 γ1 π_aug)) hφ θStar ∧
      (1 / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P 1 μ₀ π_X t +
          0 * (1 + ((2 - P.β) / (1 - P.β)) *
            √((2 : ℝ) / minEigenvalue (isHermitian_featureGramMatrix
              (statStateMarginal (augFinMemStatZLaw P 1 γ1 π_aug)) φ))) <
        ∫ z, |belPolicyValue P 1 (γ1.comap Prod.snd measurable_snd) z -
          linearApprox φ θStar z.2| ∂(initBelLaw P 1 μ₀ γInit) := by
  let π_Z := augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug
  have hcons := isStationaryPolicyConsistent_augFinMem cex3POMDP 1 cex3Policy cex3PiAug_invariant
  have hc_prop : ∀ x u, |cex3POMDP.c x u| ≤ 1 := fun x u ↦ by
    dsimp [cex3POMDP]; split_ifs <;> norm_num
  have hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂π_Z, |z.2.2.1| ≤ M' :=
    ⟨1, ae_abs_cost_le_augFinMemStatZLaw cex3POMDP 1 cex3Policy cex3PiAug hc_prop⟩
  obtain ⟨θStar, hfix, _⟩ := existsUnique_tdFixedPointParam isUnitBoundedBasis_cex3Basis
    cex3_isBasisL2Independent hcons hc_bdd cex3POMDP.hβ_nonneg cex3POMDP.hβ_lt_one
  have hErg : ∀ (μ_chain : Measure (FinMemHistory Unit (Fin 2) 1 × Fin 2 × Fin 2))
      [IsProbabilityMeasure μ_chain],
      IsPoissonErgodic (markovChainLaw μ_chain (augFinMemKernel cex3POMDP 1 cex3Policy))
        Filtration.piLE π_Z (tdMatrixFn cex3Basis cex3POMDP.β) (tdClippedVecFn cex3Basis 1)
        (augFinMemJointProcess cex3POMDP) := by
    intro μ_chain _
    have hφ_m := (isUnitBoundedBasis_iff.mp isUnitBoundedBasis_cex3Basis).1
    let ZSpace := FinMemHistory Unit (Fin 2) 1 × FinMemHistory Unit (Fin 2) 1 × ℝ × Fin 2
    let K : ℝ := max ((1 + |cex3POMDP.β|) * (2 : ℝ)) (1 * √(2 : ℝ))
    have hK : 0 ≤ K := le_max_of_le_right (mul_nonneg zero_le_one (Real.sqrt_nonneg 2))
    have hA_m : ∀ i j : Fin 2, Measurable fun z : ZSpace ↦ tdMatrixFn cex3Basis cex3POMDP.β z i j :=
      fun i j ↦ by
        simp only [tdMatrixFn_apply, Matrix.sub_apply, Matrix.smul_apply, outerProd_apply,
          featureVec_ofLp, smul_eq_mul]
        exact (((hφ_m i).comp (measurable_fst.comp measurable_snd)).mul
          ((hφ_m j).comp (measurable_fst.comp measurable_snd))).sub (measurable_const.mul
            (((hφ_m i).comp (measurable_fst.comp measurable_snd)).mul
              ((hφ_m j).comp measurable_fst)))
    have hb_m : ∀ i : Fin 2, Measurable fun z : ZSpace ↦ (tdClippedVecFn cex3Basis 1 z).ofLp i :=
      fun i ↦ by
        simp only [tdClippedVecFn_apply, PiLp.smul_apply, featureVec_ofLp, smul_eq_mul]
        exact (measurable_const.max (measurable_const.min
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
          ((hφ_m i).comp (measurable_fst.comp measurable_snd))
    exact isPoissonErgodic_of_pow_isDoeblinMinorized cex3POMDP 1 cex3Policy cex3PiAug_invariant
      cex3Aug_pow2_doeblin (by decide) (by norm_num) μ_chain hA_m hb_m hK
      (fun z ↦ (spectralNorm_tdMatrixFn_le isUnitBoundedBasis_cex3Basis _ z).trans
        (le_max_left _ _))
      (fun z ↦ (norm_tdClippedVecFn_le isUnitBoundedBasis_cex3Basis zero_le_one z).trans
        (le_max_right _ _))
  have hnear_pomdp : IsNearLinearApproxPOMDPValue cex3POMDP 1 cex3PiX cex3Policy cex3Basis 0 := by
    let J := approxPolicyValue cex3POMDP 1 cex3PiX cex3Policy
    refine isNearLinearApproxPOMDPValue_iff.mpr
      ⟨WithLp.toLp 2 (fun i ↦ J (cex3HOf i)), fun h ↦ ?_⟩
    have hlin : linearApprox cex3Basis (WithLp.toLp 2 (fun i ↦ J (cex3HOf i))) h = J h := by
      rw [linearApprox_apply, EuclideanSpace.inner_eq_star_dotProduct, cex3HOf_eq h]
      generalize h.2 0 = a
      fin_cases a <;> simp [dotProduct, cex3Basis, cex3HOf]
    rw [hlin, sub_self, abs_zero]
  have hnear_stat : IsNearLinearValue π_Z cex3Policy cex3Basis cex3POMDP.β 0 := by
    let Jπ := mdpPolicyValue (statStageCost π_Z) (statTransKernel π_Z) cex3Policy cex3POMDP.β
    refine isNearLinearValue_iff.mpr ⟨WithLp.toLp 2 (fun i ↦ Jπ (cex3HOf i)), fun h ↦ ?_⟩
    have hlin : linearApprox cex3Basis (WithLp.toLp 2 (fun i ↦ Jπ (cex3HOf i))) h = Jπ h := by
      rw [linearApprox_apply, EuclideanSpace.inner_eq_star_dotProduct, cex3HOf_eq h]
      generalize h.2 0 = a
      fin_cases a <;> simp [dotProduct, cex3Basis, cex3HOf]
    rw [hlin, sub_self, abs_zero]
  have hθ_eq : linearApprox cex3Basis θStar (cex3HOf 1) =
      mdpPolicyValue (statStageCost π_Z) (statTransKernel π_Z) cex3Policy cex3POMDP.β
        (cex3HOf 1) := by
    have hub := uni_bound isUnitBoundedBasis_cex3Basis cex3_isBasisL2Independent hcons
      cex3_abs_statStageCost_le hc_bdd cex3POMDP.hβ_nonneg cex3POMDP.hβ_lt_one le_rfl
      hnear_stat hfix (cex3HOf 1)
    rw [zero_mul, abs_le] at hub
    linarith [hub.1, hub.2]
  have hLHS_ge : (5 / 7 : ℝ) - (4 / 7 + cex3POMDP.β / (1 - cex3POMDP.β)) ≤
      ∫ z, |belPolicyValue cex3POMDP 1 (cex3Policy.comap Prod.snd measurable_snd) z -
        linearApprox cex3Basis θStar z.2| ∂(initBelLaw cex3POMDP 1 cex3PiX cex3InitPolicy) := by
    rw [cex3_initBelLaw_eq]
    have hsm : StronglyMeasurable (fun z : BelState (Fin 2) Unit (Fin 2) 1 ↦
        |belPolicyValue cex3POMDP 1 (cex3Policy.comap Prod.snd measurable_snd) z -
          linearApprox cex3Basis θStar z.2|) := by
      refine (continuous_abs.measurable.comp ?_).stronglyMeasurable
      have hm1 : Measurable
          (belPolicyValue cex3POMDP 1 (cex3Policy.comap Prod.snd measurable_snd)) := by
        rw [show belPolicyValue cex3POMDP 1 (cex3Policy.comap Prod.snd measurable_snd) =
          mdpPolicyValue (finMemBelCost cex3POMDP 1) (finMemBelKernel cex3POMDP 1)
            (cex3Policy.comap Prod.snd measurable_snd) cex3POMDP.β from
          funext (belPolicyValue_def _ _ _)]
        exact measurable_mdpPolicyValue (measurable_finMemBelCost _ _ hc_prop)
          (abs_finMemBelCost_le _ _ hc_prop) cex3POMDP.hβ_nonneg cex3POMDP.hβ_lt_one
      exact hm1.sub
        ((measurable_linearApprox isUnitBoundedBasis_cex3Basis θStar).comp measurable_snd)
    rw [integral_dirac' _ _ hsm]
    dsimp only
    have hJ := cex3_Jpi_le
    dsimp only at hJ
    rw [← hθ_eq] at hJ
    have hdiff := sub_le_sub cex3_belPolicyValue_ge hJ
    exact hdiff.trans (le_abs_self _)
  have hRHS_le : (1 / (1 - cex3POMDP.β)) *
      ∑' t : ℕ, cex3POMDP.β ^ t * filterStabilityCoeff cex3POMDP 1 cex3PiX cex3PiX t +
      0 * (1 + ((2 - cex3POMDP.β) / (1 - cex3POMDP.β)) *
        √((2 : ℝ) / minEigenvalue (isHermitian_featureGramMatrix
          (statStateMarginal π_Z) cex3Basis))) ≤
      2 * cex3POMDP.β / (1 - cex3POMDP.β) ^ 2 := by
    rw [zero_mul, add_zero]
    have hsumL := summable_beta_pow_mul_filterStabilityCoeff cex3POMDP 1 cex3PiX cex3PiX
    rw [hsumL.tsum_eq_zero_add, cex3_filterStabilityCoeff_zero, mul_zero, zero_add]
    have hsum_tail : Summable (fun t : ℕ ↦ cex3POMDP.β ^ (t + 1) * 2) :=
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one cex3POMDP.hβ_nonneg
        cex3POMDP.hβ_lt_one)).mul_right 2
    have htsum_le : ∑' t : ℕ, cex3POMDP.β ^ (t + 1) *
        filterStabilityCoeff cex3POMDP 1 cex3PiX cex3PiX (t + 1) ≤
        2 * cex3POMDP.β / (1 - cex3POMDP.β) := by
      refine ((hsumL.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).tsum_le_tsum (fun t ↦
        mul_le_mul_of_nonneg_left (filterStabilityCoeff_le_two _ _ _ _ _)
          (pow_nonneg cex3POMDP.hβ_nonneg _)) hsum_tail).trans_eq ?_
      simp_rw [pow_succ']
      rw [show (fun t : ℕ ↦ cex3POMDP.β * cex3POMDP.β ^ t * 2) =
        fun t ↦ (2 * cex3POMDP.β) * cex3POMDP.β ^ t from funext fun t ↦ by ring,
        tsum_mul_left, tsum_geometric_of_lt_one cex3POMDP.hβ_nonneg cex3POMDP.hβ_lt_one,
        div_eq_mul_inv]
    have h1mβ : 0 ≤ 1 / (1 - cex3POMDP.β) :=
      div_nonneg zero_le_one (sub_pos.mpr cex3POMDP.hβ_lt_one).le
    refine (mul_le_mul_of_nonneg_left htsum_le h1mβ).trans_eq ?_
    field_simp [(sub_pos.mpr cex3POMDP.hβ_lt_one).ne']
  have hgap : 2 * cex3POMDP.β / (1 - cex3POMDP.β) ^ 2 <
      (5 / 7 : ℝ) - (4 / 7 + cex3POMDP.β / (1 - cex3POMDP.β)) := by
    dsimp [cex3POMDP]; norm_num
  exact ⟨cex3POMDP, cex3PiX, cex3PiX, cex3InitPolicy, cex3Policy, inferInstance,
    cex3PiAug, inferInstance, Measure.dirac (cex3HOf 0, (0, 0)), cex3Basis,
    isUnitBoundedBasis_cex3Basis, cex3_isBasisL2Independent, cex3PiAug_invariant,
    hcons, hc_bdd, θStar, rfl, rfl, hc_prop, cex3PiX_eq_map, cex3Aug_pow2_doeblin,
    hErg, hnear_pomdp, cex3_filterStabilityCoeff_zero, hfix,
    lt_of_le_of_lt hRHS_le (lt_of_lt_of_le hgap hLHS_ge)⟩

end Theorem3Counterexample

end Papers.arxiv_2601_00151
