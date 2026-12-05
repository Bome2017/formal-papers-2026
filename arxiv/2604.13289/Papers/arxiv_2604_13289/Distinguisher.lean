module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Neural Stringology Based
   Cryptanalysis of EChaCha20", arXiv:2604.13289, https://arxiv.org/abs/2604.13289. Original
   paper copyright (c) 2026 Victor Kebande, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Crypto.Primitives.PRG.Asymptotic
public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Game
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2604_13289.EChaCha20
public import Papers.arxiv_2604_13289.Stringology
import Cslib.Crypto.Primitives.PRG.Basic
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Stringology Distinguisher, Lemma 1, and Formalization Witnesses

Formalizes the Neural Stringology Cryptanalysis (NSC) distinguisher framework, distinguishing
advantage `Adv_𝒜` (`main.tex:256-262, 288-295, 362-365`), Lemma 1 (`main.tex:369-374`), and
Equation 8 (`main.tex:480-484`) of `arXiv:2604.13289`, built directly on
`Cslib.Crypto.PRG.Generator`, `Cslib.Crypto.Game`, `Cslib.Crypto.Negligible`, and
`Cslib.Probability.StatisticalDistance`.

## Main definitions

- `FeatureMap`: a feature extraction map `Φ : {0,1}^n → ℝ^d` (`main.tex:318, 388`).
- `NeuralClassifier`: a binary neural classifier `ℳ : ℝ^d → {0,1}` (`main.tex:355, 439`).
- `inducedAdversary`: the deterministic distinguishing adversary `𝒜(S) = ℳ(Φ(S))`
  (`main.tex:360, 370`).
- `classificationGame`, `classificationAccuracy`: the balanced real-vs-random classification game
  and its success probability `Pr[ℳ(Φ(S)) = y]` (`main.tex:400, 470, 481`).
- `weightedClassificationAccuracy`: classification accuracy under an arbitrary class prior `p`.

## Main results

- `classificationAccuracy_eq`: `Acc(G, A) = 1 / 2 + (Pr_real[A = 1] - Pr_ideal[A = 1]) / 2`.
- `advantage_eq_two_mul_abs_classificationAccuracy_sub_half`:
  `G.advantage A = 2 * |Acc(G, A) - 1 / 2|`.
- `advantage_eq_two_mul_guessingAdvantage`: connects `G.advantage A` to
  `Cslib.Crypto.Game.guessingAdvantage`.
- `lemma_1_distinguisher_of_accuracy_gt`, `lemma_1_distinguisher_of_accuracy_gt_eps`,
  `lemma_1_distinguisher_of_accuracy_eq`, `lemma_1_nsc_echacha20`,
  `lemma_1_asymptotic_non_negligible`: concrete, exact, and asymptotic formalizations of Lemma 1
  and Equation 8.
- `advantage_le_dist_feature`, `advantage_le_dist_output`: data-processing upper bounds via
  statistical distance on feature vectors and keystreams.
- `classificationAccuracy_eq_half_of_uniform`: converse impossibility for ideal uniform keystreams.
- `exists_optimal_distinguisher`, `exists_optimal_classifier_of_injective`: Bayes-optimal
  distinguisher achieving exact statistical distance.
- `lemma_1_factor_two_witness`, `unbalanced_prior_accuracy_without_advantage`: compiling sharpness
  and counterexample witnesses documented in `README.md` (`## Formalization Notes`).
- `nsc_mgram_nonvacuity_witness`, `echacha20_nsc_mgram_nonvacuity_witness`: unconditional
  non-degenerate joint-hypothesis witnesses for Lemma 1 using `mGramFeatureMap` including at
  EChaCha20 dimensions `κ = 256`, `ν = 128`, `n = 2 ^ 16`, `m = 8`.
-/

public section

namespace Papers.arxiv_2604_13289

open Cslib Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability.PMF
open scoped Cslib.Probability.PMF NNReal

/-- Stringology feature extraction mapping `Φ : {0,1}^n → ℝ^d` (`main.tex:318, 388`). -/
abbrev FeatureMap (n d : ℕ) : Type :=
  BitString n → (Fin d → ℝ)

/-- Binary neural learning classifier `ℳ : ℝ^d → {0,1}` (`main.tex:355, 439`). -/
abbrev NeuralClassifier (d : ℕ) : Type :=
  (Fin d → ℝ) → Bool

/-- Deterministic distinguishing adversary `𝒜(S) = ℳ(Φ(S))` induced by feature extractor `Φ` and
classifier `ℳ` (`main.tex:360, 370`). -/
noncomputable def inducedAdversary {Output Feature : Type*}
    (Φ : Output → Feature) (M : Feature → Bool) : Adversary Output :=
  fun s => PMF.pure (M (Φ s))

private theorem prg_outputDist_eq {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    (G : Generator Seed Output) :
    G.outputDist = (uniformOfFintype Seed).map G := rfl

private theorem prg_realExperiment_eq {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    (G : Generator Seed Output) (A : Adversary Output) :
    G.realExperiment A = G.outputDist.bind A := rfl

private theorem prg_idealExperiment_eq {Output : Type*} [Fintype Output] [Nonempty Output]
    (A : Adversary Output) :
    Generator.idealExperiment A = (uniformOfFintype Output).bind A := rfl

private theorem prg_advantage_eq {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    G.advantage A =
      |(G.realExperiment A true).toReal - (Generator.idealExperiment A true).toReal| := rfl

/-- Real experiment for `inducedAdversary Φ M` is the pushforward of `G.outputDist` by `M ∘ Φ`. -/
theorem realExperiment_inducedAdversary {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed]
    (G : Generator Seed Output) (Φ : Output → Feature) (M : Feature → Bool) :
    G.realExperiment (inducedAdversary Φ M) = G.outputDist.map (fun s => M (Φ s)) := by
  rw [prg_realExperiment_eq]
  exact PMF.bind_pure_comp (fun s => M (Φ s)) G.outputDist

/-- Ideal experiment for `inducedAdversary Φ M` is the pushforward of `U` by `M ∘ Φ`. -/
theorem idealExperiment_inducedAdversary {Output Feature : Type*}
    [Fintype Output] [Nonempty Output]
    (Φ : Output → Feature) (M : Feature → Bool) :
    Generator.idealExperiment (inducedAdversary Φ M) =
      (uniformOfFintype Output).map (fun s => M (Φ s)) := by
  rw [prg_idealExperiment_eq]
  exact PMF.bind_pure_comp (fun s => M (Φ s)) (uniformOfFintype Output)

/-- Balanced real-vs-random classification game (`main.tex:400, 470, 481`): sample class label
`y ← Uniform({false, true})`, draw `S` from `G.outputDist` if `y = true` or `U` if `y = false`,
and succeed iff the adversary outputs `y`. -/
noncomputable def classificationGame {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) : Game :=
  (uniformOfFintype Bool).bind fun y =>
    (if y then G.realExperiment A else Generator.idealExperiment A).map (fun pred => pred == y)

/-- Balanced classification accuracy `Pr[A(S) = y]` under equal real/random class prior
(`main.tex:481`). -/
noncomputable def classificationAccuracy {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) : ℝ :=
  (classificationGame G A true).toReal

/-- Classification accuracy under an arbitrary class prior `p` for the cipher class (`y = true`)
and `1 - p` for the uniform random class (`y = false`). -/
noncomputable def weightedClassificationAccuracy {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) (p : ℝ) : ℝ :=
  p * (G.realExperiment A true).toReal + (1 - p) * (Generator.idealExperiment A false).toReal

private theorem pmf_bool_false_toReal (q : PMF Bool) :
    (q false).toReal = 1 - (q true).toReal := by
  have hsum := Game.succProbability_add_failProbability q
  have hsumR := congrArg (fun x : ℝ≥0 => (x : ℝ)) hsum
  simp only [NNReal.coe_add, NNReal.coe_one, Game.succProbability, Game.failProbability,
    ENNReal.coe_toNNReal_eq_toReal] at hsumR
  linarith

/-- Exact balanced classification accuracy formula in terms of real and ideal acceptance
probabilities: `Acc(G, A) = 1 / 2 + (Pr_real[A = 1] - Pr_ideal[A = 1]) / 2`. -/
theorem classificationAccuracy_eq {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    classificationAccuracy G A =
      1 / 2 +
        ((G.realExperiment A true).toReal - (Generator.idealExperiment A true).toReal) / 2 := by
  dsimp only [classificationAccuracy, classificationGame]
  have hbind :
      ((uniformOfFintype Bool).bind fun y =>
        (if y then G.realExperiment A else Generator.idealExperiment A).map
          (fun pred => pred == y)) true =
      2⁻¹ * G.realExperiment A true + 2⁻¹ * Generator.idealExperiment A false := by
    rw [PMF.bind_apply, tsum_bool]
    simp [uniformOfFintype_apply, PMF.map_apply, add_comm]
  rw [hbind, ENNReal.toReal_add
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    pmf_bool_false_toReal (Generator.idealExperiment A)]
  ring

/-- `weightedClassificationAccuracy` specializes to `classificationAccuracy` at balanced prior
`p = 1 / 2`. -/
theorem weightedClassificationAccuracy_half {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    weightedClassificationAccuracy G A (1 / 2) = classificationAccuracy G A := by
  rw [weightedClassificationAccuracy, classificationAccuracy_eq,
    pmf_bool_false_toReal (Generator.idealExperiment A)]
  ring

/-- Fundamental balanced accuracy-advantage identity: the distinguishing advantage `Adv_A` equals
twice the deviation of balanced classification accuracy from `1 / 2`. -/
theorem advantage_eq_two_mul_abs_classificationAccuracy_sub_half {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    G.advantage A = 2 * |classificationAccuracy G A - 1 / 2| := by
  rw [prg_advantage_eq, classificationAccuracy_eq]
  have hsub :
      1 / 2 +
        ((G.realExperiment A true).toReal - (Generator.idealExperiment A true).toReal) / 2 -
        1 / 2 =
      ((G.realExperiment A true).toReal - (Generator.idealExperiment A true).toReal) / 2 := by
    ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Distinguishing advantage equals twice `Cslib.Crypto.Game.guessingAdvantage` of the balanced
classification game. -/
theorem advantage_eq_two_mul_guessingAdvantage {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    G.advantage A = 2 * (Game.guessingAdvantage (classificationGame G A) : ℝ) := by
  rw [advantage_eq_two_mul_abs_classificationAccuracy_sub_half, Game.coe_guessingAdvantage,
    Game.coe_succProbability, classificationAccuracy]

/-- **Lemma 1 (sharp factor-of-2 bound, `main.tex:369-374`)**: if the classifier `ℳ` achieves
balanced classification accuracy strictly greater than `1 / 2 + ε` on feature vectors `Φ(S)`, then
the induced adversary `𝒜 = ℳ ∘ Φ` achieves distinguishing advantage strictly greater than
`2 * ε`. -/
theorem lemma_1_distinguisher_of_accuracy_gt {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (Φ : Output → Feature) (M : Feature → Bool) {ε : ℝ}
    (hacc : 1 / 2 + ε < classificationAccuracy G (inducedAdversary Φ M)) :
    2 * ε < G.advantage (inducedAdversary Φ M) := by
  rw [advantage_eq_two_mul_abs_classificationAccuracy_sub_half]
  have hlt : ε < classificationAccuracy G (inducedAdversary Φ M) - 1 / 2 := by linarith
  have habs : classificationAccuracy G (inducedAdversary Φ M) - 1 / 2 ≤
      |classificationAccuracy G (inducedAdversary Φ M) - 1 / 2| := le_abs_self _
  linarith

/-- **Lemma 1 (inequality reading of Proof Sketch, `main.tex:369-374`)**: if `ε ≥ 0` and balanced
classification accuracy exceeds `1 / 2 + ε`, then the induced adversary `𝒜 = ℳ ∘ Φ` has
distinguishing advantage strictly greater than `ε`. -/
theorem lemma_1_distinguisher_of_accuracy_gt_eps {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (Φ : Output → Feature) (M : Feature → Bool) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hacc : 1 / 2 + ε < classificationAccuracy G (inducedAdversary Φ M)) :
    ε < G.advantage (inducedAdversary Φ M) := by
  have h := lemma_1_distinguisher_of_accuracy_gt G Φ M hacc
  linarith

/-- **Equation 8 (`main.tex:480-484`)**: if balanced classification accuracy equals `1 / 2 + ε` for
`ε ≥ 0`, then the induced adversary `𝒜 = ℳ ∘ Φ` has exact distinguishing advantage `2 * ε`. -/
theorem lemma_1_distinguisher_of_accuracy_eq {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (Φ : Output → Feature) (M : Feature → Bool) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hacc : classificationAccuracy G (inducedAdversary Φ M) = 1 / 2 + ε) :
    G.advantage (inducedAdversary Φ M) = 2 * ε := by
  rw [advantage_eq_two_mul_abs_classificationAccuracy_sub_half, hacc]
  have hsub : 1 / 2 + ε - 1 / 2 = ε := by ring
  rw [hsub, abs_of_nonneg hε]

/-- Symmetric version of Lemma 1 for an inverted classifier whose accuracy falls strictly below
`1 / 2 - ε`. -/
theorem lemma_1_distinguisher_of_accuracy_lt {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (Φ : Output → Feature) (M : Feature → Bool) {ε : ℝ}
    (hacc : classificationAccuracy G (inducedAdversary Φ M) < 1 / 2 - ε) :
    2 * ε < G.advantage (inducedAdversary Φ M) := by
  rw [advantage_eq_two_mul_abs_classificationAccuracy_sub_half]
  have hlt : ε < -(classificationAccuracy G (inducedAdversary Φ M) - 1 / 2) := by linarith
  have habs : -(classificationAccuracy G (inducedAdversary Φ M) - 1 / 2) ≤
      |classificationAccuracy G (inducedAdversary Φ M) - 1 / 2| := neg_le_abs _
  linarith

/-- **Lemma 1 specialized to the EChaCha20 NSC framework (`main.tex:307, 318, 355, 369-374`)**:
for an EChaCha20 generator `G : EChaCha20Generator n`, feature map `Φ : FeatureMap n d`, and
neural classifier `M : NeuralClassifier d`, balanced accuracy exceeding `1 / 2 + ε` (`ε ≥ 0`)
implies distinguishing advantage strictly greater than `2 * ε` (and hence `> ε`). -/
theorem lemma_1_nsc_echacha20 {n d : ℕ} (G : EChaCha20Generator n) (Φ : FeatureMap n d)
    (M : NeuralClassifier d) {ε : ℝ} (hε : 0 ≤ ε)
    (hacc : 1 / 2 + ε < classificationAccuracy G (inducedAdversary Φ M)) :
    2 * ε < G.advantage (inducedAdversary Φ M) ∧ ε < G.advantage (inducedAdversary Φ M) :=
  ⟨lemma_1_distinguisher_of_accuracy_gt G Φ M hacc,
    lemma_1_distinguisher_of_accuracy_gt_eps G Φ M hε hacc⟩

/-- **Asymptotic Lemma 1 (`main.tex:369-374`, `main.tex:480-484`)**: if a family of neural
classifiers achieves balanced accuracy at least `1 / 2 + ε n` for a non-negligible function `ε`,
then the induced adversary family has non-negligible distinguishing advantage and breaks
asymptotic PRG security `Cslib.Crypto.PRG.Family.Secure`. -/
theorem lemma_1_asymptotic_non_negligible {Seed Output Feature : ℕ → Type*}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, Fintype (Output n)] [∀ n, Nonempty (Output n)]
    (G : Family Seed Output) (Φ : ∀ n, Output n → Feature n) (M : ∀ n, Feature n → Bool)
    {ε : ℕ → ℝ≥0} (hε : ¬ Negligible ε)
    (hacc : ∀ᶠ n in Filter.atTop,
      (1 / 2 : ℝ) + (ε n : ℝ) ≤ classificationAccuracy (G n) (inducedAdversary (Φ n) (M n))) :
    ¬ Negligible (fun n =>
        Real.toNNReal ((G n).advantage (inducedAdversary (Φ n) (M n)))) ∧
      ∀ (Admissible : (∀ n, Adversary (Output n)) → Prop),
        Admissible (fun n => inducedAdversary (Φ n) (M n)) → ¬ G.Secure Admissible := by
  let adv : ℕ → ℝ≥0 := fun n => Real.toNNReal ((G n).advantage (inducedAdversary (Φ n) (M n)))
  have hadv_coe : ∀ n, (adv n : ℝ) = (G n).advantage (inducedAdversary (Φ n) (M n)) := fun n =>
    Real.coe_toNNReal _ ((G n).advantage_nonneg _)
  have hle : ∀ᶠ n in Filter.atTop, ε n ≤ adv n := by
    filter_upwards [hacc] with n hn
    rw [← NNReal.coe_le_coe, hadv_coe, advantage_eq_two_mul_abs_classificationAccuracy_sub_half]
    have h1 : (ε n : ℝ) ≤ classificationAccuracy (G n) (inducedAdversary (Φ n) (M n)) - 1 / 2 := by
      linarith
    have h2 : classificationAccuracy (G n) (inducedAdversary (Φ n) (M n)) - 1 / 2 ≤
        |classificationAccuracy (G n) (inducedAdversary (Φ n) (M n)) - 1 / 2| := le_abs_self _
    have h0 : (0 : ℝ) ≤ (ε n : ℝ) := (ε n).coe_nonneg
    linarith
  have hnotneg : ¬ Negligible adv := fun hneg => hε (negligible_of_eventually_le hneg hle)
  refine ⟨hnotneg, fun Admissible hAdm hSec => hnotneg ?_⟩
  rw [negligible_iff_coe]
  simpa only [hadv_coe] using hSec _ hAdm

/-- The distinguishing advantage equals the statistical distance between the real and ideal Boolean
experiment distributions. -/
theorem advantage_eq_dist_experiments {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    G.advantage A = dist (G.realExperiment A) (Generator.idealExperiment A) := by
  rw [prg_advantage_eq, dist_eq, Fintype.sum_bool,
    pmf_bool_false_toReal (G.realExperiment A),
    pmf_bool_false_toReal (Generator.idealExperiment A)]
  have hsub :
      1 - (G.realExperiment A true).toReal - (1 - (Generator.idealExperiment A true).toReal) =
        -((G.realExperiment A true).toReal - (Generator.idealExperiment A true).toReal) := by
    ring
  rw [hsub, abs_neg]
  ring

/-- Data-processing upper bound on raw keystreams: no adversary can achieve distinguishing
advantage exceeding the statistical distance between `G.outputDist` and `U`. -/
theorem advantage_le_dist_output {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    G.advantage A ≤ dist G.outputDist (uniformOfFintype Output) := by
  rw [advantage_eq_dist_experiments]
  exact dist_bind_le G.outputDist (uniformOfFintype Output) A

/-- Data-processing chain through any finite feature-image cover `S : Finset Feature` (covering
infinite feature spaces such as `ℝ^d`): distinguishing advantage is bounded by the statistical
distance of the induced feature distributions, which is bounded by the statistical distance of the
raw keystreams (`main.tex:373`). -/
theorem advantage_le_dist_feature {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (Φ : Output → Feature) (M : Feature → Bool)
    (S : Finset Feature) (hS : ∀ x, Φ x ∈ S) :
    G.advantage (inducedAdversary Φ M) ≤
        dist (G.outputDist.map fun x => (⟨Φ x, hS x⟩ : S))
          ((uniformOfFintype Output).map fun x => (⟨Φ x, hS x⟩ : S)) ∧
      dist (G.outputDist.map fun x => (⟨Φ x, hS x⟩ : S))
        ((uniformOfFintype Output).map fun x => (⟨Φ x, hS x⟩ : S)) ≤
        dist G.outputDist (uniformOfFintype Output) := by
  constructor
  · rw [advantage_eq_dist_experiments, realExperiment_inducedAdversary,
      idealExperiment_inducedAdversary]
    have hreal : G.outputDist.map (fun x => M (Φ x)) =
        (G.outputDist.map fun x => (⟨Φ x, hS x⟩ : S)).map (fun y => M y.val) := by
      rw [PMF.map_comp]
      rfl
    have hideal : (uniformOfFintype Output).map (fun x => M (Φ x)) =
        ((uniformOfFintype Output).map fun x => (⟨Φ x, hS x⟩ : S)).map (fun y => M y.val) := by
      rw [PMF.map_comp]
      rfl
    rw [hreal, hideal]
    exact dist_map_le
      (G.outputDist.map fun x => (⟨Φ x, hS x⟩ : S))
      ((uniformOfFintype Output).map fun x => (⟨Φ x, hS x⟩ : S))
      (fun y : S => M y.val)
  · exact dist_map_le G.outputDist (uniformOfFintype Output) (fun x => (⟨Φ x, hS x⟩ : S))

/-- Converse for ideal random sequences: if `G.outputDist = U`, then every feature extractor `Φ`
and classifier `M` has zero distinguishing advantage and balanced accuracy `1 / 2`. -/
theorem classificationAccuracy_eq_half_of_uniform {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (hG : G.outputDist = uniformOfFintype Output)
    (Φ : Output → Feature) (M : Feature → Bool) :
    G.advantage (inducedAdversary Φ M) = 0 ∧
      classificationAccuracy G (inducedAdversary Φ M) = 1 / 2 := by
  have hadv : G.advantage (inducedAdversary Φ M) = 0 := by
    have hsec := G.secure_zero_of_outputDist_eq hG (fun _ => True) (inducedAdversary Φ M) trivial
    have hnn := G.advantage_nonneg (inducedAdversary Φ M)
    linarith [show ((0 : ℝ≥0) : ℝ) = 0 from rfl]
  refine ⟨hadv, ?_⟩
  rw [advantage_eq_two_mul_abs_classificationAccuracy_sub_half] at hadv
  have habs : |classificationAccuracy G (inducedAdversary Φ M) - 1 / 2| = 0 := by linarith
  linarith [abs_eq_zero.mp habs]

/-- Bayes-optimal deterministic distinguisher: there exists a deterministic test `D : Output → Bool`
whose distinguishing advantage equals the exact statistical distance
`dist G.outputDist (uniformOfFintype Output)` and whose balanced accuracy equals
`1 / 2 + dist G.outputDist (uniformOfFintype Output) / 2`. -/
theorem exists_optimal_distinguisher {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) :
    ∃ D : Output → Bool,
      G.advantage (fun s => PMF.pure (D s)) = dist G.outputDist (uniformOfFintype Output) ∧
      classificationAccuracy G (fun s => PMF.pure (D s)) =
        1 / 2 + dist G.outputDist (uniformOfFintype Output) / 2 := by
  classical
  let D : Output → Bool :=
    fun s => decide ((uniformOfFintype Output s).toReal < (G.outputDist s).toReal)
  have hreal :
      (G.realExperiment (fun s => PMF.pure (D s)) true).toReal =
        ∑ s ∈ Finset.univ.filter (fun s =>
          (uniformOfFintype Output s).toReal < (G.outputDist s).toReal),
          (G.outputDist s).toReal := by
    rw [prg_realExperiment_eq, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_mul]
    dsimp only [D]
    by_cases h : (uniformOfFintype Output s).toReal < (G.outputDist s).toReal
    · simp only [h, decide_true, ↓reduceIte, PMF.pure_apply, ENNReal.toReal_one, mul_one]
    · simp only [h, decide_false, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false,
        ENNReal.toReal_zero, mul_zero]
  have hideal :
      (Generator.idealExperiment (fun s => PMF.pure (D s)) true).toReal =
        ∑ s ∈ Finset.univ.filter (fun s =>
          (uniformOfFintype Output s).toReal < (G.outputDist s).toReal),
          (uniformOfFintype Output s).toReal := by
    rw [prg_idealExperiment_eq, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_mul]
    dsimp only [D]
    by_cases h : (uniformOfFintype Output s).toReal < (G.outputDist s).toReal
    · simp only [h, decide_true, ↓reduceIte, PMF.pure_apply, ENNReal.toReal_one, mul_one]
    · simp only [h, decide_false, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false,
        ENNReal.toReal_zero, mul_zero]
  refine ⟨D, ?_, ?_⟩
  · rw [prg_advantage_eq, hreal, hideal, ← Finset.sum_sub_distrib,
      ← Cslib.Probability.PMF.dist_eq_sum_filter_lt, abs_of_nonneg dist_nonneg]
  · rw [classificationAccuracy_eq, hreal, hideal, ← Finset.sum_sub_distrib,
      ← Cslib.Probability.PMF.dist_eq_sum_filter_lt]

/-- If the feature extraction mapping `Φ` is injective (preserving full structural information),
then there exists a classifier `M` on feature space achieving the full Bayes-optimal advantage
`dist G.outputDist (uniformOfFintype Output)`. -/
theorem exists_optimal_classifier_of_injective {Seed Output Feature : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) {Φ : Output → Feature} (hΦ : Function.Injective Φ) :
    ∃ M : Feature → Bool,
      G.advantage (inducedAdversary Φ M) = dist G.outputDist (uniformOfFintype Output) := by
  classical
  obtain ⟨D, hD, _⟩ := exists_optimal_distinguisher G
  let M : Feature → Bool := fun x =>
    if h : ∃ s, Φ s = x then D (Classical.choose h) else false
  refine ⟨M, ?_⟩
  have hcomp : inducedAdversary Φ M = fun s => PMF.pure (D s) := by
    funext s
    dsimp only [inducedAdversary, M]
    have hex : ∃ s', Φ s' = Φ s := ⟨s, rfl⟩
    simp only [hex, ↓reduceDIte]
    have heq : Classical.choose hex = s := hΦ (Classical.choose_spec hex)
    rw [heq]
  rw [hcomp, hD]

private theorem prob_first_bit_false {n : ℕ} (hn : 1 ≤ n) :
    ((uniformOfFintype (BitString n)).map
      (fun S => decide (S ⟨0, by omega⟩ = false)) true).toReal = 1 / 2 := by
  have hsub := prob_substringAt_eq_uniform (m := 1) (n := n) (fun _ => false) 0 (by omega)
  have hfun :
      (fun S : BitString n => decide (substringAt S 0 (by omega) = (fun _ : Fin 1 => false))) =
        (fun S : BitString n => decide (S ⟨0, by omega⟩ = false)) := by
    funext S
    apply decide_eq_decide.mpr
    constructor
    · intro h
      have h0 := congrFun h ⟨0, by decide⟩
      rw [substringAt_apply] at h0
      simpa using h0
    · intro h
      funext j
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hj
      rw [substringAt_apply]
      simpa using h
  rw [← hfun, hsub]
  norm_num

/-- **Formalization Note witness (factor-of-2 in Lemma 1 Proof Sketch, `main.tex:373`)**: for any
`κ ≥ 1`, `ν`, and `n ≥ 2` (in particular EChaCha20's `κ = 256, ν = 128, n = 2 ^ 16`), there exist
a non-constant keystream generator `G`, positional feature map `Φ`, and classifier `M` with
`ε = 1 / 4` such that `classificationAccuracy = 1 / 2 + 1 / 4` while exact `advantage = 1 / 2`,
i.e., `2 * ε` rather than `ε`. -/
theorem lemma_1_factor_two_witness {κ ν n : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ n) :
    ∃ (G : KeystreamGenerator κ ν n) (Φ : FeatureMap n 1) (M : NeuralClassifier 1),
      (∃ s₁ s₂, G s₁ ≠ G s₂) ∧
      classificationAccuracy G (inducedAdversary Φ M) = 1 / 2 + 1 / 4 ∧
      G.advantage (inducedAdversary Φ M) = 1 / 2 ∧
      G.advantage (inducedAdversary Φ M) ≠ 1 / 4 := by
  let G : KeystreamGenerator κ ν n :=
    ⟨fun kn i => if i.val = 0 then false else kn.1 ⟨0, by omega⟩⟩
  let Φ : FeatureMap n 1 := fun S _ => if S ⟨0, by omega⟩ then 1 else 0
  let M : NeuralClassifier 1 := fun x => decide (x 0 = 0)
  have hreal : G.realExperiment (inducedAdversary Φ M) = PMF.pure true := by
    rw [realExperiment_inducedAdversary, prg_outputDist_eq, PMF.map_comp]
    have hconst : (fun kn : BitString κ × BitString ν => M (Φ (G kn))) = fun _ => true := by
      funext kn
      simp [Φ, M, G]
    change (uniformOfFintype (BitString κ × BitString ν)).map
      (fun kn => M (Φ (G kn))) = PMF.pure true
    rw [hconst]
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hb : b = true
    · subst hb
      simpa using (uniformOfFintype (BitString κ × BitString ν)).tsum_coe
    · simp [hb]
  have hideal : (Generator.idealExperiment (inducedAdversary Φ M) true).toReal = 1 / 2 := by
    have hmap :
        Generator.idealExperiment (inducedAdversary Φ M) =
          (uniformOfFintype (BitString n)).map (fun S => decide (S ⟨0, by omega⟩ = false)) := by
      rw [idealExperiment_inducedAdversary]
      congr 1
      funext S
      dsimp only [Φ, M]
      cases S ⟨0, by omega⟩ <;> simp
    rw [hmap]
    exact prob_first_bit_false (by omega)
  have hnonconst : ∃ s₁ s₂, G s₁ ≠ G s₂ := by
    refine ⟨(fun _ => false, fun _ => false), (fun _ => true, fun _ => false), ?_⟩
    intro heq
    have h1 := congrFun heq ⟨1, by omega⟩
    simp [G] at h1
  have hacc : classificationAccuracy G (inducedAdversary Φ M) = 1 / 2 + 1 / 4 := by
    rw [classificationAccuracy_eq, hreal, hideal]
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
    norm_num
  have hadv : G.advantage (inducedAdversary Φ M) = 1 / 2 := by
    rw [lemma_1_distinguisher_of_accuracy_eq G Φ M (by norm_num : (0 : ℝ) ≤ 1 / 4) hacc]
    norm_num
  exact ⟨G, Φ, M, hnonconst, hacc, hadv, by linarith⟩

/-- **Formalization Note counterexample (necessity of balanced prior for Lemma 1,
`main.tex:369-371` vs. `main.tex:400, 470`)**: for any `n` and `d`, on a perfectly uniform
keystream generator `G`, an unbalanced prior `p = 3 / 4` allows a constant classifier `M ≡ true`
to achieve `weightedClassificationAccuracy = 3 / 4 > 1 / 2` despite zero advantage. -/
theorem unbalanced_prior_accuracy_without_advantage (n d : ℕ) (Φ : FeatureMap n d) :
    ∃ (G : KeystreamGenerator n 0 n) (M : NeuralClassifier d),
      G.outputDist = uniformOfFintype (BitString n) ∧
      weightedClassificationAccuracy G (inducedAdversary Φ M) (3 / 4) = 3 / 4 ∧
      1 / 2 < weightedClassificationAccuracy G (inducedAdversary Φ M) (3 / 4) ∧
      G.advantage (inducedAdversary Φ M) = 0 := by
  let G : KeystreamGenerator n 0 n := ⟨fun kn => kn.1⟩
  let M : NeuralClassifier d := fun _ => true
  have hUnif : G.outputDist = uniformOfFintype (BitString n) := by
    let e : BitString n × BitString 0 ≃ BitString n :=
      { toFun := Prod.fst
        invFun := fun S => (S, fun i => Fin.elim0 i)
        left_inv := fun ⟨S, z⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        right_inv := fun _ => rfl }
    change (uniformOfFintype (BitString n × BitString 0)).map e = uniformOfFintype (BitString n)
    exact uniformOfFintype_map_equiv e
  have hmapTrue : ∀ (μ : PMF (BitString n)), μ.map (fun _ => true) = PMF.pure true := fun μ => by
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hb : b = true
    · subst hb
      simpa using μ.tsum_coe
    · simp [hb]
  have hreal : G.realExperiment (inducedAdversary Φ M) = PMF.pure true := by
    rw [realExperiment_inducedAdversary]
    exact hmapTrue G.outputDist
  have hideal : Generator.idealExperiment (inducedAdversary Φ M) = PMF.pure true := by
    rw [idealExperiment_inducedAdversary]
    exact hmapTrue (uniformOfFintype (BitString n))
  have hwacc : weightedClassificationAccuracy G (inducedAdversary Φ M) (3 / 4) = 3 / 4 := by
    rw [weightedClassificationAccuracy, hreal, hideal]
    simp [PMF.pure_apply]
  have hadv : G.advantage (inducedAdversary Φ M) = 0 :=
    (classificationAccuracy_eq_half_of_uniform G hUnif Φ M).1
  exact ⟨G, M, hUnif, hwacc, by linarith, hadv⟩

private theorem normalizedPatternFreq_allFalse_eq_one_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (S : BitString n) :
    normalizedPatternFreq (fun _ : Fin m => false) S = 1 ↔ S = fun _ => false := by
  rw [normalizedPatternFreq_eq_one_iff hmn]
  constructor
  · intro hall
    funext k
    by_cases hk : k.val < n - m + 1
    · have h := congrFun (hall ⟨k.val, hk⟩) ⟨0, by omega⟩
      rw [substringAt_apply] at h
      simpa using h
    · have h := congrFun (hall ⟨n - m, by omega⟩) ⟨k.val - (n - m), by omega⟩
      rw [substringAt_apply] at h
      have heq : (⟨n - m + (k.val - (n - m)), by omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp only; omega)
      simpa [heq] using h
  · intro hS i
    funext j
    rw [substringAt_apply, hS]

/-- **Unconditional non-degenerate joint-hypothesis witness for Lemma 1 using `mGramFeatureMap`**:
for any `κ ≥ 1`, `ν`, `1 ≤ m ≤ n`, and `n ≥ 2`, there exist a non-constant keystream generator `G`
and a threshold neural classifier `M` on `mGramFeatureMap m n` satisfying all hypotheses of Lemma 1
with `ε = 1 / 16` (`Acc = 3 / 4 - 2 ^ (-(n + 1)) > 1 / 2 + 1 / 16`,
`Adv = 1 / 2 - 2 ^ (-n) > 1 / 8`). -/
theorem nsc_mgram_nonvacuity_witness {κ ν m n : ℕ} (hκ : 1 ≤ κ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hn : 2 ≤ n) :
    ∃ (G : KeystreamGenerator κ ν n) (M : NeuralClassifier (2 ^ m)),
      (∃ s₁ s₂, G s₁ ≠ G s₂) ∧
      classificationAccuracy G (inducedAdversary (mGramFeatureMap m n) M) =
        3 / 4 - ((2 : ℝ) ^ (n + 1))⁻¹ ∧
      1 / 2 + 1 / 16 < classificationAccuracy G (inducedAdversary (mGramFeatureMap m n) M) ∧
      G.advantage (inducedAdversary (mGramFeatureMap m n) M) = 1 / 2 - ((2 : ℝ) ^ n)⁻¹ ∧
      1 / 8 < G.advantage (inducedAdversary (mGramFeatureMap m n) M) := by
  let G : KeystreamGenerator κ ν n := ⟨fun kn _ => kn.1 ⟨0, by omega⟩⟩
  let idx0 : Fin (2 ^ m) := BitString.equivFin m (fun _ => false)
  let M : NeuralClassifier (2 ^ m) := fun x => decide (x idx0 = 1)
  have hM_iff : ∀ S : BitString n, M (mGramFeatureMap m n S) = decide (S = fun _ => false) := by
    intro S
    dsimp only [M, idx0]
    rw [mGramFeatureMap_apply, Equiv.symm_apply_apply]
    exact decide_eq_decide.mpr (normalizedPatternFreq_allFalse_eq_one_iff hm hmn S)
  have hreal : (G.realExperiment (inducedAdversary (mGramFeatureMap m n) M) true).toReal =
      1 / 2 := by
    have hmap :
        G.realExperiment (inducedAdversary (mGramFeatureMap m n) M) =
          (uniformOfFintype (BitString κ)).map (fun K => decide (K ⟨0, by omega⟩ = false)) := by
      rw [realExperiment_inducedAdversary, keystream_outputDist_eq_independent, PMF.map_comp,
        PMF.map_bind]
      have hinner : ∀ K : BitString κ,
          ((uniformOfFintype (BitString ν)).map fun N => (K, N)).map
            ((fun s => M (mGramFeatureMap m n s)) ∘ ⇑G) =
          PMF.pure (decide (K ⟨0, by omega⟩ = false)) := fun K => by
        rw [PMF.map_comp]
        have hconst :
            ((fun s => M (mGramFeatureMap m n s)) ∘ ⇑G) ∘ (fun N : BitString ν => (K, N)) =
              fun _ => decide (K ⟨0, by omega⟩ = false) := by
          funext N
          dsimp only [Function.comp_def]
          rw [hM_iff]
          apply decide_eq_decide.mpr
          constructor
          · intro h
            simpa [G] using congrFun h ⟨0, by omega⟩
          · intro h
            funext i
            simp [G, h]
        rw [hconst]
        ext b
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hb : b = decide (K ⟨0, by omega⟩ = false)
        · subst hb
          simpa using (uniformOfFintype (BitString ν)).tsum_coe
        · simp only [hb, ↓reduceIte, tsum_zero]
      simp_rw [hinner]
      exact PMF.bind_pure_comp _ _
    rw [hmap]
    exact prob_first_bit_false hκ
  have hideal :
      (Generator.idealExperiment (inducedAdversary (mGramFeatureMap m n) M) true).toReal =
        ((2 : ℝ) ^ n)⁻¹ := by
    rw [idealExperiment_inducedAdversary, PMF.map_apply]
    simp_rw [hM_iff]
    rw [tsum_eq_single (fun _ : Fin n => false)]
    · simp [uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
    · intro S hS
      simp [hS]
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : 4 ≤ 2 ^ n := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    exact_mod_cast hnat
  have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hinv_succ : ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hacc :
      classificationAccuracy G (inducedAdversary (mGramFeatureMap m n) M) =
        3 / 4 - ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [classificationAccuracy_eq, hreal, hideal, hinv_succ]
    ring
  have hadv :
      G.advantage (inducedAdversary (mGramFeatureMap m n) M) = 1 / 2 - ((2 : ℝ) ^ n)⁻¹ := by
    rw [prg_advantage_eq, hreal, hideal, abs_of_nonneg (by linarith)]
  have hnonconst : ∃ s₁ s₂, G s₁ ≠ G s₂ := by
    refine ⟨(fun _ => false, fun _ => false), (fun _ => true, fun _ => false), ?_⟩
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp [G] at h0
  refine ⟨G, M, hnonconst, hacc, ?_, hadv, ?_⟩
  · rw [hacc, hinv_succ]
    linarith
  · rw [hadv]
    linarith

/-- Concrete instantiation of `nsc_mgram_nonvacuity_witness` at the exact EChaCha20 experimental
parameters of `arXiv:2604.13289` (`κ = 256`, `ν = 128`, `n = 2 ^ 16`, `m = 8`, `d = 256`,
`main.tex:307, 335, 398`). -/
theorem echacha20_nsc_mgram_nonvacuity_witness :
    ∃ (G : EChaCha20Generator (2 ^ 16)) (M : NeuralClassifier (2 ^ 8)),
      (∃ s₁ s₂, G s₁ ≠ G s₂) ∧
      1 / 2 + 1 / 16 <
        classificationAccuracy G (inducedAdversary (mGramFeatureMap 8 (2 ^ 16)) M) ∧
      1 / 8 < G.advantage (inducedAdversary (mGramFeatureMap 8 (2 ^ 16)) M) := by
  obtain ⟨G, M, hnc, _, hacc, _, hadv⟩ :=
    nsc_mgram_nonvacuity_witness (κ := 256) (ν := 128) (m := 8) (n := 2 ^ 16)
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨G, M, hnc, hacc, hadv⟩

end Papers.arxiv_2604_13289
