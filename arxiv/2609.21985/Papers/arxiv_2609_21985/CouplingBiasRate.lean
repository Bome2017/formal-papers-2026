module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.HMMConcentration
public import Papers.arxiv_2609_21985.AlignmentStaircase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.MarkovChain.Coupling.Basic

/-!
# Geometric Coupling Bias Rate for Hidden Markov Models

This module establishes the uniform geometric coupling meeting-time tail bound
(`exists_coupling_meeting_tail`) and finite-horizon as well as `O(\sqrt{\log n / n})` initial-law
bias bounds (`hmm_initial_law_bias_bound`, `hmm_initial_law_bias_rate`) for two independent
irreducible aperiodic Hidden Markov Models (covering Markov chains via identity emission).

## Main declarations

- `exists_coupling_meeting_tail`: uniform geometric coupling tail bound `c * \alpha^K` for the
  product Markov chain coupling.
- `hmm_initial_law_bias_bound`, `hmm_initial_law_bias_rate`: finite-horizon and
  `O(\sqrt{\log n / n})` initial-law bias bounds for Hamming-Lipschitz functionals of two
  independent HMMs.

## Source correspondence

- `main.tex` (Section 6.1 and Section 6.2):
  - Coupling tail and initial-law bias bound (`prop:diagonal-rate`, `thm:SL`,
    `prop:gen-concentration`): `exists_coupling_meeting_tail`, `hmm_initial_law_bias_bound`,
    `hmm_initial_law_bias_rate`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Geometric Coupling Meeting-Time Tail and Initial-Law Bias Bounds -/

section CouplingAndBiasBounds

private noncomputable def finPathWeight {V : Type*} (ρ : V → ℝ) (A : Matrix V V ℝ) :
    ∀ {L : ℕ}, (Fin (L + 1) → V) → ℝ
  | 0, w => ρ (w 0)
  | L + 1, w => finPathWeight ρ A (fun i : Fin (L + 1) ↦ w i.castSucc) *
      A (w (Fin.last L).castSucc) (w (Fin.last (L + 1)))

private lemma finPathWeight_nonneg {V : Type*} {ρ : V → ℝ} {A : Matrix V V ℝ}
    (hρ : ∀ v, 0 ≤ ρ v) (hA : ∀ u v, 0 ≤ A u v) :
    ∀ {L : ℕ} (w : Fin (L + 1) → V), 0 ≤ finPathWeight ρ A w
  | 0, _ => hρ _
  | _ + 1, _ => mul_nonneg (finPathWeight_nonneg hρ hA _) (hA _ _)

private lemma finPathWeight_eq_prod {V : Type*} (ρ : V → ℝ) (A : Matrix V V ℝ) :
    ∀ {L : ℕ} (w : Fin (L + 1) → V),
      finPathWeight ρ A w = ρ (w 0) * ∏ i : Fin L, A (w i.castSucc) (w i.succ)
  | 0, _ => by simp [finPathWeight]
  | _ + 1, _ => by
    rw [finPathWeight, finPathWeight_eq_prod ρ A _, Fin.prod_univ_castSucc, mul_assoc]; rfl

private lemma finPathWeight_split {V : Type*} (ρ : V → ℝ) (A : Matrix V V ℝ) (L d : ℕ)
    (w : Fin ((L + (d + 1)) + 1) → V) :
    finPathWeight ρ A w =
      finPathWeight ρ A (fun i : Fin (L + 1) ↦ w ⟨i.1, by omega⟩) *
        (A (w ⟨L, by omega⟩) (w ⟨L + 1, by omega⟩) *
          ∏ i : Fin d, A (w ⟨L + 1 + i.1, by omega⟩) (w ⟨L + 1 + i.1 + 1, by omega⟩)) := by
  have hcast : ∀ (L₁ L₂ : ℕ) (h : L₁ = L₂) (u : Fin (L₁ + 1) → V),
      finPathWeight ρ A u = finPathWeight ρ A (fun i : Fin (L₂ + 1) ↦ u ⟨i.1, by omega⟩) := by
    intro L₁ L₂ h u; subst h; rfl
  induction d with
  | zero =>
    change finPathWeight ρ A (fun i : Fin (L + 1) ↦ w i.castSucc) *
        A (w (Fin.last L).castSucc) (w (Fin.last (L + 1))) = _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; rfl
  | succ d ih =>
    rw [hcast _ _ (by rw [add_assoc] : L + (d + 2) = (L + (d + 1)) + 1) w]
    change finPathWeight ρ A (fun i : Fin ((L + (d + 1)) + 1) ↦ w ⟨i.1, by omega⟩) *
        A (w ⟨L + (d + 1), by omega⟩) (w ⟨(L + (d + 1)) + 1, by omega⟩) = _
    rw [ih (fun i : Fin ((L + (d + 1)) + 1) ↦ w ⟨i.1, by omega⟩), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hidx1 : (⟨L + (d + 1), by omega⟩ : Fin (L + (d + 1 + 1) + 1)) = ⟨L + 1 + d, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨L + (d + 1) + 1, by omega⟩ : Fin (L + (d + 1 + 1) + 1)) =
        ⟨L + 1 + d + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2, mul_assoc, mul_assoc]

private lemma sum_suffixProd_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (d : ℕ) (x y : V) :
    (∑ v : Fin (d + 1) → V,
        if v (Fin.last d) = y then
          A x (v 0) * ∏ i : Fin d, A (v i.castSucc) (v i.succ) else 0) =
      (A ^ (d + 1)) x y := by
  induction d generalizing x y with
  | zero =>
    let e : (Fin 1 → V) ≃ V :=
      { toFun := fun v ↦ v 0, invFun := fun z _ ↦ z,
        left_inv := fun v ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i],
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun z ↦ if z = y then A x z else 0) (fun v ↦ by simp [e])]; simp
  | succ d ih =>
    let e : (Fin (d + 2) → V) ≃ V × (Fin (d + 1) → V) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ), invFun := fun p ↦ Fin.cons p.1 p.2,
        left_inv := fun v ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦
        A x p.1 * (if p.2 (Fin.last d) = y then
          A p.1 (p.2 0) * ∏ i : Fin d, A (p.2 i.castSucc) (p.2 i.succ) else 0)) (fun v ↦ by
      have hprod : (∏ i : Fin (d + 1), A (v i.castSucc) (v i.succ)) =
          A (v 0) (v 1) * ∏ i : Fin d, A (v i.succ.castSucc) (v i.succ.succ) := by
        rw [Fin.prod_univ_succ]; rfl
      by_cases hv : v (Fin.last (d + 1)) = y <;> simp [e, hv, hprod])]
    rw [Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ ↦ by dsimp only; rw [← Finset.mul_sum, ih z y]

private lemma measureReal_markovChainLaw_eq_sum {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (ρ_meas : Measure V) [IsProbabilityMeasure ρ_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    (ρ : V → ℝ) (hρ : ∀ v, (ρ_meas {v}).toReal = ρ v)
    (A : Matrix V V ℝ) (hA : ∀ u v, (κ u {v}).toReal = A u v)
    (L : ℕ) (P : (Fin (L + 1) → V) → Prop) [DecidablePred P] :
    (markovChainLaw ρ_meas κ).real {ω | P (fun i : Fin (L + 1) ↦ ω i)} =
      ∑ w : Fin (L + 1) → V, if P w then finPathWeight ρ A w else 0 := by
  classical
  let proj : (ℕ → V) → (Fin (L + 1) → V) := fun ω i ↦ ω i.1
  have hproj_meas : Measurable proj := by fun_prop
  have hS_meas : MeasurableSet {w : Fin (L + 1) → V | P w} := (Set.toFinite _).measurableSet
  rw [show {ω : ℕ → V | P (fun i : Fin (L + 1) ↦ ω i)} = proj ⁻¹' {w | P w} from rfl,
    measureReal_def, ← Measure.map_apply hproj_meas hS_meas]
  have hunion : {w : Fin (L + 1) → V | P w} =
      ⋃ w ∈ Finset.univ.filter P, ({w} : Set (Fin (L + 1) → V)) := by ext w; simp
  have hdisj : (↑(Finset.univ.filter P) : Set (Fin (L + 1) → V)).PairwiseDisjoint
      (fun w : Fin (L + 1) → V ↦ ({w} : Set (Fin (L + 1) → V))) := fun x _ y _ hxy ↦
    Set.disjoint_singleton.mpr hxy
  rw [hunion, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_singleton w),
    ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_prod, hρ, finPathWeight_eq_prod]
    simp_rw [hA]
  · rfl

private def splitFinPath {Z : Type*} (m d : ℕ) :
    (Fin ((m + 1) * (d + 1) + 1) → Z × Z) ≃
      (Fin (m * (d + 1) + 1) → Z × Z) × (Fin (d + 1) → Z × Z) where
  toFun w := (fun i ↦ w ⟨i.1, by nlinarith [i.2]⟩,
    fun j ↦ w ⟨m * (d + 1) + 1 + j.1, by nlinarith [j.2]⟩)
  invFun p i := if hi : i.1 < m * (d + 1) + 1 then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1 - (m * (d + 1) + 1), by
      have hi2 := i.2; have h1 : (m + 1) * (d + 1) + 1 = (m * (d + 1) + 1) + (d + 1) := by ring
      omega⟩
  left_inv w := funext fun i ↦ by
    by_cases hi : i.1 < m * (d + 1) + 1
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := Prod.ext (funext fun i ↦ by simp only [i.2, ↓reduceDIte]) (funext fun i ↦ by
    have h1 : ¬ (m * (d + 1) + 1 + i.1 < m * (d + 1) + 1) := by omega
    simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta])

private lemma step_avoid_diag_le {Z : Type*} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ_meas : Measure (Z × Z)) [IsProbabilityMeasure ρ_meas]
    (κ : Kernel (Z × Z) (Z × Z)) [IsMarkovKernel κ]
    (ρ : Z × Z → ℝ) (hρ : ∀ v, (ρ_meas {v}).toReal = ρ v)
    (A : Matrix (Z × Z) (Z × Z) ℝ) (hA : ∀ u v, (κ u {v}).toReal = A u v)
    (d : ℕ) {θ : ℝ} (hθ_nonneg : 0 ≤ θ)
    (hθ : ∀ x : Z × Z, (∑ y : Z × Z, if y.1 ≠ y.2 then (A ^ (d + 1)) x y else 0) ≤ θ)
    (m : ℕ) :
    (markovChainLaw ρ_meas κ).real
      {ω : ℕ → Z × Z | ∀ j ≤ m, (ω (j * (d + 1))).1 ≠ (ω (j * (d + 1))).2} ≤ θ ^ m := by
  classical
  induction m with
  | zero => rw [pow_zero]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  | succ m ih =>
    let Pm : (Fin (m * (d + 1) + 1) → Z × Z) → Prop :=
      fun w ↦ ∀ (j : ℕ) (hj : j ≤ m),
        (w ⟨j * (d + 1), by nlinarith⟩).1 ≠ (w ⟨j * (d + 1), by nlinarith⟩).2
    let Ps : (Fin ((m + 1) * (d + 1) + 1) → Z × Z) → Prop :=
      fun w ↦ ∀ (j : ℕ) (hj : j ≤ m + 1),
        (w ⟨j * (d + 1), by nlinarith⟩).1 ≠ (w ⟨j * (d + 1), by nlinarith⟩).2
    rw [show {ω : ℕ → Z × Z | ∀ j ≤ m + 1, (ω (j * (d + 1))).1 ≠ (ω (j * (d + 1))).2} =
      {ω | Ps (fun i : Fin ((m + 1) * (d + 1) + 1) ↦ ω i)} from rfl,
      measureReal_markovChainLaw_eq_sum ρ_meas κ ρ hρ A hA ((m + 1) * (d + 1)) Ps]
    rw [show {ω : ℕ → Z × Z | ∀ j ≤ m, (ω (j * (d + 1))).1 ≠ (ω (j * (d + 1))).2} =
      {ω | Pm (fun i : Fin (m * (d + 1) + 1) ↦ ω i)} from rfl,
      measureReal_markovChainLaw_eq_sum ρ_meas κ ρ hρ A hA (m * (d + 1)) Pm] at ih
    have hlen : (m + 1) * (d + 1) = m * (d + 1) + (d + 1) := by ring
    let term : (Fin (m * (d + 1) + 1) → Z × Z) × (Fin (d + 1) → Z × Z) → ℝ := fun p ↦
      (if Pm p.1 then finPathWeight ρ A p.1 else 0) *
      (if (p.2 (Fin.last d)).1 ≠ (p.2 (Fin.last d)).2 then
        A (p.1 (Fin.last (m * (d + 1)))) (p.2 0) *
          ∏ i : Fin d, A (p.2 i.castSucc) (p.2 i.succ) else 0)
    have hsum_split : (∑ w : Fin ((m + 1) * (d + 1) + 1) → Z × Z,
        if Ps w then finPathWeight ρ A w else 0) =
        ∑ p : (Fin (m * (d + 1) + 1) → Z × Z) × (Fin (d + 1) → Z × Z), term p := by
      refine Fintype.sum_equiv (splitFinPath m d) _ term fun w ↦ ?_
      have hcast : ∀ (L₁ L₂ : ℕ) (h : L₁ = L₂) (u : Fin (L₁ + 1) → Z × Z),
          finPathWeight ρ A u =
            finPathWeight ρ A (fun i : Fin (L₂ + 1) ↦ u ⟨i.1, by omega⟩) := by
        intro L₁ L₂ h u; subst h; rfl
      have hpw : finPathWeight ρ A w =
          finPathWeight ρ A (splitFinPath m d w).1 *
            (A ((splitFinPath m d w).1 (Fin.last (m * (d + 1)))) ((splitFinPath m d w).2 0) *
              ∏ i : Fin d, A ((splitFinPath m d w).2 i.castSucc)
                ((splitFinPath m d w).2 i.succ)) := by
        rw [hcast _ _ hlen w, finPathWeight_split ρ A (m * (d + 1)) d]; rfl
      have hlast_val : (splitFinPath m d w).2 (Fin.last d) =
          w ⟨(m + 1) * (d + 1), by nlinarith⟩ := by
        change w ⟨m * (d + 1) + 1 + (Fin.last d).1, _⟩ = w ⟨(m + 1) * (d + 1), _⟩
        congr 1; ext; simp; ring
      have hPs_iff : Ps w ↔ Pm (splitFinPath m d w).1 ∧
          ((splitFinPath m d w).2 (Fin.last d)).1 ≠
            ((splitFinPath m d w).2 (Fin.last d)).2 := by
        refine ⟨fun h ↦ ⟨fun j hj ↦ h j (by omega),
          by rw [hlast_val]; exact h (m + 1) le_rfl⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hj with hj | rfl
        · exact h1 j hj
        · rwa [hlast_val] at h2
      dsimp only [term]; rw [hpw]
      by_cases h1 : Pm (splitFinPath m d w).1 <;> by_cases h2 :
          ((splitFinPath m d w).2 (Fin.last d)).1 ≠
            ((splitFinPath m d w).2 (Fin.last d)).2 <;> simp [hPs_iff, h1, h2]
    rw [hsum_split, Fintype.sum_prod_type]
    have hinner : ∀ w₁ : Fin (m * (d + 1) + 1) → Z × Z,
        (∑ w₂ : Fin (d + 1) → Z × Z, term (w₁, w₂)) ≤
        (if Pm w₁ then finPathWeight ρ A w₁ else 0) * θ := fun w₁ ↦ by
      let x := w₁ (Fin.last (m * (d + 1)))
      have hpull : ∀ w₂ : Fin (d + 1) → Z × Z, term (w₁, w₂) =
          (if Pm w₁ then finPathWeight ρ A w₁ else 0) *
            (if (w₂ (Fin.last d)).1 ≠ (w₂ (Fin.last d)).2 then
              A x (w₂ 0) * ∏ i : Fin d, A (w₂ i.castSucc) (w₂ i.succ) else 0) := fun _ ↦ rfl
      simp_rw [hpull]; rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by
        split_ifs
        · exact finPathWeight_nonneg (fun v ↦ hρ v ▸ measureReal_nonneg)
            (fun u v ↦ hA u v ▸ measureReal_nonneg) w₁
        · exact le_rfl)
      have hsplit_y : (∑ w₂ : Fin (d + 1) → Z × Z,
          if (w₂ (Fin.last d)).1 ≠ (w₂ (Fin.last d)).2 then
            A x (w₂ 0) * ∏ i : Fin d, A (w₂ i.castSucc) (w₂ i.succ) else 0) =
          ∑ y : Z × Z, if y.1 ≠ y.2 then (A ^ (d + 1)) x y else 0 := by
        have hpt : ∀ w₂ : Fin (d + 1) → Z × Z,
            (if (w₂ (Fin.last d)).1 ≠ (w₂ (Fin.last d)).2 then
              A x (w₂ 0) * ∏ i : Fin d, A (w₂ i.castSucc) (w₂ i.succ) else 0) =
            ∑ y : Z × Z, if y.1 ≠ y.2 then (if w₂ (Fin.last d) = y then
              A x (w₂ 0) * ∏ i : Fin d, A (w₂ i.castSucc) (w₂ i.succ) else 0) else 0 := fun w₂ ↦ by
          rw [Finset.sum_eq_single (w₂ (Fin.last d))]
          · by_cases hne : (w₂ (Fin.last d)).1 ≠ (w₂ (Fin.last d)).2 <;> simp [hne]
          · intro y _ hy; simp [hy.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [hpt]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · exact sum_suffixProd_eq_pow A d x y
        · simp
      rw [hsplit_y]; exact hθ x
    refine (Finset.sum_le_sum fun w₁ _ ↦ hinner w₁).trans ?_
    rw [← Finset.sum_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right ih hθ_nonneg

private lemma isStochasticMatrix_pow {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) :
    ∀ k : ℕ, ProbabilityTheory.IsStochasticMatrix (M ^ k)
  | 0 => by rw [pow_zero]; exact isStochasticMatrix_one
  | k + 1 => by rw [pow_succ]; exact (isStochasticMatrix_pow hM k).mul hM

/-- **Geometric meeting-time coupling tail bound**. -/
theorem exists_coupling_meeting_tail
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R) :
    ∃ c > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (μ : Z → ℝ) (hμ : IsProbDist μ) (K : ℕ),
      (markovChainLaw
        ((probDistToMeasure μ hμ).prod
          (probDistToMeasure (stationaryDist R)
            (isProbDist_stationaryDist hR.toIsIrredStochastic)))
        (stochasticToKernel R hR.isStochasticMatrix ∥ₖ
          stochasticToKernel R hR.isStochasticMatrix)).real
        {ω | ∀ t ≤ K, (ω t).1 ≠ (ω t).2} ≤ c * α ^ K := by
  obtain ⟨_, k₀, hk₀_pos, hk₀⟩ := hR.isPrimitive
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk₀_pos; clear hk₀_pos
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  let A : Matrix (Z × Z) (Z × Z) ℝ := R ⊗ₖ R
  have hA_stoch := isStochasticMatrix_kronecker hR.isStochasticMatrix hR.isStochasticMatrix
  let B : Matrix (Z × Z) (Z × Z) ℝ := A ^ (d + 1)
  have hB_stoch : ProbabilityTheory.IsStochasticMatrix B := isStochasticMatrix_pow hA_stoch (d + 1)
  have hne_zz : (Finset.univ : Finset (Z × Z)).Nonempty := ⟨(z₀, z₀), Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne_zz
    (fun p : Z × Z ↦ (R ^ (d + 1)) p.1 z₀ * (R ^ (d + 1)) p.2 z₀)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff hne_zz).mpr fun p _ ↦ mul_pos (hk₀ p.1 z₀) (hk₀ p.2 z₀)
  let θ : ℝ := max (1 - δ) (1 / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ_lt : θ < 1 := max_lt (by linarith) (by norm_num)
  let α : ℝ := θ ^ ((1 : ℝ) / (d + 1 : ℕ))
  have hk₀_real : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hθ_pos _
  have hα_lt : α < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt (by positivity)
  have hθ_step : ∀ x : Z × Z, (∑ y : Z × Z, if y.1 ≠ y.2 then B x y else 0) ≤ θ := fun x ↦ by
    have hdiag_le : B x (z₀, z₀) ≤ ∑ y : Z × Z, if y.1 = y.2 then B x y else 0 := by
      have hterm : B x (z₀, z₀) =
          if (z₀, z₀).1 = (z₀, z₀).2 then B x (z₀, z₀) else 0 := by simp
      rw [hterm]
      exact Finset.single_le_sum (f := fun y : Z × Z ↦ if y.1 = y.2 then B x y else 0)
        (fun y _ ↦ by split_ifs <;> [exact hB_stoch.1 x y; exact le_rfl])
        (Finset.mem_univ (z₀, z₀))
    have hsplit : (∑ y : Z × Z, if y.1 ≠ y.2 then B x y else 0) +
        (∑ y : Z × Z, if y.1 = y.2 then B x y else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [show ∀ y : Z × Z,
          (if y.1 ≠ y.2 then B x y else 0) + (if y.1 = y.2 then B x y else 0) = B x y from
        fun y ↦ by by_cases hy : y.1 = y.2 <;> simp [hy]]
      exact hB_stoch.2 x
    have hδ_le : δ ≤ B x (z₀, z₀) := by
      rw [show B x (z₀, z₀) = (R ^ (d + 1)) x.1 z₀ * (R ^ (d + 1)) x.2 z₀ by
        simp [B, A, kronecker_pow]]
      exact Finset.inf'_le (fun p : Z × Z ↦ (R ^ (d + 1)) p.1 z₀ * (R ^ (d + 1)) p.2 z₀)
        (Finset.mem_univ x)
    exact (by linarith : (∑ y : Z × Z, if y.1 ≠ y.2 then B x y else 0) ≤ 1 - δ).trans
      (le_max_left _ _)
  refine ⟨θ⁻¹, inv_pos.mpr hθ_pos, α, ⟨hα_pos, hα_lt⟩, fun μ hμ K ↦ ?_⟩
  let π := stationaryDist R
  have hπ := isProbDist_stationaryDist hR.toIsIrredStochastic
  let ρ_meas := (probDistToMeasure μ hμ).prod (probDistToMeasure π hπ)
  let κR := stochasticToKernel R hR.isStochasticMatrix; let m : ℕ := K / (d + 1)
  have hsub : {ω : ℕ → Z × Z | ∀ t ≤ K, (ω t).1 ≠ (ω t).2} ⊆
      {ω : ℕ → Z × Z | ∀ j ≤ m, (ω (j * (d + 1))).1 ≠ (ω (j * (d + 1))).2} := fun ω hω j hj ↦
    hω (j * (d + 1)) ((Nat.mul_le_mul_right (d + 1) hj).trans (Nat.div_mul_le_self K (d + 1)))
  have hρ_eq : ∀ v : Z × Z, (ρ_meas {v}).toReal = prodProbVec μ π v := fun ⟨v₁, v₂⟩ ↦ by
    dsimp only [ρ_meas]
    rw [prodProbVec_apply, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      probDistToMeasure_apply_singleton_toReal, probDistToMeasure_apply_singleton_toReal]
  have hκA : ∀ u v : Z × Z, ((κR ∥ₖ κR) u {v}).toReal = A u v := fun u v ↦ by
    rw [← toKernel_kronecker hR.isStochasticMatrix hR.isStochasticMatrix,
      stochasticToKernel_apply_singleton_toReal]
  have hstep := step_avoid_diag_le ρ_meas (κR ∥ₖ κR) (prodProbVec μ π) hρ_eq A hκA d
    hθ_pos.le hθ_step m
  have htheta_pow : θ ^ m ≤ θ⁻¹ * α ^ K := by
    have hK_le : K ≤ (m + 1) * (d + 1) := by
      have h1 : K < (d + 1) * (m + 1) := Nat.lt_mul_div_succ K (Nat.succ_pos d); nlinarith
    have hα_pow_le : α ^ ((m + 1) * (d + 1)) ≤ α ^ K :=
      pow_le_pow_of_le_one hα_pos.le hα_lt.le hK_le
    have hα_k₀ : α ^ (d + 1) = θ := by
      rw [← Real.rpow_natCast α (d + 1), ← Real.rpow_mul hθ_pos.le,
        one_div_mul_cancel hk₀_real.ne', Real.rpow_one]
    have hpow_eq : α ^ ((m + 1) * (d + 1)) = θ * θ ^ m := by
      rw [mul_comm (m + 1) (d + 1), pow_mul, hα_k₀, pow_succ']
    rw [hpow_eq] at hα_pow_le
    calc θ ^ m = θ⁻¹ * (θ * θ ^ m) := by rw [← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]
      _ ≤ θ⁻¹ * α ^ K := mul_le_mul_of_nonneg_left hα_pow_le (inv_pos.mpr hθ_pos).le
  exact (measureReal_mono hsub).trans (hstep.trans htheta_pow)

private lemma measurableSet_avoid_diag_until {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z]
    (K : ℕ) : MeasurableSet {ω : ℕ → Z × Z | ∀ t ≤ K, (ω t).1 ≠ (ω t).2} := by
  have heq : {ω : ℕ → Z × Z | ∀ t ≤ K, (ω t).1 ≠ (ω t).2} =
      ⋂ t ∈ Finset.Iic K, (fun ω : ℕ → Z × Z ↦ ω t) ⁻¹' {p : Z × Z | p.1 ≠ p.2} := by ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun t _ ↦
    (measurableSet_eq_fun measurable_fst measurable_snd).compl.preimage (measurable_pi_apply t)

private lemma card_filter_spliceAtMeeting_ne_le {Z U Alpha : Type*} [DecidableEq Alpha]
    (φ : Z × U → Alpha) (ω : (ℕ → Z × Z) × (ℕ → U)) {K n : ℕ}
    (hmeet : ∃ t ≤ K, (ω.1 t).1 = (ω.1 t).2) :
    (Finset.univ.filter (fun i : Fin n ↦
      hmmObs φ (Prod.map spliceAtMeeting id ω) i.1 ≠
      hmmObs φ (Prod.map (fun η t ↦ (η t).2) id ω) i.1)).card ≤ K := by
  obtain ⟨t₀, ht₀K, ht₀_eq⟩ := hmeet
  have hsub : Finset.univ.filter (fun i : Fin n ↦
      hmmObs φ (Prod.map spliceAtMeeting id ω) i.1 ≠
      hmmObs φ (Prod.map (fun η t ↦ (η t).2) id ω) i.1) ⊆
      Finset.univ.filter (fun i : Fin n ↦ i.1 < K) := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hik
    have hsp : spliceAtMeeting ω.1 i.1 = (ω.1 i.1).2 :=
      spliceAtMeeting_of_exists ⟨t₀, ht₀K.trans (not_lt.mp hik), ht₀_eq⟩
    exact hi.2 (by simp [hmmObs_apply, hsp])
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_)
    (fun i _ j _ h ↦ Fin.ext h)).trans_eq (Finset.card_range K)
  rw [Finset.mem_coe, Finset.mem_filter] at hi
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)

private lemma map_prod_hmmPathMeasure {Z U : Type*} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    (μ π : Z → ℝ) (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (R : Matrix Z Z ℝ) (hR : ProbabilityTheory.IsStochasticMatrix R)
    (ν_emit : Measure U) [IsProbabilityMeasure ν_emit] :
    let κ := stochasticToKernel R hR
    let M := markovChainLaw ((probDistToMeasure μ hμ).prod (probDistToMeasure π hπ)) (κ ∥ₖ κ)
    let B := Measure.infinitePi fun _ : ℕ ↦ ν_emit
    (M.prod B).map (Prod.map spliceAtMeeting id) = hmmPathMeasure μ hμ R hR ν_emit ∧
    (M.prod B).map (Prod.map (fun ω : ℕ → Z × Z ↦ fun t ↦ (ω t).2) id) =
      hmmPathMeasure π hπ R hR ν_emit := by
  intro κ M B
  have hη : ∀ p : Z × Z, TauCeti.IsCoupling ((κ ∥ₖ κ) p) (κ p.1) (κ p.2) := fun p ↦ by
    rw [Kernel.parallelComp_apply]; exact TauCeti.isCoupling_prod _ _
  refine ⟨?_, ?_⟩
  · rw [← Measure.map_prod_map M B measurable_spliceAtMeeting measurable_id,
      Measure.markovChainLaw_map_spliceAtMeeting _ hη, Measure.fst_prod, Measure.map_id,
      hmmPathMeasure_def]
  · rw [← Measure.map_prod_map M B (by fun_prop) measurable_id,
      Measure.markovChainLaw_map_snd_of_isCoupling _ hη, Measure.snd_prod, Measure.map_id,
      hmmPathMeasure_def]

/-- **Finite-horizon initial-law bias bound for two independent HMMs**. -/
theorem hmm_initial_law_bias_bound
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha] [DecidableEq Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredAperiodicStochastic R₁) (hR₂ : IsIrredAperiodicStochastic R₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (F : (n : ℕ) → (Fin n → Alpha) → (Fin n → Alpha) → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hF_bound : ∀ n x y, 0 ≤ F n x y ∧ F n x y ≤ M * n)
    (hF_left : ∀ n x x' y,
      |F n x y - F n x' y| ≤ M * ((Finset.univ.filter (fun i : Fin n ↦ x i ≠ x' i)).card : ℝ))
    (hF_right : ∀ n x y y',
      |F n x y - F n x y'| ≤ M * ((Finset.univ.filter (fun i : Fin n ↦ y i ≠ y' i)).card : ℝ)) :
    ∃ c > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (μ₁ : Z₁ → ℝ) (hμ₁ : IsProbDist μ₁) (μ₂ : Z₂ → ℝ) (hμ₂ : IsProbDist μ₂)
        {n : ℕ}, 1 ≤ n → ∀ (K : ℕ),
        |(∫ ω, F n (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1)
            ∂((hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
              (hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂))) / n -
         (∫ ω, F n (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1)
            ∂((hmmPathMeasure (stationaryDist R₁)
                (isProbDist_stationaryDist hR₁.toIsIrredStochastic)
                R₁ hR₁.isStochasticMatrix ν₁).prod
              (hmmPathMeasure (stationaryDist R₂)
                (isProbDist_stationaryDist hR₂.toIsIrredStochastic)
                R₂ hR₂.isStochasticMatrix ν₂))) / n| ≤
          c * M * α ^ K + 2 * M * K / n := by
  obtain ⟨c₁, hc₁_pos, α₁, ⟨hα₁_pos, hα₁_lt⟩, htail₁⟩ := exists_coupling_meeting_tail hR₁
  obtain ⟨c₂, hc₂_pos, α₂, ⟨hα₂_pos, hα₂_lt⟩, htail₂⟩ := exists_coupling_meeting_tail hR₂
  let c := c₁ + c₂; let α := max α₁ α₂
  have hc_pos : 0 < c := add_pos hc₁_pos hc₂_pos
  have hα_pos : 0 < α := lt_of_lt_of_le hα₁_pos (le_max_left _ _)
  have hα_lt : α < 1 := max_lt hα₁_lt hα₂_lt
  refine ⟨c, hc_pos, α, ⟨hα_pos, hα_lt⟩, fun μ₁ hμ₁ μ₂ hμ₂ {n} hn K ↦ ?_⟩
  let π₁ := stationaryDist R₁; let π₂ := stationaryDist R₂
  have hπ₁ := isProbDist_stationaryDist hR₁.toIsIrredStochastic
  have hπ₂ := isProbDist_stationaryDist hR₂.toIsIrredStochastic
  let κ₁ := stochasticToKernel R₁ hR₁.isStochasticMatrix
  let κ₂ := stochasticToKernel R₂ hR₂.isStochasticMatrix
  let M₁ := markovChainLaw ((probDistToMeasure μ₁ hμ₁).prod (probDistToMeasure π₁ hπ₁)) (κ₁ ∥ₖ κ₁)
  let M₂ := markovChainLaw ((probDistToMeasure μ₂ hμ₂).prod (probDistToMeasure π₂ hπ₂)) (κ₂ ∥ₖ κ₂)
  let B₁ := Measure.infinitePi fun _ : ℕ ↦ ν₁; let B₂ := Measure.infinitePi fun _ : ℕ ↦ ν₂
  let P_coup := (M₁.prod B₁).prod (M₂.prod B₂)
  have hP_coup_prob : IsProbabilityMeasure P_coup := by
    dsimp only [P_coup, M₁, M₂, B₁, B₂]; infer_instance
  obtain ⟨h1_ns, h1_s⟩ := map_prod_hmmPathMeasure μ₁ π₁ hμ₁ hπ₁ R₁ hR₁.isStochasticMatrix ν₁
  obtain ⟨h2_ns, h2_s⟩ := map_prod_hmmPathMeasure μ₂ π₂ hμ₂ hπ₂ R₂ hR₂.isStochasticMatrix ν₂
  let map_ns := Prod.map (Prod.map (spliceAtMeeting (α := Z₁)) (id : (ℕ → U₁) → _))
    (Prod.map (spliceAtMeeting (α := Z₂)) (id : (ℕ → U₂) → _))
  let map_s := Prod.map (Prod.map (fun ω : ℕ → Z₁ × Z₁ ↦ fun t ↦ (ω t).2) (id : (ℕ → U₁) → _))
    (Prod.map (fun ω : ℕ → Z₂ × Z₂ ↦ fun t ↦ (ω t).2) (id : (ℕ → U₂) → _))
  have hmap_ns_meas : Measurable map_ns :=
    (measurable_spliceAtMeeting.prodMap measurable_id).prodMap
      (measurable_spliceAtMeeting.prodMap measurable_id)
  have hmap_s_meas : Measurable map_s :=
    ((by fun_prop : Measurable fun ω : ℕ → Z₁ × Z₁ ↦ fun t ↦ (ω t).2).prodMap
        measurable_id).prodMap
      ((by fun_prop : Measurable fun ω : ℕ → Z₂ × Z₂ ↦ fun t ↦ (ω t).2).prodMap measurable_id)
  have hmap_ns : P_coup.map map_ns =
      (hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
        (hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂) := by
    rw [← Measure.map_prod_map (M₁.prod B₁) (M₂.prod B₂)
      (measurable_spliceAtMeeting.prodMap measurable_id)
      (measurable_spliceAtMeeting.prodMap measurable_id), h1_ns, h2_ns]
  have hmap_s : P_coup.map map_s =
      (hmmPathMeasure π₁ hπ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
        (hmmPathMeasure π₂ hπ₂ R₂ hR₂.isStochasticMatrix ν₂) := by
    rw [← Measure.map_prod_map (M₁.prod B₁) (M₂.prod B₂)
      ((by fun_prop : Measurable fun ω : ℕ → Z₁ × Z₁ ↦ fun t ↦ (ω t).2).prodMap measurable_id)
      ((by fun_prop : Measurable fun ω : ℕ → Z₂ × Z₂ ↦ fun t ↦ (ω t).2).prodMap measurable_id),
      h1_s, h2_s]
  let Φ : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) → ℝ :=
    fun ω ↦ F n (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1)
  have hΦ_meas : Measurable Φ := by
    have hF_meas : Measurable (Function.uncurry (F n)) := fun _ _ ↦ (Set.toFinite _).measurableSet
    exact hF_meas.comp
      ((measurable_pi_iff.mpr fun i ↦ (measurable_hmmObs hφ₁ i.1).comp measurable_fst).prodMk
       (measurable_pi_iff.mpr fun i ↦ (measurable_hmmObs hφ₂ i.1).comp measurable_snd))
  let G₁ := Φ ∘ map_ns; let G₂ := Φ ∘ map_s
  have hG₁_int : Integrable G₁ P_coup :=
    Integrable.of_bound (hΦ_meas.comp hmap_ns_meas).aestronglyMeasurable (M * n)
      (Eventually.of_forall fun ω ↦ by
        change ‖F n _ _‖ ≤ M * n
        rw [Real.norm_of_nonneg (hF_bound n _ _).1]; exact (hF_bound n _ _).2)
  have hG₂_int : Integrable G₂ P_coup :=
    Integrable.of_bound (hΦ_meas.comp hmap_s_meas).aestronglyMeasurable (M * n)
      (Eventually.of_forall fun ω ↦ by
        change ‖F n _ _‖ ≤ M * n
        rw [Real.norm_of_nonneg (hF_bound n _ _).1]; exact (hF_bound n _ _).2)
  have hint₁ : ∫ ω, Φ ω ∂((hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
      (hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂)) = ∫ ω, G₁ ω ∂P_coup := by
    rw [← hmap_ns, integral_map hmap_ns_meas.aemeasurable hΦ_meas.aestronglyMeasurable]; rfl
  have hint₂ : ∫ ω, Φ ω ∂((hmmPathMeasure π₁ hπ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
      (hmmPathMeasure π₂ hπ₂ R₂ hR₂.isStochasticMatrix ν₂)) = ∫ ω, G₂ ω ∂P_coup := by
    rw [← hmap_s, integral_map hmap_s_meas.aemeasurable hΦ_meas.aestronglyMeasurable]; rfl
  let A₁ : Set (ℕ → Z₁ × Z₁) := {ω | ∀ t ≤ K, (ω t).1 ≠ (ω t).2}
  let A₂ : Set (ℕ → Z₂ × Z₂) := {ω | ∀ t ≤ K, (ω t).1 ≠ (ω t).2}
  let E₁ : Set (((ℕ → Z₁ × Z₁) × (ℕ → U₁)) × ((ℕ → Z₂ × Z₂) × (ℕ → U₂))) := {ω | ω.1.1 ∈ A₁}
  let E₂ : Set (((ℕ → Z₁ × Z₁) × (ℕ → U₁)) × ((ℕ → Z₂ × Z₂) × (ℕ → U₂))) := {ω | ω.2.1 ∈ A₂}
  let E_bad := E₁ ∪ E₂
  have hE_bad_meas : MeasurableSet E_bad :=
    ((measurableSet_avoid_diag_until K).preimage (measurable_fst.comp measurable_fst)).union
      ((measurableSet_avoid_diag_until K).preimage (measurable_fst.comp measurable_snd))
  have hP_bad : P_coup.real E_bad ≤ c * α ^ K := by
    have hE₁ : P_coup.real E₁ ≤ c₁ * α₁ ^ K := by
      have hset : E₁ = (A₁ ×ˢ Set.univ) ×ˢ Set.univ := by ext ⟨⟨z₁, u₁⟩, ⟨z₂, u₂⟩⟩; simp [E₁]
      rw [measureReal_def, hset, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
        measure_univ, mul_one]; exact htail₁ μ₁ hμ₁ K
    have hE₂ : P_coup.real E₂ ≤ c₂ * α₂ ^ K := by
      have hset : E₂ = Set.univ ×ˢ (A₂ ×ˢ Set.univ) := by ext ⟨⟨z₁, u₁⟩, ⟨z₂, u₂⟩⟩; simp [E₂]
      rw [measureReal_def, hset, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
        measure_univ, mul_one]; exact htail₂ μ₂ hμ₂ K
    refine (measureReal_union_le E₁ E₂).trans ?_
    calc P_coup.real E₁ + P_coup.real E₂
        ≤ c₁ * α₁ ^ K + c₂ * α₂ ^ K := add_le_add hE₁ hE₂
      _ ≤ c₁ * α ^ K + c₂ * α ^ K := add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₁_pos.le (le_max_left _ _) K) hc₁_pos.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₂_pos.le (le_max_right _ _) K) hc₂_pos.le)
      _ = c * α ^ K := by ring
  let H := fun ω ↦ |G₁ ω - G₂ ω|
  have hH_int : Integrable H P_coup := (hG₁_int.sub hG₂_int).abs
  have hbad_pt : ∀ ω ∈ E_bad, H ω ≤ M * n := fun ω _ ↦ by
    rcases hF_bound n (fun i ↦ hmmObs φ₁ (Prod.map spliceAtMeeting id ω.1) i.1)
      (fun i ↦ hmmObs φ₂ (Prod.map spliceAtMeeting id ω.2) i.1) with ⟨h1_nn, h1_le⟩
    rcases hF_bound n (fun i ↦ hmmObs φ₁ (Prod.map (fun η t ↦ (η t).2) id ω.1) i.1)
      (fun i ↦ hmmObs φ₂ (Prod.map (fun η t ↦ (η t).2) id ω.2) i.1) with ⟨h2_nn, h2_le⟩
    change |F n (fun i ↦ hmmObs φ₁ (Prod.map spliceAtMeeting id ω.1) i.1)
      (fun i ↦ hmmObs φ₂ (Prod.map spliceAtMeeting id ω.2) i.1) -
      F n (fun i ↦ hmmObs φ₁ (Prod.map (fun η t ↦ (η t).2) id ω.1) i.1)
      (fun i ↦ hmmObs φ₂ (Prod.map (fun η t ↦ (η t).2) id ω.2) i.1)| ≤ M * n
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hgood_pt : ∀ ω ∈ E_badᶜ, H ω ≤ 2 * M * K := fun ω hω ↦ by
    have hnot₁ : ¬ ∀ t ≤ K, (ω.1.1 t).1 ≠ (ω.1.1 t).2 := fun h ↦ hω (Or.inl h)
    have hnot₂ : ¬ ∀ t ≤ K, (ω.2.1 t).1 ≠ (ω.2.1 t).2 := fun h ↦ hω (Or.inr h)
    push Not at hnot₁ hnot₂
    have hx_diff := card_filter_spliceAtMeeting_ne_le φ₁ ω.1 (n := n) hnot₁
    have hy_diff := card_filter_spliceAtMeeting_ne_le φ₂ ω.2 (n := n) hnot₂
    have hL := (hF_left n _ _ (fun i ↦ hmmObs φ₂ (Prod.map spliceAtMeeting id ω.2) i.1)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx_diff) hM)
    have hR := (hF_right n (fun i ↦ hmmObs φ₁ (Prod.map (fun η t ↦ (η t).2) id ω.1) i.1) _ _).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy_diff) hM)
    change |F n (fun i ↦ hmmObs φ₁ (Prod.map spliceAtMeeting id ω.1) i.1)
      (fun i ↦ hmmObs φ₂ (Prod.map spliceAtMeeting id ω.2) i.1) -
      F n (fun i ↦ hmmObs φ₁ (Prod.map (fun η t ↦ (η t).2) id ω.1) i.1)
      (fun i ↦ hmmObs φ₂ (Prod.map (fun η t ↦ (η t).2) id ω.2) i.1)| ≤ 2 * M * K
    calc |F n (fun i ↦ hmmObs φ₁ (Prod.map spliceAtMeeting id ω.1) i.1)
          (fun i ↦ hmmObs φ₂ (Prod.map spliceAtMeeting id ω.2) i.1) -
          F n (fun i ↦ hmmObs φ₁ (Prod.map (fun η t ↦ (η t).2) id ω.1) i.1)
          (fun i ↦ hmmObs φ₂ (Prod.map (fun η t ↦ (η t).2) id ω.2) i.1)|
        = |(F n _ _ - F n (fun i ↦ hmmObs φ₁ (Prod.map (fun η t ↦ (η t).2) id ω.1) i.1) _) +
            (F n (fun i ↦ hmmObs φ₁ (Prod.map (fun η t ↦ (η t).2) id ω.1) i.1) _ - F n _ _)| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ M * K + M * K := add_le_add hL hR
      _ = 2 * M * K := by ring
  have hint_bad : ∫ ω in E_bad, H ω ∂P_coup ≤ (M * n) * (c * α ^ K) := by
    have h1 := setIntegral_mono_on hH_int.integrableOn
      (integrable_const (M * n)).integrableOn hE_bad_meas hbad_pt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hP_bad (mul_nonneg hM (Nat.cast_nonneg n)))
  have hint_good : ∫ ω in E_badᶜ, H ω ∂P_coup ≤ 2 * M * K := by
    have h1 := setIntegral_mono_on hH_int.integrableOn
      (integrable_const (2 * M * K)).integrableOn hE_bad_meas.compl hgood_pt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity)
      ((measureReal_mono (Set.subset_univ _)).trans_eq (@probReal_univ _ _ P_coup hP_coup_prob)))
  have hint_total : ∫ ω, H ω ∂P_coup ≤ (M * n) * (c * α ^ K) + 2 * M * K := by
    rw [← integral_add_compl hE_bad_meas hH_int]; exact add_le_add hint_bad hint_good
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change |(∫ ω, Φ ω ∂((hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
      (hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂))) / n -
    (∫ ω, Φ ω ∂((hmmPathMeasure π₁ hπ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
      (hmmPathMeasure π₂ hπ₂ R₂ hR₂.isStochasticMatrix ν₂))) / n| ≤ _
  rw [hint₁, hint₂, ← sub_div, abs_div, abs_of_pos hn_pos, ← integral_sub hG₁_int hG₂_int]
  calc |∫ ω, (G₁ ω - G₂ ω) ∂P_coup| / n
      ≤ ((M * n) * (c * α ^ K) + 2 * M * K) / n :=
        div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hint_total) hn_pos.le
    _ = c * M * α ^ K + 2 * M * K / n := by
        rw [add_div, mul_comm M (n : ℝ), mul_assoc (n : ℝ) M _,
          mul_div_cancel_left₀ _ hn_pos.ne']; ring

/-- **$O(\sqrt{\log n / n})$ initial-law bias rate for two independent HMMs**. -/
theorem hmm_initial_law_bias_rate
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha] [DecidableEq Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredAperiodicStochastic R₁) (hR₂ : IsIrredAperiodicStochastic R₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (F : (n : ℕ) → (Fin n → Alpha) → (Fin n → Alpha) → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hF_bound : ∀ n x y, 0 ≤ F n x y ∧ F n x y ≤ M * n)
    (hF_left : ∀ n x x' y,
      |F n x y - F n x' y| ≤ M * ((Finset.univ.filter (fun i : Fin n ↦ x i ≠ x' i)).card : ℝ))
    (hF_right : ∀ n x y y',
      |F n x y - F n x y'| ≤ M * ((Finset.univ.filter (fun i : Fin n ↦ y i ≠ y' i)).card : ℝ)) :
    ∃ B₂ ≥ 0,
      ∀ (μ₁ : Z₁ → ℝ) (hμ₁ : IsProbDist μ₁) (μ₂ : Z₂ → ℝ) (hμ₂ : IsProbDist μ₂)
        {n : ℕ}, 2 ≤ n →
        |(∫ ω, F n (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1)
            ∂((hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
              (hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂))) / n -
         (∫ ω, F n (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1)
            ∂((hmmPathMeasure (stationaryDist R₁)
                (isProbDist_stationaryDist hR₁.toIsIrredStochastic)
                R₁ hR₁.isStochasticMatrix ν₁).prod
              (hmmPathMeasure (stationaryDist R₂)
                (isProbDist_stationaryDist hR₂.toIsIrredStochastic)
                R₂ hR₂.isStochasticMatrix ν₂))) / n| ≤
          B₂ * Real.sqrt (Real.log n / n) := by
  obtain ⟨c, hc_pos, α, ⟨hα_pos, hα_lt⟩, hbound⟩ :=
    hmm_initial_law_bias_bound hR₁ hR₂ (ν₁ := ν₁) (ν₂ := ν₂) hφ₁ hφ₂ F hM
      hF_bound hF_left hF_right
  have hneg_logα_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let B₂ : ℝ := c * M + 2 * M * ((-Real.log α)⁻¹ + 1)
  refine ⟨B₂, by positivity, fun μ₁ hμ₁ μ₂ hμ₂ {n} hn ↦ ?_⟩
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log n :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
      (lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9)
        (Real.log_le_log (by norm_num) hn_ge2))
  have hinv_le_sqrt : (n : ℝ)⁻¹ ≤ Real.sqrt (Real.log n / n) := by
    have hinv_le_log : (n : ℝ)⁻¹ ≤ Real.log n := by
      have h1 : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn_ge2
      have h2 : (1 / 2 : ℝ) < Real.log n :=
        lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9)
          (Real.log_le_log (by norm_num) hn_ge2)
      linarith
    have hsq : ((n : ℝ)⁻¹) ^ 2 ≤ Real.log n / n := by
      rw [sq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hinv_le_log (inv_nonneg.mpr hn_pos.le)
    exact (Real.sqrt_sq (inv_nonneg.mpr hn_pos.le)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hlog_div_le_sqrt : Real.log n / n ≤ Real.sqrt (Real.log n / n) := by
    have hlog_le_n : Real.log n ≤ n :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (sub_le_self _ zero_le_one)
    have hsq : (Real.log n / n) ^ 2 ≤ Real.log n / n := by
      rw [sq, div_mul_div_comm, div_le_div_iff₀ (mul_pos hn_pos hn_pos) hn_pos]
      nlinarith [mul_pos hlogn_pos hn_pos]
    exact (Real.sqrt_sq (div_nonneg hlogn_pos.le hn_pos.le)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  let K : ℕ := Nat.ceil (Real.log n / (-Real.log α))
  have hαK_le : α ^ K ≤ (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast α K, Real.rpow_def_of_pos hα_pos, ← Real.exp_log hn_pos,
      ← Real.exp_neg (Real.log n), Real.exp_le_exp]
    have h1 : Real.log n ≤ (K : ℝ) * (-Real.log α) :=
      (div_le_iff₀ hneg_logα_pos).mp (Nat.le_ceil _)
    linarith
  have hK_div_le : (K : ℝ) / n ≤ ((-Real.log α)⁻¹ + 1) * Real.sqrt (Real.log n / n) := by
    have hK_lt : (K : ℝ) < Real.log n / (-Real.log α) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogn_pos.le hneg_logα_pos.le)
    calc (K : ℝ) / n
        ≤ (Real.log n / (-Real.log α) + 1) / n := div_le_div_of_nonneg_right hK_lt.le hn_pos.le
      _ = (-Real.log α)⁻¹ * (Real.log n / n) + (n : ℝ)⁻¹ := by
          rw [add_div, div_div, mul_comm (-Real.log α) (n : ℝ), ← div_div, one_div]; ring
      _ ≤ (-Real.log α)⁻¹ * Real.sqrt (Real.log n / n) + Real.sqrt (Real.log n / n) :=
          add_le_add (mul_le_mul_of_nonneg_left hlog_div_le_sqrt (inv_pos.mpr hneg_logα_pos).le)
            hinv_le_sqrt
      _ = ((-Real.log α)⁻¹ + 1) * Real.sqrt (Real.log n / n) := by ring
  refine (hbound μ₁ hμ₁ μ₂ hμ₂ hn1 K).trans ?_
  calc c * M * α ^ K + 2 * M * K / n
      = c * M * α ^ K + 2 * M * ((K : ℝ) / n) := by ring
    _ ≤ c * M * Real.sqrt (Real.log n / n) +
          2 * M * (((-Real.log α)⁻¹ + 1) * Real.sqrt (Real.log n / n)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hαK_le.trans hinv_le_sqrt) (mul_nonneg hc_pos.le hM))
          (mul_le_mul_of_nonneg_left hK_div_le (by positivity))
    _ = B₂ * Real.sqrt (Real.log n / n) := by dsimp [B₂]; ring

end CouplingAndBiasBounds

end Papers.arxiv_2609_21985
