module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Papers.arxiv_2607_07572.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.MachineLearning.PACLearning.Realizable
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Sample-Complexity Lower Bounds Transferred to Quantum Learners

This module formalizes Section 2 (`main.tex:119-126`), showing that every quantum PAC learner
induces a randomized classical PAC learner on any finite subdomain, transferring the
Ehrenfeucht–Haussler–Kearns–Valiant (`Ω(d / ε)`) and nontrivial confidence (`Ω(ln(1 / δ) / ε)`)
lower bounds to `quantumSampleComplexity`.

## Main results

* `vcDim_lower_bound_of_isQuantumPACLearnerFor`: for `0 < ε ≤ 1 / 8`, `0 < δ < 1 / 14`, and
  any shattered finite set `W`, `|W| ≤ 32 * ε * t + 1`.
* `hasFiniteVCDim_of_isQuantumPACLearnable`: every quantum PAC-learnable concept class has
  finite VC-dimension (`main.tex:125`).
* `nontrivial_log_lower_bound_of_isQuantumPACLearnerFor`: for any nontrivial concept class `C`,
  `0 < ε ≤ 1 / 8`, and `0 < δ < 1 / 2`, `ln(1 / (2 δ)) / (5 ε) ≤ t`.
* `classical_sample_complexity_lower_bound`: combined classical lower bound (`main.tex:122`)
  `(1 / 128) * (evcDim C + ln(1 / δ)) / ε ≤ t_{Q, C}(ε, δ)` for nontrivial `C`, `ε ≤ 1 / 8`,
  and `δ ≤ 1 / 100`.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset MeasureTheory Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Hermitian vanishing from pure-state expectations -/

private theorem eq_zero_of_hermitian_re_trace_pureState_eq_zero {κ : Type*} [Fintype κ]
    {H : Matrix κ κ ℂ} (hH : H.IsHermitian)
    (h0 : ∀ v : EuclideanSpace ℂ κ, ‖v‖ = 1 → (H * pureState v).trace.re = 0) : H = 0 := by
  classical
  have heig : ∀ i : κ, hH.eigenvalues i = 0 := by
    intro i
    let v : EuclideanSpace ℂ κ := hH.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hmv : H *ᵥ v.ofLp = (hH.eigenvalues i : ℂ) • v.ofLp := by
      simpa [v] using hH.mulVec_eigenvectorBasis i
    have htr : (H * pureState v).trace = (hH.eigenvalues i : ℂ) := by
      have hp : pureState v = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
        ext a b; simp [pureState_apply, vecMulVec_apply]
      rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, hmv, dotProduct_comm,
        dotProduct_smul, smul_eq_mul]
      have hdot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h1 : inner ℂ v v = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
        rw [hv, Complex.ofReal_one, one_pow] at h1
        have h2 : star v.ofLp ⬝ᵥ v.ofLp = inner ℂ v v := by
          rw [PiLp.inner_apply, dotProduct]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.star_apply, RCLike.inner_apply, Complex.star_def, mul_comm]
        rw [h2, h1]
      rw [hdot, mul_one]
    have hre := h0 v hv
    rw [htr, Complex.ofReal_re] at hre
    exact hre
  rw [hH.spectral_theorem]
  have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix κ κ ℂ) = 0 := by
    ext i j; simp [diagonal_apply, heig]
  rw [hdiag, map_zero]

/-! ### Coarse-graining a `QuantumLearner` to a finite subdomain `W` -/

private noncomputable def restrictToFinsetPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {t : ℕ}
    (L : QuantumLearner X t) (W : Finset X) :
    POVM (W → Bool) (Fin t → ι × Bool) := by
  classical
  let S : (W → Bool) → Set L.Outcome := fun g => {ω | ∀ x : W, L.decode ω x.1 = g x}
  have hS_meas : ∀ g, MeasurableSet (S g) := fun g => by
    have heq : S g = ⋂ x : W, {ω : L.Outcome | L.decode ω x.1 = g x} := by
      ext ω; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun x => (L.measurable_eval x.1) (measurableSet_singleton (g x))
  refine
    { effect := fun g => L.effect (S g)
      posSemidef := fun g => L.effect_posSemidef (S g) (hS_meas g)
      sum_effect := ?_ }
  -- Show `∑ g, L.effect (S g) = 1` via pure-state traces.
  have hH_herm : ((∑ g : W → Bool, L.effect (S g)) - 1).IsHermitian :=
    (posSemidef_sum Finset.univ fun g _ => L.effect_posSemidef (S g) (hS_meas g)).isHermitian.sub
      isHermitian_one
  have hH_zero : (∑ g : W → Bool, L.effect (S g)) - 1 = 0 := by
    refine eq_zero_of_hermitian_re_trace_pureState_eq_zero hH_herm fun v hv => ?_
    have hρ : IsDensityMatrix (pureState v) := isDensityMatrix_pureState hv
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
      Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, hρ.trace_eq_one, Complex.one_re]
    have hterm : ∀ g : W → Bool, (L.effect (S g) * pureState v).trace.re =
        (L.prob (pureState v) hρ (S g)).toReal := fun g =>
      (L.prob_eq_trace (pureState v) hρ (S g) (hS_meas g)).symm
    simp_rw [hterm]
    have hne : ∀ g ∈ (Finset.univ : Finset (W → Bool)), L.prob (pureState v) hρ (S g) ≠ ⊤ :=
      fun g _ => measure_ne_top _ _
    rw [← ENNReal.toReal_sum hne]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (W → Bool))) S := by
      intro g₁ _ g₂ _ hne'
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne' (funext fun x => (h1 x).symm.trans (h2 x))
    rw [← measure_biUnion_finset hdisj (fun g _ => hS_meas g)]
    have hunion : (⋃ g ∈ (Finset.univ : Finset (W → Bool)), S g) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true]
      exact ⟨fun x => L.decode ω x.1, trivial, fun _ => rfl⟩
    rw [hunion, measure_univ, ENNReal.toReal_one, sub_self]
  exact sub_eq_zero.mp hH_zero

private theorem restrictToFinsetPOVM_densityProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {t : ℕ}
    (L : QuantumLearner X t) (W : Finset X)
    {ρ : Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (g : W → Bool) :
    (restrictToFinsetPOVM L W).densityProb ρ g =
      (L.prob ρ hρ {ω | ∀ x : W, L.decode ω x.1 = g x}).toReal := by
  classical
  have hmeas : MeasurableSet {ω : L.Outcome | ∀ x : W, L.decode ω x.1 = g x} := by
    have heq : {ω : L.Outcome | ∀ x : W, L.decode ω x.1 = g x} =
        ⋂ x : W, {ω : L.Outcome | L.decode ω x.1 = g x} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun x => (L.measurable_eval x.1) (measurableSet_singleton (g x))
  rw [restrictToFinsetPOVM, POVM.densityProb, ← L.prob_eq_trace ρ hρ _ hmeas]

/-! ### Reducing a finite `POVM` on `W` to a randomized classical learner `IsRPACLearnerFor` -/

/-- Pure product density matrix for a classical labeled sample `S : Fin t → W × Bool`. -/
private noncomputable def samplePureState {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    {W : Finset X} {t : ℕ} (S : LabeledSample (↑W : Set X) Bool t) :
    Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ :=
  fun u v => ∏ j : Fin t, (pureState (S j).1.1.1 ⊗ₖ pureState (ketBool (S j).2)) (u j) (v j)

private theorem isDensityMatrix_samplePureState {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    {W : Finset X} {t : ℕ} (S : LabeledSample (↑W : Set X) Bool t) :
    IsDensityMatrix (samplePureState S) := by
  let ψ : EuclideanSpace ℂ (Fin t → ι × Bool) :=
    WithLp.toLp 2 fun u => ∏ j : Fin t, (S j).1.1.1.ofLp (u j).1 * (ketBool (S j).2).ofLp (u j).2
  have hps : samplePureState S = pureState ψ := by
    ext u v
    simp only [samplePureState, pureState_apply, ψ, Matrix.kroneckerMap_apply, star_prod, star_mul']
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  have hnorm : ‖ψ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
    have hterm : ∀ u : Fin t → ι × Bool, ‖ψ.ofLp u‖ ^ 2 =
        ∏ j : Fin t, (‖(S j).1.1.1.ofLp (u j).1‖ ^ 2 * ‖(ketBool (S j).2).ofLp (u j).2‖ ^ 2) := by
      intro u
      simp only [ψ, norm_prod, norm_mul]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => mul_pow _ _ 2
    simp_rw [hterm]
    have h1 := (Fintype.prod_sum (fun (j : Fin t) (p : ι × Bool) =>
      ‖(S j).1.1.1.ofLp p.1‖ ^ 2 * ‖(ketBool (S j).2).ofLp p.2‖ ^ 2)).symm
    rw [h1]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fintype.sum_prod_type]
    have h2 : ∑ i : ι, ∑ b : Bool,
        ‖(S j).1.1.1.ofLp i‖ ^ 2 * ‖(ketBool (S j).2).ofLp b‖ ^ 2 =
        (∑ i : ι, ‖(S j).1.1.1.ofLp i‖ ^ 2) * (∑ b : Bool, ‖(ketBool (S j).2).ofLp b‖ ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [h2, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
      hX (S j).1.1.1 (S j).1.1.2, norm_ketBool]
    norm_num
  rw [hps]
  exact isDensityMatrix_pureState hnorm

/-- Mixture of `samplePureState S` over i.i.d. draws from `(P, c)` equals `(σ_D^c)^{⊗t}`. -/
private theorem sum_samplePureState_eq_matrixTensorPower {ι : Type*}
    {X : Set (EuclideanSpace ℂ ι)} {W : Finset X} {t : ℕ}
    (D : FinDist X) (hD_supp : D.supp ⊆ W) (c : X → Bool) :
    (∑ S : LabeledSample (↑W : Set X) Bool t,
      (∏ j : Fin t, if (S j).2 = c (S j).1.1 then D.prob (S j).1.1 else 0) •
        samplePureState S) =
      matrixTensorPower t (exampleState D c) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, samplePureState, matrixTensorPower_apply,
    Complex.real_smul]
  have h1 : ∀ S : LabeledSample (↑W : Set X) Bool t,
      ((∏ j : Fin t, if (S j).2 = c (S j).1.1 then D.prob (S j).1.1 else 0 : ℝ) : ℂ) *
        (∏ j : Fin t, (pureState (S j).1.1.1 ⊗ₖ pureState (ketBool (S j).2)) (u j) (v j)) =
      ∏ j : Fin t,
        (((if (S j).2 = c (S j).1.1 then D.prob (S j).1.1 else 0 : ℝ) : ℂ) *
          (pureState (S j).1.1.1 ⊗ₖ pureState (ketBool (S j).2)) (u j) (v j)) := fun S => by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps : (∑ S : LabeledSample (↑W : Set X) Bool t,
      ∏ j : Fin t, (((if (S j).2 = c (S j).1.1 then D.prob (S j).1.1 else 0 : ℝ) : ℂ) *
        (pureState (S j).1.1.1 ⊗ₖ pureState (ketBool (S j).2)) (u j) (v j))) =
      ∏ j : Fin t, ∑ p : (↑W : Set X) × Bool,
        (((if p.2 = c p.1.1 then D.prob p.1.1 else 0 : ℝ) : ℂ) *
          (pureState p.1.1.1 ⊗ₖ pureState (ketBool p.2)) (u j) (v j)) :=
    (Fintype.prod_sum (fun (j : Fin t) (p : (↑W : Set X) × Bool) =>
      (((if p.2 = c p.1.1 then D.prob p.1.1 else 0 : ℝ) : ℂ) *
        (pureState p.1.1.1 ⊗ₖ pureState (ketBool p.2)) (u j) (v j)))).symm
  rw [hps]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [exampleState_eq_sum_of_subset D hD_supp c, Matrix.sum_apply, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool]
  cases hc : c w.1 <;> simp [Complex.real_smul]

/-- **EHKV VC-dimension lower bound for quantum learners** (`main.tex:122-125`):
if `C` shatters a finite set `W : Finset X` and admits an `(ε, δ)`-quantum PAC learner with `t`
samples (`0 < ε ≤ 1 / 8`, `0 < δ < 1 / 14`), then `|W| ≤ 32 * ε * t + 1`. -/
theorem vcDim_lower_bound_of_isQuantumPACLearnerFor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} {W : Finset X} (hW : SetShatters C ↑W)
    {t : ℕ} {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 14)
    (hlearn : IsQuantumPACLearnerFor hX t ε δ C) :
    (W.card : ℝ) ≤ 32 * ε * (t : ℝ) + 1 := by
  classical
  obtain ⟨L, hL⟩ := isQuantumPACLearnerFor_iff.mp hlearn
  let M : POVM (W → Bool) (Fin t → ι × Bool) := restrictToFinsetPOVM L W
  -- Equip `↑W` with the discrete measurable space.
  let _ : MeasurableSpace (↑W : Set X) := ⊤
  have : MeasurableSingletonClass (↑W : Set X) := ⟨fun _ => trivial⟩
  -- Enumerate `W → Bool` as `Fin K` (`K ≥ 1`).
  let K : ℕ := Fintype.card (W → Bool)
  have hK_pos : 0 < K := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  let e : (W → Bool) ≃ Fin K := Fintype.equivFin (W → Bool)
  -- Inverse-CDF randomized learner on `(ℝ, volume.restrict (Set.Ico 0 1))`.
  let Q : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  let pS : LabeledSample (↑W : Set X) Bool t → Fin K → ℝ :=
    fun S k => M.densityProb (samplePureState S) (e.symm k)
  let cum : LabeledSample (↑W : Set X) Bool t → Fin K → ℝ :=
    fun S k => ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < k.1), pS S j
  let A : ℝ → Learner (↑W : Set X) Bool t := fun ω S =>
    if h : ∃ k : Fin K, cum S k ≤ ω ∧ ω < cum S k + pS S k
    then e.symm h.choose
    else fun _ => false
  -- Verify inverse-CDF measure identity for every fixed `S` and every subset `B` of `W → Bool`.
  have hQ_hit : ∀ (S : LabeledSample (↑W : Set X) Bool t) (B : Set (W → Bool)),
      Q {ω : ℝ | A ω S ∈ B} =
        ∑ k : Fin K, if e.symm k ∈ B then ENNReal.ofReal (pS S k) else 0 := by
    intro S B
    have hρS := isDensityMatrix_samplePureState hX S
    have hp_nn : ∀ k : Fin K, 0 ≤ pS S k := fun k => M.densityProb_nonneg hρS.posSemidef _
    have hp_sum : ∑ k : Fin K, pS S k = 1 := by
      have h1 := M.sum_densityProb (samplePureState S)
      rw [hρS.trace_eq_one, Complex.one_re] at h1
      rw [← h1]
      exact e.symm.sum_comp (M.densityProb (samplePureState S))
    have hcum_step : ∀ (k₁ k₂ : Fin K), k₁.1 < k₂.1 → cum S k₁ + pS S k₁ ≤ cum S k₂ := by
      intro k₁ k₂ hlt
      have hsub : insert k₁ (Finset.univ.filter fun j : Fin K => j.1 < k₁.1) ⊆
          Finset.univ.filter fun j : Fin K => j.1 < k₂.1 := by
        intro j hj
        rw [Finset.mem_insert] at hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        rcases hj with rfl | hj'
        · exact hlt
        · exact (Finset.mem_filter.mp hj').2.trans hlt
      have hnot : k₁ ∉ Finset.univ.filter (fun j : Fin K => j.1 < k₁.1) := by simp
      have hsum_ins := Finset.sum_insert (f := pS S) hnot
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hp_nn j
      dsimp only [cum]
      linarith
    have hcum_nn : ∀ k : Fin K, 0 ≤ cum S k := fun k =>
      Finset.sum_nonneg fun j _ => hp_nn j
    have hcum_le1 : ∀ k : Fin K, cum S k + pS S k ≤ 1 := by
      intro k
      have hnot : k ∉ Finset.univ.filter (fun j : Fin K => j.1 < k.1) := by simp
      have hle : cum S k + pS S k ≤ ∑ j : Fin K, pS S j := by
        have h1 : cum S k + pS S k =
            ∑ j ∈ insert k (Finset.univ.filter fun j : Fin K => j.1 < k.1), pS S j := by
          rw [Finset.sum_insert hnot]; ring
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg hp_nn
      linarith
    let J : Fin K → Set ℝ := fun k => Set.Ico (cum S k) (cum S k + pS S k)
    have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · linarith [h1.2, h2.1, hcum_step k₁ k₂ hlt]
      · linarith [h2.2, h1.1, hcum_step k₂ k₁ hgt]
    have hJ_sub : ∀ k : Fin K, J k ⊆ Set.Ico (0 : ℝ) 1 := fun k ω hω =>
      ⟨(hcum_nn k).trans hω.1, hω.2.trans_le (hcum_le1 k)⟩
    have hJ_cover : (⋃ k : Fin K, J k) = Set.Ico (0 : ℝ) 1 := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset hJ_sub
      · intro ω ⟨hω0, hω1⟩
        -- Let `k` be the largest index with `cum S k ≤ ω`.
        let T := Finset.univ.filter fun k : Fin K => cum S k ≤ ω
        have h0mem : ⟨0, hK_pos⟩ ∈ T := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, cum]
          have hemp : Finset.univ.filter (fun j : Fin K => j.1 < 0) = ∅ := by
            ext j; simp
          rw [hemp, Finset.sum_empty]; exact hω0
        obtain ⟨k, hkT, hkmax⟩ := T.exists_max_image Fin.val ⟨⟨0, hK_pos⟩, h0mem⟩
        have hkle : cum S k ≤ ω := (Finset.mem_filter.mp hkT).2
        refine Set.mem_iUnion.mpr ⟨k, hkle, ?_⟩
        by_cases hlast : k.1 + 1 < K
        · let k' : Fin K := ⟨k.1 + 1, hlast⟩
          have hk'not : k' ∉ T := fun h => by
            have := hkmax k' h
            dsimp [k'] at this; omega
          have hlt : ω < cum S k' := by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk'not
            exact hk'not
          have hcum_eq : cum S k' = cum S k + pS S k := by
            have hfilt : Finset.univ.filter (fun j : Fin K => j.1 < k'.1) =
                insert k (Finset.univ.filter fun j : Fin K => j.1 < k.1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                k']; constructor
              · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
                · exact Or.inr h1
                · exact Or.inl (Fin.ext h2)
              · rintro (rfl | h) <;> omega
            have hnot : k ∉ Finset.univ.filter (fun j : Fin K => j.1 < k.1) := by simp
            dsimp only [cum]
            rw [hfilt, Finset.sum_insert hnot]; ring
          linarith
        · have hfull : insert k (Finset.univ.filter fun j : Fin K => j.1 < k.1) = Finset.univ := by
            ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            by_cases hj : j.1 < k.1
            · exact Or.inr hj
            · exact Or.inl (Fin.ext (by have := j.2; omega))
          have hnot : k ∉ Finset.univ.filter (fun j : Fin K => j.1 < k.1) := by simp
          have h1 : cum S k + pS S k = 1 := by
            rw [← hp_sum, ← hfull, Finset.sum_insert hnot]; dsimp only [cum]; ring
          linarith
    have hA_on : ∀ (k : Fin K) {ω : ℝ}, ω ∈ J k → A ω S = e.symm k := by
      intro k ω hω
      have hex : ∃ k' : Fin K, cum S k' ≤ ω ∧ ω < cum S k' + pS S k' := ⟨k, hω⟩
      have hch : hex.choose = k := by
        by_contra hne
        exact Set.disjoint_left.mp (hJ_disj hne) hex.choose_spec hω
      dsimp only [A]
      rw [dite_eq_left hex, hch]
    -- Compute `Q {ω | A ω S ∈ B}` by intersecting with `Ico 0 1 = ⋃ k, J k`.
    have hinter : {ω : ℝ | A ω S ∈ B} ∩ Set.Ico (0 : ℝ) 1 =
        ⋃ k ∈ (Finset.univ.filter fun k : Fin K => e.symm k ∈ B), J k := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hB, hI⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hJ_cover.symm ▸ hI)
        exact ⟨k, by rwa [← hA_on k hk], hk⟩
      · rintro ⟨k, hkB, hk⟩
        exact ⟨by rwa [hA_on k hk], hJ_sub k hk⟩
    rw [Measure.restrict_apply' measurableSet_Ico, hinter,
      measure_biUnion_finset (fun k₁ _ k₂ _ hne => hJ_disj hne) (fun _ _ => measurableSet_Ico)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [J, Real.volume_Ico, add_sub_cancel_left]
  -- Build `IsRPACLearnerFor t ε' δ' (restrictDomain C ↑W) (realizableDistributions ...)`.
  let ε' : Set.Ioo (0 : ℝ≥0) 1 := ⟨⟨ε, hε0.le⟩, hε0, by
    change ε < 1; linarith⟩
  let δ' : Set.Ioo (0 : ℝ≥0) 1 := ⟨⟨δ, hδ0.le⟩, hδ0, by
    change δ < 1; linarith⟩
  have hRPAC : IsRPACLearnerFor t ε' δ' (restrictDomain C ↑W)
      (realizableDistributions (restrictDomain C ↑W)) := by
    refine ⟨ℝ, inferInstance, Q, hQ_prob, A, fun D hD_prob hD_real => ?_⟩
    obtain ⟨cW, hcW, hc_err⟩ := hD_real
    obtain ⟨c, hcC, rfl⟩ := mem_restrictDomain.mp hcW
    have hopt0 : optimalError D (restrictDomain C ↑W) = 0 :=
      IsRealizableBy.optimalError_eq_zero
        ⟨fun w => c w.1, mem_restrictDomain.mpr ⟨c, hcC, rfl⟩, hc_err⟩
    rw [hopt0, zero_add]
    -- Measurability of the failure event in `ω`: it is a finite sum of indicator sets.
    have hA_meas_event : ∀ (S : LabeledSample (↑W : Set X) Bool t),
        MeasurableSet {ω : ℝ | (↑ε'.val : ℝ≥0∞) < error D (A ω S)} := by
      intro S
      let B : Set (W → Bool) := {g | (↑ε'.val : ℝ≥0∞) < error D g}
      -- `{ω | A ω S ∈ B}` is a finite union of `Ico` intervals (plus possibly `Icoᶜ`).
      have hpiece : ∀ k : Fin K, MeasurableSet {ω : ℝ | cum S k ≤ ω ∧ ω < cum S k + pS S k} :=
        fun _ => measurableSet_Ico
      have hfun_meas : Measurable (fun ω : ℝ => A ω S) := by
        -- On a finite target type with discrete measurable space, check preimages of singletons.
        have hsing : ∀ g : W → Bool, MeasurableSet ((fun ω : ℝ => A ω S) ⁻¹' {g}) := fun g => by
          have hpre : (fun ω : ℝ => A ω S) ⁻¹' {g} =
              (⋃ k ∈ (Finset.univ.filter fun k : Fin K => e.symm k = g),
                Set.Ico (cum S k) (cum S k + pS S k)) ∪
              (if g = (fun _ => false) then (⋃ k : Fin K, Set.Ico (cum S k) (cum S k + pS S k))ᶜ
                else ∅) := by
            have hρS := isDensityMatrix_samplePureState hX S
            have hp_nn : ∀ k : Fin K, 0 ≤ pS S k := fun k => M.densityProb_nonneg hρS.posSemidef _
            have hcum_step : ∀ (k₁ k₂ : Fin K), k₁.1 < k₂.1 → cum S k₁ + pS S k₁ ≤ cum S k₂ := by
              intro k₁ k₂ hlt
              have hsub : insert k₁ (Finset.univ.filter fun j : Fin K => j.1 < k₁.1) ⊆
                  Finset.univ.filter fun j : Fin K => j.1 < k₂.1 := by
                intro j hj
                rw [Finset.mem_insert] at hj
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ j, ?_⟩
                rcases hj with rfl | hj'
                · exact hlt
                · exact (Finset.mem_filter.mp hj').2.trans hlt
              have hnot : k₁ ∉ Finset.univ.filter (fun j : Fin K => j.1 < k₁.1) := by simp
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hp_nn j
              have hsum_ins := Finset.sum_insert (f := pS S) hnot
              dsimp only [cum]; linarith
            ext ω
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion,
              Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hex : ∃ k : Fin K, cum S k ≤ ω ∧ ω < cum S k + pS S k
            · dsimp only [A]
              rw [dite_eq_left hex]
              constructor
              · intro h
                left
                exact ⟨hex.choose, h, hex.choose_spec⟩
              · rintro (⟨k, hk, hωk⟩ | hright)
                · have hch : hex.choose = k := by
                    by_contra hne
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                    · linarith [hex.choose_spec.2, hωk.1, hcum_step hex.choose k hlt]
                    · linarith [hωk.2, hex.choose_spec.1, hcum_step k hex.choose hgt]
                  rw [hch]; exact hk
                · by_cases hgf : g = fun _ => false
                  · rw [ite_eq_left hgf] at hright
                    exact absurd hex (by simpa [Set.mem_compl_iff, Set.mem_iUnion] using hright)
                  · rw [ite_eq_right hgf] at hright; exact nomatch hright
            · dsimp only [A]
              rw [dite_eq_right hex]
              constructor
              · intro h
                rw [Set.mem_singleton_iff] at h
                right
                simp only [h.symm]
                simpa [Set.mem_compl_iff, Set.mem_iUnion] using hex
              · rintro (⟨k, _, hωk⟩ | hright)
                · exact absurd ⟨k, hωk⟩ hex
                · by_cases hgf : g = fun _ => false
                  · exact hgf.symm
                  · rw [ite_eq_right hgf] at hright; exact nomatch hright
          rw [hpre]
          refine (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico).union ?_
          split_ifs
          · exact (MeasurableSet.iUnion fun _ => measurableSet_Ico).compl
          · exact MeasurableSet.empty
        intro U _
        have hU : (fun ω : ℝ => A ω S) ⁻¹' U = ⋃ g ∈ U, (fun ω : ℝ => A ω S) ⁻¹' {g} := by
          ext ω; simp
        rw [hU]
        exact MeasurableSet.biUnion (Set.to_countable U) fun g _ => hsing g
      exact hfun_meas (t := {g | (↑ε'.val : ℝ≥0∞) < error D g}) MeasurableSet.of_discrete
    -- Expand `Measure.pi (fun _ => D) {S | ...}` as a finite sum over `S`.
    have hpi_expand : ∀ ω : ℝ,
        (Measure.pi fun _ : Fin t => D)
          {S : LabeledSample (↑W : Set X) Bool t | (↑ε'.val : ℝ≥0∞) < error D (A ω S)} =
        ∑ S : LabeledSample (↑W : Set X) Bool t,
          if (↑ε'.val : ℝ≥0∞) < error D (A ω S) then (∏ j : Fin t, D {S j}) else 0 := by
      intro ω
      have hdisj : Set.PairwiseDisjoint
          (↑(Finset.univ : Finset (LabeledSample (↑W : Set X) Bool t)))
          (fun S => if (↑ε'.val : ℝ≥0∞) < error D (A ω S) then ({S} : Set _) else ∅) := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun]
        split_ifs <;> simp [hne]
      have hu : {S : LabeledSample (↑W : Set X) Bool t | (↑ε'.val : ℝ≥0∞) < error D (A ω S)} =
          ⋃ S ∈ (Finset.univ : Finset (LabeledSample (↑W : Set X) Bool t)),
            if (↑ε'.val : ℝ≥0∞) < error D (A ω S) then ({S} : Set _) else ∅ := by
        ext S; simp
      conv_lhs => rw [hu]
      rw [measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [← Set.univ_pi_singleton, Measure.pi_pi]
      · simp
    simp_rw [hpi_expand]
    have hmeas_sum : Measurable fun ω : ℝ =>
        ∑ S : LabeledSample (↑W : Set X) Bool t,
          if (↑ε'.val : ℝ≥0∞) < error D (A ω S) then (∏ j : Fin t, D {S j}) else 0 :=
      Finset.measurable_sum _ fun S _ =>
        Measurable.ite (hA_meas_event S) measurable_const measurable_const
    refine ⟨hmeas_sum.aemeasurable, ?_⟩
    rw [MeasureTheory.lintegral_finsetSum _ (fun S _ =>
      Measurable.ite (hA_meas_event S) measurable_const measurable_const)]
    have hterm_int : ∀ S : LabeledSample (↑W : Set X) Bool t,
        ∫⁻ ω, (if (↑ε'.val : ℝ≥0∞) < error D (A ω S) then ∏ j : Fin t, D {S j} else 0) ∂Q =
          (∏ j : Fin t, D {S j}) *
            Q {ω : ℝ | A ω S ∈ {g : W → Bool | (↑ε'.val : ℝ≥0∞) < error D g}} := by
      intro S
      have heq : (fun ω : ℝ =>
          if (↑ε'.val : ℝ≥0∞) < error D (A ω S) then ∏ j : Fin t, D {S j} else 0) =
          {ω : ℝ | (↑ε'.val : ℝ≥0∞) < error D (A ω S)}.indicator
            (fun _ => ∏ j : Fin t, D {S j}) := by
        funext ω; rw [Set.indicator_apply]; rfl
      rw [heq, lintegral_indicator (hA_meas_event S), setLIntegral_const]
      rfl
    simp_rw [hterm_int, hQ_hit]
    -- Define the lifted `FinDist X` supported on `W`.
    have hD_off : ∀ w : (↑W : Set X), D {(w, !c w.1)} = 0 := by
      intro w
      have hsub : ({(w, !c w.1)} : Set ((↑W : Set X) × Bool)) ⊆ {p | c p.1.1 ≠ p.2} := by
        rintro p rfl; simp
      exact measure_mono_null hsub hc_err
    have hD_sum1 : ∑ w : (↑W : Set X), (D {(w, c w.1)}).toReal = 1 := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ((↑W : Set X) × Bool)))
          (fun p => ({p} : Set ((↑W : Set X) × Bool))) := by
        intro p₁ _ p₂ _ hne; simp [Function.onFun, hne]
      have hunion : (⋃ p ∈ (Finset.univ : Finset ((↑W : Set X) × Bool)),
          ({p} : Set ((↑W : Set X) × Bool))) = Set.univ := by ext p; simp
      have htot : ∑ p : (↑W : Set X) × Bool, D {p} = 1 := by
        rw [← measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete), hunion,
          measure_univ]
      rw [Fintype.sum_prod_type] at htot
      have htot2 : ∑ w : (↑W : Set X), D {(w, c w.1)} = 1 := by
        rw [← htot]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_bool]
        cases hcw : c w.1
        · have h0 := hD_off w; rw [hcw] at h0; simp only [Bool.not_false] at h0; simp [h0]
        · have h0 := hD_off w; rw [hcw] at h0; simp only [Bool.not_true] at h0; simp [h0]
      rw [← ENNReal.toReal_sum (fun w _ => measure_ne_top D _), htot2, ENNReal.toReal_one]
    let D_X : FinDist X := FinDist.ofFinsetWeights W
      (fun x => if hx : x ∈ W then (D {(⟨x, hx⟩, c x)}).toReal else 0)
      (fun x _ => by
        by_cases hx : x ∈ W
        · rw [dite_eq_left hx]; exact ENNReal.toReal_nonneg
        · rw [dite_eq_right hx])
      (by
        rw [← Finset.sum_coe_sort W]
        simpa [Subtype.coe_prop] using hD_sum1)
    have hDX_supp : D_X.supp ⊆ W := FinDist.ofFinsetWeights_supp_subset _ _
    have hDX_prob : ∀ w : (↑W : Set X), D_X.prob w.1 = (D {(w, c w.1)}).toReal := fun w => by
      dsimp only [D_X]
      have hw : w.1 ∈ W := Finset.mem_coe.mp w.2
      rw [FinDist.ofFinsetWeights_prob, ite_eq_left hw, dite_eq_left hw]
    -- Show `error D g = ENNReal.ofReal (D_X.conceptDist g_ext c)` for every `g : W → Bool`.
    have herr_eq : ∀ g : W → Bool,
        error D g = ENNReal.ofReal (∑ w : (↑W : Set X),
          if g w ≠ c w.1 then D_X.prob w.1 else 0) := by
      intro g
      change D {p : (↑W : Set X) × Bool | g p.1 ≠ p.2} = _
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ((↑W : Set X) × Bool)))
          (fun p : (↑W : Set X) × Bool => if g p.1 ≠ p.2 then ({p} : Set _) else ∅) := by
        intro p₁ _ p₂ _ hne; rw [Function.onFun]; split_ifs <;> simp [hne]
      have hu : {p : (↑W : Set X) × Bool | g p.1 ≠ p.2} =
          ⋃ p ∈ (Finset.univ : Finset ((↑W : Set X) × Bool)),
            if g p.1 ≠ p.2 then ({p} : Set _) else ∅ := by ext p; simp
      rw [hu, measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete),
        Fintype.sum_prod_type,
        ENNReal.ofReal_sum_of_nonneg (fun w _ => by
          split_ifs <;> [exact D_X.prob_nonneg _; exact le_rfl])]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_bool, hDX_prob w]
      cases hcw : c w.1 <;> cases hgw : g w
      · have h0 := hD_off w; rw [hcw] at h0; simp only [Bool.not_false] at h0; simp [h0]
      · simp [ENNReal.ofReal_toReal (measure_ne_top D _)]
      · simp [ENNReal.ofReal_toReal (measure_ne_top D _)]
      · have h0 := hD_off w; rw [hcw] at h0; simp only [Bool.not_true] at h0; simp [h0]
    -- Identify `D {S j}` with `ENNReal.ofReal (if (S j).2 = c (S j).1.1 then D_X.prob _ else 0)`.
    have hD_sing : ∀ p : (↑W : Set X) × Bool,
        D {p} = ENNReal.ofReal (if p.2 = c p.1.1 then D_X.prob p.1.1 else 0) := by
      rintro ⟨w, b⟩
      cases hb : b <;> cases hcw : c w.1
      · simp [hDX_prob w, ENNReal.ofReal_toReal (measure_ne_top D _), hcw]
      · have h0 := hD_off w; rw [hcw] at h0; simpa using h0
      · have h0 := hD_off w; rw [hcw] at h0; simpa using h0
      · simp [hDX_prob w, ENNReal.ofReal_toReal (measure_ne_top D _), hcw]
    -- Collapse the double sum via linearity of `M.densityProb` and `sum_samplePureState`.
    have hsum_collapse : (∑ S : LabeledSample (↑W : Set X) Bool t,
        (∏ j : Fin t, D {S j}) *
          ∑ k : Fin K, if (↑ε'.val : ℝ≥0∞) < error D (e.symm k) then
            ENNReal.ofReal (pS S k) else 0) =
        ENNReal.ofReal (∑ g : W → Bool,
          if ε < ∑ w : (↑W : Set X), if g w ≠ c w.1 then D_X.prob w.1 else 0
          then M.densityProb (matrixTensorPower t (exampleState D_X c)) g else 0) := by
      have hprod_ofReal : ∀ S : LabeledSample (↑W : Set X) Bool t,
          (∏ j : Fin t, D {S j}) =
            ENNReal.ofReal (∏ j : Fin t,
              if (S j).2 = c (S j).1.1 then D_X.prob (S j).1.1 else 0) := fun S => by
        simp_rw [hD_sing]
        rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by
          split_ifs <;> [exact D_X.prob_nonneg _; exact le_rfl]]
      simp_rw [hprod_ofReal]
      have hcond_iff : ∀ g : W → Bool,
          ((↑ε'.val : ℝ≥0∞) < error D g) ↔
            (ε < ∑ w : (↑W : Set X), if g w ≠ c w.1 then D_X.prob w.1 else 0) := fun g => by
        rw [herr_eq g, show (↑ε'.val : ℝ≥0∞) = ENNReal.ofReal ε by
          rw [← ENNReal.ofReal_coe_nnreal]; rfl]
        set S := ∑ w : (↑W : Set X), if g w ≠ c w.1 then D_X.prob w.1 else 0
        by_cases hS : 0 < S
        · exact ENNReal.ofReal_lt_ofReal_iff hS
        · have hS0 : S ≤ 0 := not_lt.mp hS
          rw [ENNReal.ofReal_of_nonpos hS0]
          exact ⟨fun h => absurd h not_lt_zero, fun h => absurd h (not_lt.mpr (hS0.trans hε0.le))⟩
      simp_rw [hcond_iff]
      have hinner : ∀ S : LabeledSample (↑W : Set X) Bool t,
          ENNReal.ofReal (∏ j : Fin t, if (S j).2 = c (S j).1.1 then D_X.prob (S j).1.1 else 0) *
            (∑ k : Fin K, if ε < ∑ w : (↑W : Set X), if e.symm k w ≠ c w.1 then D_X.prob w.1 else 0
              then ENNReal.ofReal (pS S k) else 0) =
          ENNReal.ofReal (∑ g : W → Bool,
            if ε < ∑ w : (↑W : Set X), if g w ≠ c w.1 then D_X.prob w.1 else 0
            then (∏ j : Fin t, if (S j).2 = c (S j).1.1 then D_X.prob (S j).1.1 else 0) *
              M.densityProb (samplePureState S) g
            else 0) := by
        intro S
        have hρS := isDensityMatrix_samplePureState hX S
        have hw_nn : 0 ≤ ∏ j : Fin t, if (S j).2 = c (S j).1.1 then D_X.prob (S j).1.1 else 0 :=
          Finset.prod_nonneg fun j _ => by split_ifs <;> [exact D_X.prob_nonneg _; exact le_rfl]
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun g _ => by
          split_ifs
          · exact mul_nonneg hw_nn (M.densityProb_nonneg hρS.posSemidef g)
          · exact le_rfl), ← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul hw_nn]
        · simp
      simp_rw [hinner]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg fun g _ => by
        have hρS := isDensityMatrix_samplePureState hX S
        have hw_nn : 0 ≤ ∏ j : Fin t, if (S j).2 = c (S j).1.1 then D_X.prob (S j).1.1 else 0 :=
          Finset.prod_nonneg fun j _ => by split_ifs <;> [exact D_X.prob_nonneg _; exact le_rfl]
        split_ifs
        · exact mul_nonneg hw_nn (M.densityProb_nonneg hρS.posSemidef g)
        · exact le_rfl)]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs
      · rw [← sum_samplePureState_eq_matrixTensorPower D_X hDX_supp c]
        simp only [POVM.densityProb, Matrix.mul_sum, trace_sum, Complex.re_sum, Matrix.mul_smul,
          trace_smul, Complex.smul_re, smul_eq_mul]
      · simp
    trans (∑ S : LabeledSample (↑W : Set X) Bool t,
      (∏ j : Fin t, D {S j}) * ∑ k : Fin K,
        if (↑ε'.val : ℝ≥0∞) < error D (e.symm k) then ENNReal.ofReal (pS S k) else 0)
    · refine le_of_eq (Finset.sum_congr rfl fun S _ =>
        congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
      by_cases h : (↑ε'.val : ℝ≥0∞) < error D (e.symm k)
      · have hmem : e.symm k ∈ {g | (↑ε'.val : ℝ≥0∞) < error D g} := h
        rw [ite_eq_left h]
        split_ifs with h'
        · rfl
        · exact absurd hmem h'
      · have hnmem : e.symm k ∉ {g | (↑ε'.val : ℝ≥0∞) < error D g} := h
        rw [ite_eq_right h]
        split_ifs with h'
        · exact absurd h' hnmem
        · rfl
    rw [hsum_collapse]
    -- Connect to `hL D_X c hcC`.
    let ρt := matrixTensorPower t (exampleState D_X c)
    have hρt : IsDensityMatrix ρt :=
      isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D_X c)
    let S_g : (W → Bool) → Set L.Outcome := fun g => {ω | ∀ x : W, L.decode ω x.1 = g x}
    have hSg_meas : ∀ g : W → Bool, MeasurableSet (S_g g) := fun g => by
      have heq : S_g g = ⋂ x : W, {ω : L.Outcome | L.decode ω x.1 = g x} := by ext ω; simp [S_g]
      rw [heq]
      exact MeasurableSet.iInter fun x => (L.measurable_eval x.1) (measurableSet_singleton (g x))
    let Gbad : Finset (W → Bool) := Finset.univ.filter fun g =>
      ε < ∑ w : (↑W : Set X), if g w ≠ c w.1 then D_X.prob w.1 else 0
    have hsum_eq_prob : ENNReal.ofReal (∑ g : W → Bool,
        if ε < ∑ w : (↑W : Set X), if g w ≠ c w.1 then D_X.prob w.1 else 0
        then M.densityProb ρt g else 0) =
        L.prob ρt hρt {ω | ε < D_X.conceptDist (L.decode ω) c} := by
      rw [← Finset.sum_filter,
        ENNReal.ofReal_sum_of_nonneg (fun g _ => M.densityProb_nonneg hρt.posSemidef g)]
      have hterm : ∀ g ∈ Gbad, ENNReal.ofReal (M.densityProb ρt g) = L.prob ρt hρt (S_g g) := by
        intro g _
        rw [show M.densityProb ρt g = (L.prob ρt hρt (S_g g)).toReal from
          restrictToFinsetPOVM_densityProb L W hρt g,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [Finset.sum_congr rfl hterm]
      have hdisj : Set.PairwiseDisjoint (↑Gbad : Set (W → Bool)) S_g := by
        intro g₁ _ g₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        exact hne (funext fun x => (h1 x).symm.trans (h2 x))
      rw [← measure_biUnion_finset hdisj (fun g _ => hSg_meas g)]
      congr 1
      ext ω
      simp only [Set.mem_iUnion, Gbad, Finset.mem_filter, Finset.mem_univ, true_and,
        S_g, Set.mem_ofPred_eq]
      have hcd : D_X.conceptDist (L.decode ω) c =
          ∑ w : (↑W : Set X), if L.decode ω w.1 ≠ c w.1 then D_X.prob w.1 else 0 := by
        rw [D_X.conceptDist_eq_sum_of_subset hDX_supp, ← Finset.sum_coe_sort W]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_coe.symm) _ _
          fun _ => rfl
      constructor
      · rintro ⟨g, hgt, hg⟩
        rw [hcd]
        simpa only [hg] using hgt
      · intro hgt
        refine ⟨fun w => L.decode ω w.1, ?_, fun _ => rfl⟩
        rwa [← hcd]
    rw [hsum_eq_prob, show (↑δ'.val : ℝ≥0∞) = ENNReal.ofReal δ by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0.le).mpr (hL D_X c hcC)
  -- Apply EHKV lower bound on `↑W`!
  have hbound := card_le_of_isRPACLearnerFor (W := Finset.univ)
    (by simpa only [Finset.coe_univ] using hW.restrictDomain)
    (show ((ε' : ℝ≥0) : ℝ) ≤ 1 / 8 from hε_le)
    (show ((δ' : ℝ≥0) : ℝ) < 1 / 14 from hδ_lt) subset_rfl hRPAC
  have hε'_eq : ((ε' : ℝ≥0) : ℝ) = ε := rfl
  rw [hε'_eq] at hbound
  simpa [Finset.card_univ, Fintype.card_coe] using hbound

/-! ### Nontrivial `ln(1/δ) / ε` lower bound and combined Eq. (122) bound -/

/-- For two mixtures `ρ₁ = (1 - p) τ₀ + p τ₁` and `ρ₂ = (1 - p) τ₀ + p τ₂` sharing a common
component `τ₀` with weight `1 - p`, the trace distance of their `t`-fold tensor powers is at
most `1 - (1 - p)^t`. -/
private theorem traceDistance_matrixTensorPower_shared_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (t : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {τ₀ τ₁ τ₂ : Matrix κ κ ℂ} (h0 : IsDensityMatrix τ₀)
    (h1 : IsDensityMatrix τ₁) (h2 : IsDensityMatrix τ₂) :
    traceDistance
      (matrixTensorPower t ((1 - p) • τ₀ + p • τ₁))
      (matrixTensorPower t ((1 - p) • τ₀ + p • τ₂)) ≤
      1 - (1 - p) ^ t := by
  classical
  let ρ₁ := (1 - p) • τ₀ + p • τ₁
  let ρ₂ := (1 - p) • τ₀ + p • τ₂
  -- Expand each tensor power as a sum over `b : Fin t → Bool` (`false` = `τ₀`, `true` = `τ₁`/`τ₂`).
  let w : (Fin t → Bool) → ℝ := fun b =>
    ∏ j : Fin t, if b j then p else 1 - p
  let M₁ : (Fin t → Bool) → Matrix (Fin t → κ) (Fin t → κ) ℂ := fun b u v =>
    ∏ j : Fin t, (if b j then τ₁ else τ₀) (u j) (v j)
  let M₂ : (Fin t → Bool) → Matrix (Fin t → κ) (Fin t → κ) ℂ := fun b u v =>
    ∏ j : Fin t, (if b j then τ₂ else τ₀) (u j) (v j)
  have hw_nn : ∀ b, 0 ≤ w b := fun b =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
  have hw_sum : ∑ b : Fin t → Bool, w b = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin t) (x : Bool) => if x then p else 1 - p)).symm
    change (∑ b : Fin t → Bool, ∏ j : Fin t, if b j then p else 1 - p) = 1
    rw [h]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Fintype.sum_bool]; simp
  have hexp₁ : matrixTensorPower t ρ₁ = ∑ b : Fin t → Bool, w b • M₁ b := by
    ext u v
    rw [matrixTensorPower_apply, Matrix.sum_apply]
    have hsmul : ∀ b : Fin t → Bool, (w b • M₁ b) u v =
        ((∏ j : Fin t, if b j then p else 1 - p : ℝ) : ℂ) *
          ∏ j : Fin t, (if b j then τ₁ else τ₀) (u j) (v j) := fun b => by
      rw [Matrix.smul_apply, Complex.real_smul]
    rw [Finset.sum_congr rfl fun b _ => hsmul b]
    have hps : (∑ b : Fin t → Bool,
        ((∏ j : Fin t, if b j then p else 1 - p : ℝ) : ℂ) *
          ∏ j : Fin t, (if b j then τ₁ else τ₀) (u j) (v j)) =
        ∏ j : Fin t, ∑ x : Bool,
          (((if x then p else 1 - p : ℝ) : ℂ) * (if x then τ₁ else τ₀) (u j) (v j)) := by
      have hterm : ∀ b : Fin t → Bool,
          ((∏ j : Fin t, if b j then p else 1 - p : ℝ) : ℂ) *
            (∏ j : Fin t, (if b j then τ₁ else τ₀) (u j) (v j)) =
          ∏ j : Fin t, (((if b j then p else 1 - p : ℝ) : ℂ) *
            (if b j then τ₁ else τ₀) (u j) (v j)) := fun b => by
        rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun b _ => hterm b]
      exact (Fintype.prod_sum (fun (j : Fin t) (x : Bool) =>
        (((if x then p else 1 - p : ℝ) : ℂ) * (if x then τ₁ else τ₀) (u j) (v j)))).symm
    rw [hps]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp [ρ₁, Complex.real_smul]; ring
  have hexp₂ : matrixTensorPower t ρ₂ = ∑ b : Fin t → Bool, w b • M₂ b := by
    ext u v
    rw [matrixTensorPower_apply, Matrix.sum_apply]
    have hsmul : ∀ b : Fin t → Bool, (w b • M₂ b) u v =
        ((∏ j : Fin t, if b j then p else 1 - p : ℝ) : ℂ) *
          ∏ j : Fin t, (if b j then τ₂ else τ₀) (u j) (v j) := fun b => by
      rw [Matrix.smul_apply, Complex.real_smul]
    rw [Finset.sum_congr rfl fun b _ => hsmul b]
    have hps : (∑ b : Fin t → Bool,
        ((∏ j : Fin t, if b j then p else 1 - p : ℝ) : ℂ) *
          ∏ j : Fin t, (if b j then τ₂ else τ₀) (u j) (v j)) =
        ∏ j : Fin t, ∑ x : Bool,
          (((if x then p else 1 - p : ℝ) : ℂ) * (if x then τ₂ else τ₀) (u j) (v j)) := by
      have hterm : ∀ b : Fin t → Bool,
          ((∏ j : Fin t, if b j then p else 1 - p : ℝ) : ℂ) *
            (∏ j : Fin t, (if b j then τ₂ else τ₀) (u j) (v j)) =
          ∏ j : Fin t, (((if b j then p else 1 - p : ℝ) : ℂ) *
            (if b j then τ₂ else τ₀) (u j) (v j)) := fun b => by
        rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun b _ => hterm b]
      exact (Fintype.prod_sum (fun (j : Fin t) (x : Bool) =>
        (((if x then p else 1 - p : ℝ) : ℂ) * (if x then τ₂ else τ₀) (u j) (v j)))).symm
    rw [hps]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp [ρ₂, Complex.real_smul]; ring
  have hM_dens : ∀ (σ₀ σ₁ : Matrix κ κ ℂ), IsDensityMatrix σ₀ → IsDensityMatrix σ₁ →
      ∀ b : Fin t → Bool,
        IsDensityMatrix (Matrix.of fun u v : Fin t → κ =>
          ∏ j : Fin t, (if b j then σ₁ else σ₀) (u j) (v j)) := by
    intro σ₀ σ₁ hσ₀ hσ₁ b
    constructor
    · obtain ⟨B₀, hB₀⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ₀.posSemidef.nonneg
      obtain ⟨B₁, hB₁⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ₁.posSemidef.nonneg
      let B : Matrix (Fin t → κ) (Fin t → κ) ℂ := Matrix.of fun u v =>
        ∏ j : Fin t, (if b j then B₁ else B₀) (u j) (v j)
      have hBB : (Matrix.of fun u v : Fin t → κ =>
            ∏ j : Fin t, (if b j then σ₁ else σ₀) (u j) (v j)) = Bᴴ * B := by
        ext u v
        rw [Matrix.of_apply, Matrix.mul_apply]
        have hterm : ∀ w : Fin t → κ,
            Bᴴ u w * B w v =
              ∏ j : Fin t, (star ((if b j then B₁ else B₀) (w j) (u j)) *
                (if b j then B₁ else B₀) (w j) (v j)) := fun w => by
          rw [conjTranspose_apply]
          change star (∏ j : Fin t, (if b j then B₁ else B₀) (w j) (u j)) *
            (∏ j : Fin t, (if b j then B₁ else B₀) (w j) (v j)) = _
          rw [star_prod, ← Finset.prod_mul_distrib]
        rw [Finset.sum_congr rfl fun w _ => hterm w,
          (Fintype.prod_sum (fun (j : Fin t) (k : κ) =>
            star ((if b j then B₁ else B₀) k (u j)) *
              (if b j then B₁ else B₀) k (v j))).symm]
        refine Finset.prod_congr rfl fun j _ => ?_
        cases hb : b j
        · simp only [Bool.false_eq_true, ite_false]
          have := congrFun (congrFun hB₀ (u j)) (v j)
          simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply] using this
        · simp only [ite_true]
          have := congrFun (congrFun hB₁ (u j)) (v j)
          simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply] using this
      rw [hBB]
      exact posSemidef_conjTranspose_mul_self B
    · change ∑ u : Fin t → κ, ∏ j : Fin t, (if b j then σ₁ else σ₀) (u j) (u j) = 1
      rw [(Fintype.prod_sum (fun (j : Fin t) (k : κ) =>
        (if b j then σ₁ else σ₀) k k)).symm]
      refine Finset.prod_eq_one fun j _ => ?_
      cases hb : b j
      · simpa [Matrix.trace, Matrix.diag_apply] using hσ₀.trace_eq_one
      · simpa [Matrix.trace, Matrix.diag_apply] using hσ₁.trace_eq_one
  have hsub : matrixTensorPower t ρ₁ - matrixTensorPower t ρ₂ =
      ∑ b ∈ Finset.univ.erase (fun _ : Fin t => false), w b • (M₁ b - M₂ b) := by
    rw [hexp₁, hexp₂, ← Finset.sum_sub_distrib]
    have h0eq : w (fun _ => false) • M₁ (fun _ => false) -
        w (fun _ => false) • M₂ (fun _ => false) = 0 := by
      have : M₁ (fun _ => false) = M₂ (fun _ => false) := by ext u v; simp [M₁, M₂]
      rw [this, sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin t => false)), h0eq, zero_add]
    refine Finset.sum_congr rfl fun b _ => (smul_sub (w b) (M₁ b) (M₂ b)).symm
  have htn_sum : ∀ (S : Finset (Fin t → Bool))
      (f : (Fin t → Bool) → Matrix (Fin t → κ) (Fin t → κ) ℂ),
      (∑ b ∈ S, f b).traceNorm ≤ ∑ b ∈ S, (f b).traceNorm := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)
  have htd_le : traceDistance (matrixTensorPower t ρ₁) (matrixTensorPower t ρ₂) ≤
      ∑ b ∈ Finset.univ.erase (fun _ : Fin t => false), w b := by
    rw [traceDistance, hsub]
    calc
      (∑ b ∈ Finset.univ.erase (fun _ : Fin t => false), w b • (M₁ b - M₂ b)).traceNorm / 2 ≤
          (∑ b ∈ Finset.univ.erase (fun _ : Fin t => false),
            (w b • (M₁ b - M₂ b)).traceNorm) / 2 :=
        div_le_div_of_nonneg_right (htn_sum _ _) (by norm_num)
      _ = ∑ b ∈ Finset.univ.erase (fun _ : Fin t => false),
            w b * traceDistance (M₁ b) (M₂ b) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [show w b • (M₁ b - M₂ b) = ((w b : ℂ) • (M₁ b - M₂ b)) by rfl,
          Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nn b),
          traceDistance, mul_div_assoc]
      _ ≤ ∑ b ∈ Finset.univ.erase (fun _ : Fin t => false), w b * 1 := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (traceDistance_le_one (hM_dens τ₀ τ₁ h0 h1 b) (hM_dens τ₀ τ₂ h0 h2 b)) (hw_nn b)
      _ = ∑ b ∈ Finset.univ.erase (fun _ : Fin t => false), w b := by simp
  have herase : ∑ b ∈ Finset.univ.erase (fun _ : Fin t => false), w b = 1 - (1 - p) ^ t := by
    have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (fun _ : Fin t => false))
    rw [hw_sum] at h1
    have hw0 : w (fun _ => false) = (1 - p) ^ t := by
      simp [w]
    linarith
  linarith

/-- **Nontrivial confidence lower bound for quantum learners**: for any nontrivial concept class
`C`, `0 < ε ≤ 1 / 8`, and `0 < δ < 1 / 2`, every `(ε, δ)`-quantum PAC learner requires
`ln(1 / (2 δ)) / (5 ε) ≤ t`. -/
theorem nontrivial_log_lower_bound_of_isQuantumPACLearnerFor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hnt : IsNontrivial C)
    {t : ℕ} {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    (hlearn : IsQuantumPACLearnerFor hX t ε δ C) :
    Real.log (1 / (2 * δ)) / (5 * ε) ≤ (t : ℝ) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, x₀, x₁, heq, hne⟩ := isNontrivial_iff.mp hnt
  have hxne : x₀ ≠ x₁ := fun h => hne (h ▸ heq)
  obtain ⟨L, hL⟩ := isQuantumPACLearnerFor_iff.mp hlearn
  have hp0 : 0 ≤ 1 - 3 * ε := by linarith
  have hp1 : 1 - 3 * ε ≤ 1 := by linarith
  let D : FinDist X := FinDist.twoPoint hxne hp0 hp1
  let ρ₁ := matrixTensorPower t (exampleState D c₁)
  let ρ₂ := matrixTensorPower t (exampleState D c₂)
  have hρ₁ : IsDensityMatrix ρ₁ :=
    isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D c₁)
  have hρ₂ : IsDensityMatrix ρ₂ :=
    isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D c₂)
  -- Express `exampleState D c₁` and `exampleState D c₂` as mixtures sharing `x₀`.
  have hsub : D.supp ⊆ {x₀, x₁} := fun z hz => by
    have hz' := FinDist.twoPoint_supp_subset hxne hp0 hp1 hz
    simpa using hz'
  have hσ₁ : exampleState D c₁ =
      (1 - 3 * ε) • (pureState x₀.1 ⊗ₖ pureState (ketBool (c₁ x₀))) +
      (3 * ε) • (pureState x₁.1 ⊗ₖ pureState (ketBool (c₁ x₁))) := by
    rw [exampleState_eq_sum_of_subset D hsub c₁, Finset.sum_pair hxne,
      FinDist.twoPoint_prob, FinDist.twoPoint_prob]
    simp [hxne.symm]
  have hσ₂ : exampleState D c₂ =
      (1 - 3 * ε) • (pureState x₀.1 ⊗ₖ pureState (ketBool (c₁ x₀))) +
      (3 * ε) • (pureState x₁.1 ⊗ₖ pureState (ketBool (c₂ x₁))) := by
    rw [exampleState_eq_sum_of_subset D hsub c₂, Finset.sum_pair hxne,
      FinDist.twoPoint_prob, FinDist.twoPoint_prob, ← heq]
    simp [hxne.symm]
  have hdens_kron : ∀ (x : X) (b : Bool),
      IsDensityMatrix (pureState x.1 ⊗ₖ pureState (ketBool b)) := fun x b => by
    constructor
    · exact (posSemidef_pureState x.1).kronecker (posSemidef_pureState (ketBool b))
    · rw [Matrix.trace_kronecker, trace_pureState, trace_pureState, hX x.1 x.2, norm_ketBool]
      norm_num
  have htd : traceDistance ρ₁ ρ₂ ≤ 1 - (1 - 3 * ε) ^ t := by
    dsimp only [ρ₁, ρ₂]
    rw [hσ₁, hσ₂]
    exact traceDistance_matrixTensorPower_shared_le t (by linarith) (by linarith)
      (hdens_kron x₀ (c₁ x₀)) (hdens_kron x₁ (c₁ x₁)) (hdens_kron x₁ (c₂ x₁))
  -- Disjointness of success events under `c₁` and `c₂` since `dist_D(c₁, c₂) = 3ε > 2ε`.
  have hdist12 : D.conceptDist c₁ c₂ = 3 * ε := by
    rw [D.conceptDist_eq_sum_of_subset hsub, Finset.sum_pair hxne,
      FinDist.twoPoint_prob, FinDist.twoPoint_prob]
    simp [heq, hne, hxne.symm]
  let E₁ : Set L.Outcome := {ω | D.conceptDist (L.decode ω) c₁ ≤ ε}
  let E₂ : Set L.Outcome := {ω | D.conceptDist (L.decode ω) c₂ ≤ ε}
  have hE₁_meas : MeasurableSet E₁ := L.measurableSet_succEvent D c₁ ε
  have hE₂_sub : E₂ ⊆ E₁ᶜ := by
    intro ω hω2 hω1
    dsimp only [E₁, E₂, Set.mem_ofPred_eq] at hω1 hω2
    have htri := D.conceptDist_triangle c₁ (L.decode ω) c₂
    rw [D.conceptDist_comm c₁ (L.decode ω)] at htri
    linarith
  have hP₁ : 1 - δ ≤ (L.prob ρ₁ hρ₁ E₁).toReal := by
    have hfail := hL D c₁ hc₁
    have hcompl : E₁ᶜ = {ω | ε < D.conceptDist (L.decode ω) c₁} := by
      ext ω; simp [E₁]
    have hsum : (L.prob ρ₁ hρ₁ E₁).toReal + (L.prob ρ₁ hρ₁ E₁ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hE₁_meas, measure_univ, ENNReal.toReal_one]
    rw [hcompl] at hsum
    linarith
  have hP₂ : 1 - δ ≤ (L.prob ρ₂ hρ₂ E₁ᶜ).toReal := by
    have hfail := hL D c₂ hc₂
    have hcompl : E₂ᶜ = {ω | ε < D.conceptDist (L.decode ω) c₂} := by
      ext ω; simp [E₂]
    have hsum : (L.prob ρ₂ hρ₂ E₂).toReal + (L.prob ρ₂ hρ₂ E₂ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl (L.measurableSet_succEvent D c₂ ε), measure_univ,
        ENNReal.toReal_one]
    rw [hcompl] at hsum
    have hmono : (L.prob ρ₂ hρ₂ E₂).toReal ≤ (L.prob ρ₂ hρ₂ E₁ᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hE₂_sub)
    linarith
  have hhel := helstrom_success_le (L.eventPOVM hE₁_meas) hρ₁ hρ₂
  rw [L.eventPOVM_densityProb_false hE₁_meas hρ₁, L.eventPOVM_densityProb_true hE₁_meas hρ₂] at hhel
  have hpow : (1 - 3 * ε) ^ t ≤ 2 * δ := by linarith
  have h1sub_pos : 0 < 1 - 3 * ε := by linarith
  have hlog_le : (t : ℝ) * Real.log (1 - 3 * ε) ≤ Real.log (2 * δ) := by
    have := Real.log_le_log (pow_pos h1sub_pos t) hpow
    rwa [Real.log_pow] at this
  have hneg_log : Real.log (1 / (2 * δ)) ≤ (t : ℝ) * (-Real.log (1 - 3 * ε)) := by
    rw [one_div, Real.log_inv]
    linarith
  have hlog_bound : -Real.log (1 - 3 * ε) ≤ 5 * ε := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1sub_pos)
    rw [Real.log_inv] at h1
    have h2 : (1 - 3 * ε)⁻¹ - 1 ≤ 5 * ε := by
      have hrew : (1 - 3 * ε)⁻¹ - 1 = 3 * ε / (1 - 3 * ε) := by field_simp; ring
      rw [hrew, div_le_iff₀ h1sub_pos]
      nlinarith
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * ε)]
  calc
    Real.log (1 / (2 * δ)) ≤ (t : ℝ) * (-Real.log (1 - 3 * ε)) := hneg_log
    _ ≤ (t : ℝ) * (5 * ε) := mul_le_mul_of_nonneg_left hlog_bound (Nat.cast_nonneg t)

/-- **Finite VC-dimension is necessary for quantum PAC learnability** (`main.tex:125`). -/
theorem hasFiniteVCDim_of_isQuantumPACLearnable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hlearn : IsQuantumPACLearnable hX C) :
    HasFiniteVCDim C := by
  obtain ⟨t, ht⟩ := (isQuantumPACLearnable_iff.mp hlearn) (1 / 8) (1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hasFiniteVCDim_iff]
  refine ⟨4 * t + 1, fun W hW => ?_⟩
  have h := vcDim_lower_bound_of_isQuantumPACLearnerFor hW (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht
  have hcast : (W.card : ℝ) ≤ ((4 * t + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hcast

/-- If `evcDim C = ⊤`, then `quantumSampleComplexity hX C ε δ = ⊤` for `ε ≤ 1/8, δ < 1/14`. -/
theorem quantumSampleComplexity_eq_top_of_evcDim_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hinf : evcDim C = ⊤)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 14) :
    quantumSampleComplexity hX C ε δ = ⊤ := by
  rw [quantumSampleComplexity_eq_top_iff]
  intro t ht
  have hbdd : HasFiniteVCDim C := by
    rw [hasFiniteVCDim_iff]
    refine ⟨⌊32 * ε * (t : ℝ) + 1⌋₊, fun W hW => ?_⟩
    exact Nat.le_floor (vcDim_lower_bound_of_isQuantumPACLearnerFor hW hε0 hε_le hδ0 hδ_lt ht)
  exact (evcDim_eq_top_iff.mp hinf) hbdd

/-- Helper: `ln 100 > 4` (used to simplify constants for `δ ≤ 1 / 100`). -/
theorem four_le_log_100 : (4 : ℝ) ≤ Real.log 100 := by
  have h1 : Real.exp 4 ≤ 100 := by
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    calc
      Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
      _ ≤ 100 := by norm_num
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h1

/-- Helper: `ln(1 / (2 δ)) ≥ (1 / 2) * ln(1 / δ)` for `0 < δ ≤ 1 / 100`. -/
theorem half_log_inv_le_log_inv_two_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100) :
    (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log (1 / (2 * δ)) := by
  have h1 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2
  have h100 : (4 : ℝ) ≤ Real.log (1 / δ) :=
    four_le_log_100.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
  have hsplit : Real.log (1 / (2 * δ)) = Real.log (1 / δ) - Real.log 2 := by
    rw [show (1 : ℝ) / (2 * δ) = (1 / δ) / 2 by ring,
      Real.log_div (by positivity) (by norm_num)]
  linarith

/-- **Section 2 classical lower bound for quantum PAC learners (`main.tex:122`)**:
for any nontrivial concept class `C`, `0 < ε ≤ 1 / 8`, and `0 < δ ≤ 1 / 100`,
`(1 / 128) * (evcDim C + ln(1 / δ)) / ε ≤ t_{Q, C}(ε, δ)`. -/
theorem classical_sample_complexity_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hnt : IsNontrivial C)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ENNReal.ofReal (1 / 128) *
        (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
  by_cases hinf : evcDim C = ⊤
  · rw [quantumSampleComplexity_eq_top_of_evcDim_eq_top hinf hε0 hε_le hδ0 (by linarith)]
    simp
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, evcDim C = d :=
      ENat.ne_top_iff_exists.mp hinf |> fun ⟨d, h⟩ => ⟨d, h.symm⟩
    rw [hd]
    -- Show every valid `t` satisfies `(1 / 128) * (d + ln(1/δ)) / ε ≤ t`.
    refine le_quantumSampleComplexity_toENNReal fun t ht => ?_
    have hlog_lb := nontrivial_log_lower_bound_of_isQuantumPACLearnerFor hnt hε0 hε_le ht
    have hhalf := half_log_inv_le_log_inv_two_mul hδ0 hδ_le
    have hlog_t : Real.log (1 / δ) / (10 * ε) ≤ (t : ℝ) := by
      calc
        Real.log (1 / δ) / (10 * ε) = ((1 / 2 : ℝ) * Real.log (1 / δ)) / (5 * ε) := by ring
        _ ≤ Real.log (1 / (2 * δ)) / (5 * ε) :=
          div_le_div_of_nonneg_right hhalf (by positivity)
        _ ≤ (t : ℝ) := hlog_lb
    have hd_t : (d : ℝ) / (64 * ε) ≤ (t : ℝ) := by
      rcases le_or_gt d 1 with hd1 | hd2
      · have hdle : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
        have h4 : (4 : ℝ) ≤ Real.log (1 / δ) :=
          four_le_log_100.trans (Real.log_le_log (by norm_num)
            (by rw [le_div_iff₀ hδ0]; linarith))
        have h1 : (d : ℝ) / (64 * ε) ≤ Real.log (1 / δ) / (10 * ε) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact h1.trans hlog_t
      · have hne : ∃ W : Finset X, SetShatters C ↑W ∧ d ≤ W.card := by
          by_contra hall
          push Not at hall
          have hle : evcDim C ≤ ((d - 1 : ℕ) : ℕ∞) := evcDim_le_iff.mpr fun W hW => by
            have hlt := hall W hW
            exact Nat.cast_le.mpr (by omega)
          rw [hd] at hle
          have : d ≤ d - 1 := Nat.cast_le.mp hle
          omega
        obtain ⟨W, hWs, hWc⟩ := hne
        have hvc := vcDim_lower_bound_of_isQuantumPACLearnerFor hWs hε0 hε_le hδ0 (by linarith) ht
        have hWd : (d : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWc
        have hd2' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        rw [div_le_iff₀ (by positivity)]
        linarith
    have hcomb : (1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε) ≤ (t : ℝ) := by
      have h1 : (d : ℝ) / (128 * ε) ≤ (t : ℝ) / 2 := by
        rw [show (d : ℝ) / (128 * ε) = ((d : ℝ) / (64 * ε)) / 2 by ring]
        linarith
      have h2 : Real.log (1 / δ) / (128 * ε) ≤ (t : ℝ) / 2 := by
        have hlog_nn : 0 ≤ Real.log (1 / δ) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
        have hle1 : Real.log (1 / δ) / (128 * ε) ≤ Real.log (1 / δ) / (20 * ε) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hle2 : Real.log (1 / δ) / (20 * ε) = (Real.log (1 / δ) / (10 * ε)) / 2 := by ring
        linarith
      have hrew : (1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε) =
          (d : ℝ) / (128 * ε) + Real.log (1 / δ) / (128 * ε) := by ring
      linarith
    have hlog_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    have hlhs : ENNReal.ofReal (1 / 128) *
        (((d : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε) =
        ENNReal.ofReal ((1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε)) := by
      rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_add (Nat.cast_nonneg d) hlog_nn,
        ← ENNReal.ofReal_div_of_pos hε0, ← ENNReal.ofReal_mul (by norm_num)]
    have hd_cast : ((d : ℕ∞) : ℝ≥0∞) = (d : ℝ≥0∞) := by simp
    rw [hd_cast, hlhs, ← ENNReal.ofReal_natCast t]
    exact ENNReal.ofReal_le_ofReal hcomb

end Papers.arxiv_2607_07572
