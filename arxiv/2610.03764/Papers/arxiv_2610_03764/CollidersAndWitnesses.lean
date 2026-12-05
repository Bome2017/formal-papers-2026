module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Liardi, Fernando E. Rosas, Daniele
   Marinazzo, Thomas F. Varley, Michael Gastpar, Pedro A. M. Mediano, "Statistical Dark Matter:
   Synergy is everywhere but is hard to capture", arXiv:2610.03764 (v1),
   https://arxiv.org/abs/2610.03764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2610_03764.GraphicalModels

/-!
# Stochastic Functions, Colliders, and Non-Vacuity Witnesses

This module formalizes the collider / stochastic-function results from Liardi et al.
(`arXiv:2610.03764v1`, Results Eqs. 9–10 and Methods Eqs. 46 and 49, `\label{eq:indep_methods}`)
together with explicit finite non-vacuity witnesses:

1. **Stochastic functions and colliders** (Results Eqs. 9–10; Methods Eqs. 46 and 49,
   `\label{eq:indep_methods}`):
   when $X_0, \dots, X_{m-1}$ are mutually independent and $X_m = F(X_0, \dots, X_{m-1})$,
   $\Omega(\mathbf{X}^{m+1}) = -\mathrm{DTC}(\mathbf{X}^m \mid X_m) \le 0$.
2. **Explicit non-vacuity witnesses**:
   - `xorColliderPMF`: two independent fair coins $X_0, X_1$ and $X_2 = X_0 \oplus X_1$,
     with exact O-information $\Omega = -\log 2 < 0$.
   - `copyMarkovChainPMF`: a fair coin $X_0$ copied along a Markov chain $X_1 = X_0$,
     $X_2 = X_1$, with exact O-information $\Omega = \log 2 > 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory ENNReal Real
open scoped BigOperators

namespace Papers.arxiv_2610_03764

section StochasticFunctionsAndColliders

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **O-information of stochastic functions / colliders** (Results Eq. 10; Methods Eq. 49,
`\label{eq:indep_methods}`): when $X_0, \dots, X_{m-1}$ are mutually independent,
$\Omega(\mathbf{X}^{m+1}) = -\mathrm{DTC}(\mathbf{X}^m \mid X_m)$. -/
theorem oInfoRV_eq_neg_condDTC_of_iIndepFun_init {m : ℕ} {X : Fin (m + 1) → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin m ↦ X i.castSucc) P) :
    oInfoRV X P =
      -condDualTotalCorrelationRV (fun i : Fin m ↦ X i.castSucc) (X (Fin.last m)) P := by
  rw [oInfoRV_eq_totalCorrelation_init_sub_condDTC hX,
    totalCorrelationRV_eq_zero_of_iIndepFun (fun i ↦ hX i.castSucc) hindep, zero_sub]

/-- **Collider models are synergy-dominated** (Results Eq. 10; Methods Eq. 49,
`\label{eq:indep_methods}`): when $X_0, \dots, X_{m-1}$ are mutually independent,
$\Omega(\mathbf{X}^{m+1}) \le 0$. -/
theorem oInfoRV_nonpos_of_iIndepFun_init {m : ℕ} {X : Fin (m + 1) → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin m ↦ X i.castSucc) P) :
    oInfoRV X P ≤ 0 := by
  rw [oInfoRV_eq_neg_condDTC_of_iIndepFun_init hX hindep]
  exact neg_nonpos.mpr
    (condDualTotalCorrelationRV_nonneg (fun i ↦ hX i.castSucc) (hX (Fin.last m)))

/-- Joint probability mass function of a collider / stochastic-function model
(Results Eq. 9; Methods Eq. 46, `\label{eq:indep_methods}`):
$p(\mathbf{x}^{m+1}) = F(\mathbf{x}^m, x_m) \prod_{i=0}^{m-1} p_i(x_i)$. -/
def colliderPMF {α : Type*} (m : ℕ) (pInputs : Fin m → PMF α)
    (F : (Fin m → α) → PMF α) : PMF (Fin (m + 1) → α) :=
  (PMF.pi pInputs).bind fun u ↦ (F u).map fun y ↦ Fin.snoc u y

/-- Marginalizing out the output $X_m$ of `colliderPMF m pInputs F` recovers the independent
product distribution `PMF.pi pInputs`. -/
theorem colliderPMF_init_marginal {α : Type*} (m : ℕ) (pInputs : Fin m → PMF α)
    (F : (Fin m → α) → PMF α) :
    (colliderPMF m pInputs F).map (fun x (i : Fin m) ↦ x i.castSucc) = PMF.pi pInputs := by
  simp only [colliderPMF, PMF.map_bind]
  have hconst : ∀ u : Fin m → α,
      ((F u).map fun y ↦ Fin.snoc u y).map
        (fun x : Fin (m + 1) → α ↦ fun i : Fin m ↦ x i.castSucc) = PMF.pure u := by
    intro u
    rw [PMF.map_comp]
    have hfn : ((fun x : Fin (m + 1) → α ↦ fun i : Fin m ↦ x i.castSucc) ∘
        fun y ↦ Fin.snoc u y) = Function.const α u :=
      funext fun y ↦ funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) y u i
    rw [hfn, PMF.map_const]
  simp_rw [hconst, PMF.bind_pure]

omit [Fintype α] in
private lemma pmf_pi_toMeasure_eq_measure_pi [Countable α] {m : ℕ} (pInputs : Fin m → PMF α) :
    (PMF.pi pInputs).toMeasure = Measure.pi (fun i ↦ (pInputs i).toMeasure) := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), PMF.pi_apply]
  have hset : ({f} : Set (Fin m → α)) = Set.univ.pi fun i ↦ {f i} := by
    ext g
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (f i))]

omit [Fintype α] in
/-- The inputs $X_0, \dots, X_{m-1}$ of `colliderPMF m pInputs F` are mutually independent. -/
theorem iIndepFun_init_colliderPMF [Countable α] (m : ℕ) (pInputs : Fin m → PMF α)
    (F : (Fin m → α) → PMF α) :
    ProbabilityTheory.iIndepFun
      (fun (i : Fin m) (x : Fin (m + 1) → α) ↦ x i.castSucc)
      (colliderPMF m pInputs F).toMeasure := by
  have hmarg : (colliderPMF m pInputs F).toMeasure.map
      (fun x (i : Fin m) ↦ x i.castSucc) = Measure.pi (fun i ↦ (pInputs i).toMeasure) := by
    have hm := PMF.toMeasure_map
      (f := fun (x : Fin (m + 1) → α) (i : Fin m) ↦ x i.castSucc)
      (colliderPMF m pInputs F) Measurable.of_discrete
    rw [colliderPMF_init_marginal, pmf_pi_toMeasure_eq_measure_pi] at hm
    exact hm
  have hpi : ProbabilityTheory.iIndepFun (fun (i : Fin m) (u : Fin m → α) ↦ u i)
      (Measure.pi (fun i ↦ (pInputs i).toMeasure)) :=
    ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin m) (a : α) ↦ a)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun _ ↦ Measurable.of_discrete.aemeasurable)] at hpi ⊢
  have hid : (fun u : Fin m → α ↦ u) = id := rfl
  simp only [hid, Measure.map_id] at hpi
  have hmap_i : ∀ i : Fin m,
      (colliderPMF m pInputs F).toMeasure.map (fun x : Fin (m + 1) → α ↦ x i.castSucc) =
      (Measure.pi (fun j ↦ (pInputs j).toMeasure)).map (fun u : Fin m → α ↦ u i) := by
    intro i
    rw [← hmarg, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [hmarg, hpi]
  congr 1
  funext i
  exact (hmap_i i).symm

/-- **O-information of a collider model** (Results Eqs. 9–10; Methods Eqs. 46 and 49,
`\label{eq:indep_methods}`): for `colliderPMF m pInputs F`,
$\Omega(\mathbf{X}^{m+1}) = -\mathrm{DTC}(\mathbf{X}^m \mid X_m) \le 0$. -/
theorem oInfoRV_colliderPMF (m : ℕ) (pInputs : Fin m → PMF α) (F : (Fin m → α) → PMF α) :
    let P := (colliderPMF m pInputs F).toMeasure
    oInfoRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j) P =
      -condDualTotalCorrelationRV
        (fun (i : Fin m) (x : Fin (m + 1) → α) ↦ x i.castSucc)
        (fun x : Fin (m + 1) → α ↦ x (Fin.last m)) P :=
  oInfoRV_eq_neg_condDTC_of_iIndepFun_init
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (iIndepFun_init_colliderPMF m pInputs F)

/-- Nonpositivity of O-information for any `colliderPMF m pInputs F`. -/
theorem oInfoRV_nonpos_of_colliderPMF (m : ℕ) (pInputs : Fin m → PMF α)
    (F : (Fin m → α) → PMF α) :
    oInfoRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j)
      (colliderPMF m pInputs F).toMeasure ≤ 0 :=
  oInfoRV_nonpos_of_iIndepFun_init
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (iIndepFun_init_colliderPMF m pInputs F)

end StochasticFunctionsAndColliders

section ConcreteWitnesses

/-- Fair Bernoulli distribution on `Bool`. -/
def fairBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)

private lemma fairBoolPMF_apply (b : Bool) : fairBoolPMF b = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairBoolPMF]

/-- Three-bit XOR collider witness: $X_0, X_1 \sim \mathrm{Bernoulli}(1/2)$ independent and
$X_2 = X_0 \oplus X_1$. -/
def xorColliderPMF : PMF (Fin 3 → Bool) :=
  colliderPMF 2 (fun _ ↦ fairBoolPMF) (fun u ↦ PMF.pure (Bool.xor (u 0) (u 1)))

private lemma xorColliderPMF_apply (x : Fin 3 → Bool) :
    xorColliderPMF x = if x 2 = Bool.xor (x 0) (x 1) then (4 : ℝ≥0∞)⁻¹ else 0 := by
  simp only [xorColliderPMF, colliderPMF]
  rw [snoc_bind_apply]
  have hpi : PMF.pi (fun _ : Fin 2 ↦ fairBoolPMF)
      (fun i : Fin 2 ↦ x i.castSucc) = (4 : ℝ≥0∞)⁻¹ := by
    rw [PMF.pi_apply, Fin.prod_univ_two, fairBoolPMF_apply, fairBoolPMF_apply,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [hpi, PMF.pure_apply]
  have hlast : x (Fin.last 2) = x 2 := rfl
  have h0 : (fun i : Fin 2 ↦ x i.castSucc) 0 = x 0 := rfl
  have h1 : (fun i : Fin 2 ↦ x i.castSucc) 1 = x 1 := rfl
  rw [hlast, h0, h1]
  by_cases hx : x 2 = Bool.xor (x 0) (x 1) <;> simp [hx]

private lemma negMulLog_inv_two : negMulLog ((2 : ℝ)⁻¹) = Real.log 2 / 2 := by
  rw [negMulLog, Real.log_inv]
  ring

private lemma negMulLog_inv_four : negMulLog ((4 : ℝ)⁻¹) = Real.log 2 / 2 := by
  rw [negMulLog, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast
  ring

private def bool3 (b0 b1 b2 : Bool) : Fin 3 → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2

private def bool2 (b0 b1 : Bool) : Fin 2 → Bool
  | 0 => b0
  | 1 => b1

private lemma two_mul_inv_four_ennreal :
    2 * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private def piFinTwoBool : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun := fun f ↦ (f 0, f 1)
  invFun := fun p ↦ bool2 p.1 p.2
  left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
  right_inv := fun _ ↦ rfl

private def piFinThreeBool : (Fin 3 → Bool) ≃ Bool × (Fin 2 → Bool) where
  toFun := fun f ↦ (f 0, bool2 (f 1) (f 2))
  invFun := fun p ↦ bool3 p.1 (p.2 0) (p.2 1)
  left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
  right_inv := fun p ↦ by
    rcases p with ⟨b0, f⟩
    ext i
    · rfl
    · fin_cases i <;> rfl

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, f (bool3 b0 b1 b2) := by
  rw [← piFinThreeBool.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b0 _ ↦ ?_
  rw [← piFinTwoBool.symm.sum_comp, Fintype.sum_prod_type]
  rfl

private def deleteAtFin2Equiv (j : Fin 3) :
    (Fin 2 → Bool) ≃ ({k : Fin 3 // k ≠ j} → Bool) :=
  Equiv.piCongrLeft (fun _ ↦ Bool)
    { toFun := fun i ↦ ⟨j.succAbove i, Fin.succAbove_ne j i⟩
      invFun := fun r ↦
        if h0 : r.1.1 < j.1 then ⟨r.1.1, by omega⟩
        else ⟨r.1.1 - 1, by
          have hlt := r.1.2
          have hne : r.1.1 ≠ j.1 := fun heq ↦ r.2 (Fin.ext heq)
          omega⟩
      left_inv := fun i ↦ by
        fin_cases j <;> fin_cases i <;> rfl
      right_inv := fun r ↦ by
        rcases r with ⟨⟨k, hk⟩, hne⟩
        fin_cases j <;> interval_cases k <;> simp at hne ⊢ ; rfl }

private lemma pmfEntropy_xor_joint :
    pmfShannonEntropyReal xorColliderPMF = 2 * Real.log 2 := by
  rw [pmfShannonEntropyReal_def]
  simp only [xorColliderPMF_apply]
  rw [sum_fin3_bool]
  simp [bool3, negMulLog_inv_four]
  ring

private lemma pmfEntropy_xor_coord (j : Fin 3) :
    pmfShannonEntropyReal (xorColliderPMF.map fun x : Fin 3 → Bool ↦ x j) = Real.log 2 := by
  rw [pmfShannonEntropyReal_def]
  have hmarg : ∀ b : Bool,
      (xorColliderPMF.map fun x : Fin 3 → Bool ↦ x j) b = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    rw [PMF.map_apply, tsum_fintype, sum_fin3_bool]
    fin_cases j <;> cases b <;>
      simp [bool3, xorColliderPMF_apply, ← two_mul, two_mul_inv_four_ennreal]
  simp_rw [hmarg]
  simp [negMulLog_inv_two]
  ring

private lemma eq_deleteAt_iff (j : Fin 3) (f : {k : Fin 3 // k ≠ j} → Bool) (x : Fin 3 → Bool) :
    f = deleteAt x j ↔ ∀ k (hk : k ≠ j), f ⟨k, hk⟩ = x k :=
  ⟨fun h k hk ↦ congrFun h ⟨k, hk⟩, fun h ↦ funext fun r ↦ h r.1 r.2⟩

private lemma pmfEntropy_xor_deleteAt (j : Fin 3) :
    pmfShannonEntropyReal (xorColliderPMF.map fun x : Fin 3 → Bool ↦ deleteAt x j) =
      2 * Real.log 2 := by
  rw [pmfShannonEntropyReal_def]
  rw [← (deleteAtFin2Equiv j).sum_comp, ← piFinTwoBool.symm.sum_comp, Fintype.sum_prod_type]
  have hsymm : ∀ b0 b1 : Bool, piFinTwoBool.symm (b0, b1) = bool2 b0 b1 := fun _ _ ↦ rfl
  have hmarg : ∀ b0 b1 : Bool,
      (xorColliderPMF.map fun x : Fin 3 → Bool ↦ deleteAt x j)
        (deleteAtFin2Equiv j (bool2 b0 b1)) =
      (4 : ℝ≥0∞)⁻¹ := by
    intro b0 b1
    rw [PMF.map_apply, tsum_fintype, sum_fin3_bool]
    simp only [eq_deleteAt_iff]
    fin_cases j <;> cases b0 <;> cases b1 <;>
      simp [bool3, bool2, xorColliderPMF_apply, deleteAtFin2Equiv, Equiv.piCongrLeft_apply,
        Fin.succAbove, Fin.forall_fin_succ]
  simp only [Fintype.sum_bool, hsymm]
  rw [hmarg false false, hmarg false true, hmarg true false, hmarg true true]
  simp [negMulLog_inv_four]
  ring

/-- **Non-vacuity witness for negative O-information (synergy)**: the three-bit XOR collider
`xorColliderPMF` has exact O-information $\Omega = -\log 2 < 0$. -/
theorem oInfoRV_xorColliderPMF :
    oInfoRV (fun (j : Fin 3) (x : Fin 3 → Bool) ↦ x j) xorColliderPMF.toMeasure = -Real.log 2 := by
  rw [oInfoRV_toMeasure_eq_oInfoPMF, oInfoPMF_def, pmfEntropy_xor_joint]
  simp_rw [pmfEntropy_xor_coord, pmfEntropy_xor_deleteAt]
  simp
  ring

/-- Strict negativity $\Omega < 0$ for `xorColliderPMF`. -/
theorem oInfoRV_xorColliderPMF_neg :
    oInfoRV (fun (j : Fin 3) (x : Fin 3 → Bool) ↦ x j) xorColliderPMF.toMeasure < 0 := by
  rw [oInfoRV_xorColliderPMF]
  exact neg_lt_zero.mpr (Real.log_pos (by norm_num))

/-- Three-bit copy Markov chain witness: $X_0 \sim \mathrm{Bernoulli}(1/2)$, $X_1 = X_0$,
$X_2 = X_1$. -/
def copyMarkovChainPMF : PMF (Fin 3 → Bool) :=
  markovChainPMF 3 fairBoolPMF (fun _ b ↦ PMF.pure b)

private lemma copyMarkovChainPMF_apply (x : Fin 3 → Bool) :
    copyMarkovChainPMF x = if x 1 = x 0 ∧ x 2 = x 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  have h1_def : markovChainPMF 1 fairBoolPMF (fun _ b ↦ PMF.pure b) =
      fairBoolPMF.map fun a (_ : Fin 1) ↦ a := rfl
  have h2 : markovChainPMF 2 fairBoolPMF (fun _ b ↦ PMF.pure b) =
      (markovChainPMF 1 fairBoolPMF (fun _ b ↦ PMF.pure b)).bind fun u ↦
        (PMF.pure (u 0)).map fun y ↦ Fin.snoc u y := rfl
  have h3 : copyMarkovChainPMF =
      (markovChainPMF 2 fairBoolPMF (fun _ b ↦ PMF.pure b)).bind fun v ↦
        (PMF.pure (v 1)).map fun y ↦ Fin.snoc v y := rfl
  rw [h3, snoc_bind_apply, h2, snoc_bind_apply]
  have h1 : (markovChainPMF 1 fairBoolPMF (fun _ b ↦ PMF.pure b))
      (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ x j.castSucc) i.castSucc) = fairBoolPMF (x 0) := by
    rw [h1_def, PMF.map_apply, tsum_fintype, Fintype.sum_eq_single (x 0)]
    · have heq : (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ x j.castSucc) i.castSucc) =
          fun _ : Fin 1 ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      simp [heq]
    · intro a ha
      have hne : (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ x j.castSucc) i.castSucc) ≠
          fun _ : Fin 1 ↦ a := fun h ↦ ha (congrFun h 0).symm
      simp [hne]
  rw [h1, fairBoolPMF_apply, PMF.pure_apply, PMF.pure_apply]
  by_cases h10 : x 1 = x 0 <;> by_cases h21 : x 2 = x 1 <;> simp [h10, h21]

private lemma pmfEntropy_copy_joint :
    pmfShannonEntropyReal copyMarkovChainPMF = Real.log 2 := by
  rw [pmfShannonEntropyReal_def]
  simp only [copyMarkovChainPMF_apply]
  rw [sum_fin3_bool]
  simp [bool3, negMulLog_inv_two]

private lemma pmfEntropy_copy_coord (j : Fin 3) :
    pmfShannonEntropyReal (copyMarkovChainPMF.map fun x : Fin 3 → Bool ↦ x j) = Real.log 2 := by
  rw [pmfShannonEntropyReal_def]
  have hmarg : ∀ b : Bool,
      (copyMarkovChainPMF.map fun x : Fin 3 → Bool ↦ x j) b = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    rw [PMF.map_apply, tsum_fintype, sum_fin3_bool]
    fin_cases j <;> cases b <;> simp [bool3, copyMarkovChainPMF_apply]
  simp_rw [hmarg]
  simp [negMulLog_inv_two]
  ring

private lemma pmfEntropy_copy_deleteAt (j : Fin 3) :
    pmfShannonEntropyReal (copyMarkovChainPMF.map fun x : Fin 3 → Bool ↦ deleteAt x j) =
      Real.log 2 := by
  rw [pmfShannonEntropyReal_def]
  rw [← (deleteAtFin2Equiv j).sum_comp, ← piFinTwoBool.symm.sum_comp, Fintype.sum_prod_type]
  have hsymm : ∀ b0 b1 : Bool, piFinTwoBool.symm (b0, b1) = bool2 b0 b1 := fun _ _ ↦ rfl
  have hmarg : ∀ b0 b1 : Bool,
      (copyMarkovChainPMF.map fun x : Fin 3 → Bool ↦ deleteAt x j)
        (deleteAtFin2Equiv j (bool2 b0 b1)) =
      if b0 = b1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro b0 b1
    rw [PMF.map_apply, tsum_fintype, sum_fin3_bool]
    simp only [eq_deleteAt_iff]
    fin_cases j <;> cases b0 <;> cases b1 <;>
      simp [bool3, bool2, copyMarkovChainPMF_apply, deleteAtFin2Equiv, Equiv.piCongrLeft_apply,
        Fin.succAbove, Fin.forall_fin_succ]
  simp only [Fintype.sum_bool, hsymm]
  rw [hmarg false false, hmarg false true, hmarg true false, hmarg true true]
  simp [negMulLog_inv_two]

/-- **Non-vacuity witness for positive O-information (redundancy)**: the three-bit copy
Markov chain `copyMarkovChainPMF` has exact O-information $\Omega = \log 2 > 0$. -/
theorem oInfoRV_copyMarkovChainPMF :
    oInfoRV (fun (j : Fin 3) (x : Fin 3 → Bool) ↦ x j) copyMarkovChainPMF.toMeasure =
      Real.log 2 := by
  rw [oInfoRV_toMeasure_eq_oInfoPMF, oInfoPMF_def, pmfEntropy_copy_joint]
  simp_rw [pmfEntropy_copy_coord, pmfEntropy_copy_deleteAt]
  simp
  ring

/-- Strict positivity $\Omega > 0$ for `copyMarkovChainPMF`. -/
theorem oInfoRV_copyMarkovChainPMF_pos :
    0 < oInfoRV (fun (j : Fin 3) (x : Fin 3 → Bool) ↦ x j) copyMarkovChainPMF.toMeasure := by
  rw [oInfoRV_copyMarkovChainPMF]
  exact Real.log_pos (by norm_num)

end ConcreteWitnesses

end Papers.arxiv_2610_03764
