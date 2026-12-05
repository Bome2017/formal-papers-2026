module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, "Optimal Online Discrepancy
   Minimization in Linear Time", arXiv:2607.04388, https://arxiv.org/abs/2607.04388. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04388.FixedPointWalk
public import Papers.arxiv_2607_04388.ThreeWayCoupling
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Gaussian Triplet Walk (Section 2, Algorithm 2 and Theorem 1)

Formalization of `Gaussian-Triplet-Walk` (`alg:online-gaussian-coupled-coloring`) and Theorem 1
(`thm:3gaussians`) from Ishaq Aden-Ali, *Optimal Online Discrepancy Minimization in Linear Time*
(`arXiv:2607.04388`):

- Initialization `initTriplet` satisfying `G_{0, 0} + G_{0, 1} + G_{0, 2} = 0` with each
  `G_{0, j} ~ N(0, I_d)`.
- Online state recursion `tripletState`, fractional signs `tripletFracSigns`, signs
  `tripletSign`, and prefix sums `tripletPrefixSum`, with explicit online causality
  (`tripletSign_eq_of_prefix_eq`).
- `three_gaussians`: Theorem 1 (`thm:3gaussians`), proving that for any sequence
  `v_1, ..., v_T ∈ ℝ^d` with `‖v_i‖₂ ≤ 1`, every sign satisfies `ε_t ∈ {-1, 1}`, every prefix sum
  decomposes as `∑_{i < t} ε_i v_i = G_{t, 0} + G_{t, 1} + G_{t, 2}` with each marginal
  `G_{t, j} ~ N(0, I_d)`, and the `Cslib.FreeM` real-RAM implementation `gaussianTripletWalkProg`
  computes the exact same output in `O(dT)` primitive real-RAM operations.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2607_04388

/-! ## Initialization of the three coupled standard Gaussians -/

/-- Initial Gaussian triplet from Algorithm 2 (lines 1–2):
`G_{0, 0} = G`, `G_{0, 1} = -(1/2) G + (√3/2) G'`, `G_{0, 2} = -(1/2) G - (√3/2) G'`. -/
noncomputable def initTriplet {d : ℕ} (G G' : EuclideanSpace ℝ (Fin d)) :
    Fin 3 → EuclideanSpace ℝ (Fin d) :=
  fun j ↦
    if j = 0 then G
    else if j = 1 then (-1 / 2 : ℝ) • G + (Real.sqrt 3 / 2) • G'
    else (-1 / 2 : ℝ) • G - (Real.sqrt 3 / 2) • G'

/-- The three initial Gaussian vectors sum identically to `0` (`S_0 = ∑_{j=1}^3 G_{0, j}`). -/
theorem initTriplet_sum_eq_zero {d : ℕ} (G G' : EuclideanSpace ℝ (Fin d)) :
    initTriplet G G' 0 + initTriplet G G' 1 + initTriplet G G' 2 = 0 := by
  ext k
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [initTriplet, h10, h20, h21, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  ring

/-- Any orthogonal linear combination `α • G + β • G'` (`α² + β² = 1`) of the two independent
standard Gaussians in `GaussianTripletSpace d T` has marginal law `N(0, I_d)`. -/
theorem hasLaw_linearComb_stdGaussian {d T : ℕ} {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1) :
    HasLaw (fun ω : GaussianTripletSpace d T ↦ α • ω.1 + β • ω.2.1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianTripletMeasure d T) := by
  refine ⟨by fun_prop, ?_⟩
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hcomp : (fun ω : GaussianTripletSpace d T ↦ α • ω.1 + β • ω.2.1) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ∘
        (Prod.map (α • ·) (β • ·) ∘ (fun ω : GaussianTripletSpace d T ↦ (ω.1, ω.2.1))) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_pair_gaussianTripletMeasure d T,
    ← Measure.map_prod_map μ μ (by fun_prop) (by fun_prop)]
  have : IsProbabilityMeasure (μ.map (α • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (β • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure
      (((μ.map (α • ·)).prod (μ.map (β • ·))).map (fun p ↦ p.1 + p.2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  ext ξ
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul, charFun_map_smul,
    charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs]
  push_cast
  have hα : ((|α| : ℝ) : ℂ) ^ 2 = (α : ℂ) ^ 2 := by exact_mod_cast sq_abs α
  have hβ : ((|β| : ℝ) : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast sq_abs β
  have hcast : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast hαβ
  calc
    -(↑|α| * ↑‖ξ‖) ^ 2 / (2 : ℂ) + -(↑|β| * ↑‖ξ‖) ^ 2 / (2 : ℂ)
        = -(↑|α| ^ 2 * ↑‖ξ‖ ^ 2) / (2 : ℂ) + -(↑|β| ^ 2 * ↑‖ξ‖ ^ 2) / (2 : ℂ) := by ring
    _ = -((↑α ^ 2 + ↑β ^ 2) * ↑‖ξ‖ ^ 2) / (2 : ℂ) := by rw [hα, hβ]; ring
    _ = -(↑‖ξ‖ ^ 2) / (2 : ℂ) := by rw [hcast, one_mul]

/-- Each initial component `G_{0, j}` has marginal distribution `N(0, I_d)`. -/
theorem hasLaw_initTriplet {d T : ℕ} (j : Fin 3) :
    HasLaw (fun ω : GaussianTripletSpace d T ↦ initTriplet ω.1 ω.2.1 j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianTripletMeasure d T) := by
  fin_cases j
  · change HasLaw (fun ω : GaussianTripletSpace d T ↦ initTriplet ω.1 ω.2.1 0) _ _
    have h : (fun ω : GaussianTripletSpace d T ↦ initTriplet ω.1 ω.2.1 0) =
        (fun ω ↦ (1 : ℝ) • ω.1 + (0 : ℝ) • ω.2.1) := by
      funext ω; simp [initTriplet]
    rw [h]
    exact hasLaw_linearComb_stdGaussian (by norm_num)
  · change HasLaw (fun ω : GaussianTripletSpace d T ↦ initTriplet ω.1 ω.2.1 1) _ _
    have h : (fun ω : GaussianTripletSpace d T ↦ initTriplet ω.1 ω.2.1 1) =
        (fun ω ↦ (-1 / 2 : ℝ) • ω.1 + (Real.sqrt 3 / 2) • ω.2.1) := by
      funext ω; simp [initTriplet]
    rw [h]
    refine hasLaw_linearComb_stdGaussian ?_
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    linarith
  · change HasLaw (fun ω : GaussianTripletSpace d T ↦ initTriplet ω.1 ω.2.1 2) _ _
    have h : (fun ω : GaussianTripletSpace d T ↦ initTriplet ω.1 ω.2.1 2) =
        (fun ω ↦ (-1 / 2 : ℝ) • ω.1 + (-(Real.sqrt 3 / 2)) • ω.2.1) := by
      funext ω; simp [initTriplet, sub_eq_add_neg]
    rw [h]
    refine hasLaw_linearComb_stdGaussian ?_
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    linarith

/-! ## Online recursion of `Gaussian-Triplet-Walk` (Algorithm 2) -/

/-- Recursive auxiliary definition of the three auxiliary Gaussian walk states `(G_{k, j})_{j=0}^2`
after processing the first `k ≤ T` arriving vectors `v_0, ..., v_{k-1}`. -/
noncomputable def tripletWalkAux {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (G G' : EuclideanSpace ℝ (Fin d)) (U : Fin T → ℝ) :
    (k : ℕ) → k ≤ T → (Fin 3 → EuclideanSpace ℝ (Fin d))
  | 0, _ => initTriplet G G'
  | k + 1, hk =>
      let prev := tripletWalkAux v G G' U k (Nat.le_of_succ_le hk)
      let vt := v ⟨k, hk⟩
      let δ := threeWayCouplingStep
        (fun j ↦ probPlus vt (prev j))
        (fun j ↦ probMinus vt (prev j))
        (U ⟨k, hk⟩)
      fun j ↦ prev j + (δ j : ℝ) • vt

/-- State `(G_{t, 0}, G_{t, 1}, G_{t, 2})` of Algorithm 2 after `t` arrivals (`0 ≤ t ≤ T`). -/
noncomputable def tripletState {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) (ω : GaussianTripletSpace d T) : Fin 3 → EuclideanSpace ℝ (Fin d) :=
  tripletWalkAux v ω.1 ω.2.1 ω.2.2 t.1 (Nat.le_of_lt_succ t.2)

/-- Coupled fractional signs `(δ_{t, 0}, δ_{t, 1}, δ_{t, 2}) ∈ {-1, 0, 1}^3` chosen at step `t`
by calling `Three-Way-Coupling` on `(p_{t, j}^+, p_{t, j}^-)_{j=0}^2`. -/
noncomputable def tripletFracSigns {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (ω : GaussianTripletSpace d T) : Fin 3 → ℤ :=
  threeWayCouplingStep
    (fun j ↦ probPlus (v t) (tripletState v t.castSucc ω j))
    (fun j ↦ probMinus (v t) (tripletState v t.castSucc ω j))
    (ω.2.2 t)

/-- Output sign `ε_t = δ_{t, 0} + δ_{t, 1} + δ_{t, 2}` chosen online upon receiving `v_t`. -/
noncomputable def tripletSign {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (ω : GaussianTripletSpace d T) : ℤ :=
  ∑ j : Fin 3, tripletFracSigns v t ω j

/-- Prefix sum `S_t = ∑_{i < t} ε_i v_i` after `t` arrivals (`0 ≤ t ≤ T`). -/
noncomputable def tripletPrefixSum {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) (ω : GaussianTripletSpace d T) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t.1), (tripletSign v i ω : ℝ) • v i

/-- Initial state equation: `tripletState v 0 ω = initTriplet ω.1 ω.2.1`. -/
theorem tripletState_zero {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (ω : GaussianTripletSpace d T) :
    tripletState v 0 ω = initTriplet ω.1 ω.2.1 := by
  rfl

/-- State update equation: `G_{t+1, j} = G_{t, j} + δ_{t, j} v_t`. -/
theorem tripletState_succ {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (ω : GaussianTripletSpace d T) (j : Fin 3) :
    tripletState v t.succ ω j =
      tripletState v t.castSucc ω j + (tripletFracSigns v t ω j : ℝ) • v t := by
  rfl

/-- Prefix sum at `t = 0` is `0`. -/
theorem tripletPrefixSum_zero {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (ω : GaussianTripletSpace d T) : tripletPrefixSum v 0 ω = 0 := by
  unfold tripletPrefixSum
  simp

/-- Prefix sum recurrence: `S_{t+1} = S_t + ε_t v_t`. -/
theorem tripletPrefixSum_succ {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (ω : GaussianTripletSpace d T) :
    tripletPrefixSum v t.succ ω =
      tripletPrefixSum v t.castSucc ω + (tripletSign v t ω : ℝ) • v t := by
  unfold tripletPrefixSum
  have hfilter : Finset.univ.filter (fun i : Fin T ↦ i.1 < t.succ.1) =
      insert t (Finset.univ.filter (fun i : Fin T ↦ i.1 < t.castSucc.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
    tauto
  have hnotmem : t ∉ Finset.univ.filter (fun i : Fin T ↦ i.1 < t.castSucc.1) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- Final prefix sum equals the full signed sum `∑_{i : Fin T} ε_i v_i`. -/
theorem tripletPrefixSum_last {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (ω : GaussianTripletSpace d T) :
    tripletPrefixSum v (Fin.last T) ω = ∑ i : Fin T, (tripletSign v i ω : ℝ) • v i := by
  unfold tripletPrefixSum
  congr 1
  ext i
  simp

/-- **Deterministic Gaussian triplet decomposition**: for every `t` and every `ω`,
`S_t = G_{t, 0} + G_{t, 1} + G_{t, 2}`. -/
theorem tripletPrefixSum_eq_sum_tripletState {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) (ω : GaussianTripletSpace d T) :
    tripletPrefixSum v t ω =
      tripletState v t ω 0 + tripletState v t ω 1 + tripletState v t ω 2 := by
  refine Fin.inductionOn t ?_ ?_
  · rw [tripletPrefixSum_zero, tripletState_zero, initTriplet_sum_eq_zero]
  · intro i ih
    rw [tripletPrefixSum_succ, ih, tripletState_succ, tripletState_succ, tripletState_succ]
    unfold tripletSign
    rw [Fin.sum_univ_three]
    push_cast
    rw [add_smul, add_smul]
    abel

/-- **Deterministic sign guarantee**: if `‖v_t‖ ≤ 1`, then `δ_{t, j} ∈ {-1, 0, 1}` and
`ε_t ∈ {-1, 1}` deterministically for every `ω`. -/
theorem tripletSign_mem_pm_one {d T : ℕ} {v : Fin T → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ t, ‖v t‖ ≤ 1) (t : Fin T) (ω : GaussianTripletSpace d T) :
    (∀ j : Fin 3, tripletFracSigns v t ω j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      tripletSign v t ω ∈ ({-1, 1} : Set ℤ) := by
  have hnice : ∀ j : Fin 3,
      probPlus (v t) (tripletState v t.castSucc ω j) ≤ 1 / 3 ∧
      probMinus (v t) (tripletState v t.castSucc ω j) ≤ 1 / 3 ∧
      1 / 3 ≤ probPlus (v t) (tripletState v t.castSucc ω j) +
        probMinus (v t) (tripletState v t.castSucc ω j) :=
    fun j ↦ nice_probs (hv t) (tripletState v t.castSucc ω j)
  exact threeWayCouplingStep_deterministic
    (fun j ↦ probPlus_nonneg _ _) (fun j ↦ (hnice j).1)
    (fun j ↦ probMinus_nonneg _ _) (fun j ↦ (hnice j).2.1)
    (fun j ↦ (hnice j).2.2) (ω.2.2 t)

/-! ## Online causality and measurability -/

private lemma tripletWalkAux_congr {d T : ℕ} {v v' : Fin T → EuclideanSpace ℝ (Fin d)}
    {G G' : EuclideanSpace ℝ (Fin d)} {U U' : Fin T → ℝ} :
    ∀ (k : ℕ) (hk : k ≤ T),
      (∀ i : Fin T, i.1 < k → v i = v' i) →
      (∀ i : Fin T, i.1 < k → U i = U' i) →
      tripletWalkAux v G G' U k hk = tripletWalkAux v' G G' U' k hk
  | 0, _, _, _ => rfl
  | k + 1, hk, hv_eq, hU_eq => by
      have ih := tripletWalkAux_congr (G := G) (G' := G') k (Nat.le_of_succ_le hk)
        (fun i hi ↦ hv_eq i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hU_eq i (Nat.lt_succ_of_lt hi))
      have hvt : v ⟨k, hk⟩ = v' ⟨k, hk⟩ := hv_eq ⟨k, hk⟩ (Nat.lt_succ_self k)
      have hUt : U ⟨k, hk⟩ = U' ⟨k, hk⟩ := hU_eq ⟨k, hk⟩ (Nat.lt_succ_self k)
      unfold tripletWalkAux
      simp only [ih, hvt, hUt]

/-- **Online causality**: `tripletSign v t ω` depends only on the prefix `(v_0, ..., v_t)` and the
random draws `(G, G', U_0, ..., U_t)`, never on future vectors `v_s` (`s > t`). -/
theorem tripletSign_eq_of_prefix_eq {d T : ℕ} {v v' : Fin T → EuclideanSpace ℝ (Fin d)}
    (t : Fin T) {ω ω' : GaussianTripletSpace d T}
    (hG : ω.1 = ω'.1) (hG' : ω.2.1 = ω'.2.1)
    (hv : ∀ i : Fin T, i.1 ≤ t.1 → v i = v' i)
    (hU : ∀ i : Fin T, i.1 ≤ t.1 → ω.2.2 i = ω'.2.2 i) :
    tripletSign v t ω = tripletSign v' t ω' := by
  have hst : tripletState v t.castSucc ω = tripletState v' t.castSucc ω' := by
    unfold tripletState
    rw [hG, hG']
    exact tripletWalkAux_congr t.1 (Nat.le_of_lt_succ t.castSucc.2)
      (fun i hi ↦ hv i (le_of_lt hi)) (fun i hi ↦ hU i (le_of_lt hi))
  unfold tripletSign tripletFracSigns
  rw [hst, hv t le_rfl, hU t le_rfl]

/-- Updating `U` at coordinate `t` does not change the prior state `tripletState v t.castSucc`. -/
private lemma tripletState_update_eq {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (G G' : EuclideanSpace ℝ (Fin d)) (U : Fin T → ℝ) (u : ℝ) :
    tripletState v t.castSucc (G, G', Function.update U t u) =
      tripletState v t.castSucc (G, G', U) := by
  unfold tripletState
  refine tripletWalkAux_congr t.1 (Nat.le_of_lt_succ t.castSucc.2) (fun _ _ ↦ rfl) ?_
  intro i hi
  have hne : i ≠ t := fun heq ↦ by subst heq; exact lt_irrefl _ hi
  exact Function.update_of_ne hne u U

private lemma measurable_tripletWalkAux {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      Measurable (fun ω : GaussianTripletSpace d T ↦ tripletWalkAux v ω.1 ω.2.1 ω.2.2 k hk)
  | 0, _ => by
      rw [measurable_pi_iff]
      intro j
      unfold tripletWalkAux initTriplet
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; fun_prop
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; fun_prop
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]; fun_prop
  | k + 1, hk => by
      have ih := measurable_tripletWalkAux v k (Nat.le_of_succ_le hk)
      have hp : Measurable (fun ω : GaussianTripletSpace d T ↦
          fun j : Fin 3 ↦ probPlus (v ⟨k, hk⟩) (tripletWalkAux v ω.1 ω.2.1 ω.2.2 k
            (Nat.le_of_succ_le hk) j)) := by
        rw [measurable_pi_iff]
        intro j
        exact (measurable_probPlus (v ⟨k, hk⟩)).comp ((measurable_pi_apply j).comp ih)
      have hm : Measurable (fun ω : GaussianTripletSpace d T ↦
          fun j : Fin 3 ↦ probMinus (v ⟨k, hk⟩) (tripletWalkAux v ω.1 ω.2.1 ω.2.2 k
            (Nat.le_of_succ_le hk) j)) := by
        rw [measurable_pi_iff]
        intro j
        exact (measurable_probMinus (v ⟨k, hk⟩)).comp ((measurable_pi_apply j).comp ih)
      have hU : Measurable (fun ω : GaussianTripletSpace d T ↦ ω.2.2 ⟨k, hk⟩) :=
        (measurable_pi_apply (⟨k, hk⟩ : Fin T)).comp (measurable_snd.comp measurable_snd)
      have hδ : Measurable (fun ω : GaussianTripletSpace d T ↦
          threeWayCouplingStep
            (fun j ↦ probPlus (v ⟨k, hk⟩) (tripletWalkAux v ω.1 ω.2.1 ω.2.2 k
              (Nat.le_of_succ_le hk) j))
            (fun j ↦ probMinus (v ⟨k, hk⟩) (tripletWalkAux v ω.1 ω.2.1 ω.2.2 k
              (Nat.le_of_succ_le hk) j))
            (ω.2.2 ⟨k, hk⟩)) :=
        measurable_threeWayCouplingStep.comp ((hp.prodMk hm).prodMk hU)
      rw [measurable_pi_iff]
      intro j
      have hprev : Measurable (fun ω : GaussianTripletSpace d T ↦
          tripletWalkAux v ω.1 ω.2.1 ω.2.2 k (Nat.le_of_succ_le hk) j) :=
        (measurable_pi_apply j).comp ih
      have hδr : Measurable (fun ω : GaussianTripletSpace d T ↦
          ((threeWayCouplingStep
            (fun j ↦ probPlus (v ⟨k, hk⟩) (tripletWalkAux v ω.1 ω.2.1 ω.2.2 k
              (Nat.le_of_succ_le hk) j))
            (fun j ↦ probMinus (v ⟨k, hk⟩) (tripletWalkAux v ω.1 ω.2.1 ω.2.2 k
              (Nat.le_of_succ_le hk) j))
            (ω.2.2 ⟨k, hk⟩) j : ℤ) : ℝ)) :=
        (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
          ((measurable_pi_apply j).comp hδ)
      exact hprev.add (hδr.smul_const (v ⟨k, hk⟩))

/-- Measurability of `tripletState v t`. -/
@[fun_prop]
theorem measurable_tripletState {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) : Measurable (tripletState v t) :=
  measurable_tripletWalkAux v t.1 (Nat.le_of_lt_succ t.2)

/-- Measurability of each coordinate `tripletState v t · j`. -/
@[fun_prop]
theorem measurable_tripletState_coord {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) (j : Fin 3) :
    Measurable (fun ω : GaussianTripletSpace d T ↦ tripletState v t ω j) :=
  (measurable_pi_apply j).comp (measurable_tripletState v t)

/-- Measurability of `tripletFracSigns v t`. -/
@[fun_prop]
theorem measurable_tripletFracSigns {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : Measurable (tripletFracSigns v t) := by
  have hp : Measurable (fun ω : GaussianTripletSpace d T ↦
      fun j : Fin 3 ↦ probPlus (v t) (tripletState v t.castSucc ω j)) := by
    rw [measurable_pi_iff]
    intro j
    exact (measurable_probPlus (v t)).comp (measurable_tripletState_coord v t.castSucc j)
  have hm : Measurable (fun ω : GaussianTripletSpace d T ↦
      fun j : Fin 3 ↦ probMinus (v t) (tripletState v t.castSucc ω j)) := by
    rw [measurable_pi_iff]
    intro j
    exact (measurable_probMinus (v t)).comp (measurable_tripletState_coord v t.castSucc j)
  have hU : Measurable (fun ω : GaussianTripletSpace d T ↦ ω.2.2 t) :=
    (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
  exact measurable_threeWayCouplingStep.comp ((hp.prodMk hm).prodMk hU)

/-- Measurability of `tripletSign v t`. -/
@[fun_prop]
theorem measurable_tripletSign {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : Measurable (tripletSign v t) := by
  unfold tripletSign
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (measurable_pi_apply j).comp (measurable_tripletFracSigns v t)

/-- Measurability of `tripletPrefixSum v t`. -/
@[fun_prop]
theorem measurable_tripletPrefixSum {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) : Measurable (tripletPrefixSum v t) := by
  unfold tripletPrefixSum
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hsr : Measurable (fun ω : GaussianTripletSpace d T ↦ (tripletSign v i ω : ℝ)) :=
    (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp (measurable_tripletSign v i)
  exact hsr.smul_const (v i)

/-! ## Marginal Gaussian invariance by induction (Theorem 1) -/

private lemma measure_tripletState_inter_tripletFracSigns {d T : ℕ}
    {v : Fin T → EuclideanSpace ℝ (Fin d)} (hv : ∀ t, ‖v t‖ ≤ 1)
    (t : Fin T) (j : Fin 3) (s : ℤ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (hp_meas : Measurable p)
    (hp_spec : ∀ (a b : Fin 3 → ℝ),
      (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1 / 3) →
      (∀ i, 0 ≤ b i) → (∀ i, b i ≤ 1 / 3) →
      (∀ i, 1 / 3 ≤ a i + b i) →
      ∀ x : EuclideanSpace ℝ (Fin d),
        a j = probPlus (v t) x → b j = probMinus (v t) x →
        TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = s} =
          ENNReal.ofReal (p x))
    (hIH : HasLaw (fun ω ↦ tripletState v t.castSucc ω j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianTripletMeasure d T))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    gaussianTripletMeasure d T
      ((fun ω ↦ tripletState v t.castSucc ω j) ⁻¹' A ∩
        {ω | tripletFracSigns v t ω j = s}) =
      ∫⁻ x in A, ENNReal.ofReal (p x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  classical
  set Eset : Set (GaussianTripletSpace d T) :=
    (fun ω ↦ tripletState v t.castSucc ω j) ⁻¹' A ∩ {ω | tripletFracSigns v t ω j = s}
  have hEset : MeasurableSet Eset :=
    ((measurable_tripletState_coord v t.castSucc j) hA).inter
      (((measurable_pi_apply j).comp (measurable_tripletFracSigns v t))
        (measurableSet_singleton s))
  have hInd_meas : Measurable (Eset.indicator (1 : GaussianTripletSpace d T → ℝ≥0∞)) :=
    measurable_const.indicator hEset
  -- Step 1: Express the probability as an iterated integral and refresh coordinate `U_t`.
  have hstep1 : gaussianTripletMeasure d T Eset =
      ∫⁻ g1, ∫⁻ g2, ∫⁻ U,
        (∫⁻ u, Eset.indicator (1 : GaussianTripletSpace d T → ℝ≥0∞)
          (g1, g2, Function.update U t u) ∂TauCeti.Probability.uniformMeasure 0 1)
        ∂(Measure.pi fun _ : Fin T ↦ TauCeti.Probability.uniformMeasure 0 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [← lintegral_indicator_one hEset, lintegral_gaussianTripletMeasure hInd_meas]
    refine lintegral_congr fun g1 ↦ lintegral_congr fun g2 ↦ ?_
    have hm2 : Measurable (fun U : Fin T → ℝ ↦
        Eset.indicator (1 : GaussianTripletSpace d T → ℝ≥0∞) (g1, g2, U)) :=
      hInd_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact (TauCeti.lintegral_pi_update
      (fun _ : Fin T ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1) hm2 t).symm
  -- Step 2: Evaluate the inner `u` integral using causality and Lemma 6 (`hp_spec`).
  have hinner : ∀ (g1 g2 : EuclideanSpace ℝ (Fin d)) (U : Fin T → ℝ),
      (∫⁻ u, Eset.indicator (1 : GaussianTripletSpace d T → ℝ≥0∞)
          (g1, g2, Function.update U t u) ∂TauCeti.Probability.uniformMeasure 0 1) =
        A.indicator (fun x ↦ ENNReal.ofReal (p x))
          (tripletState v t.castSucc (g1, g2, U) j) := by
    intro g1 g2 U
    set st := tripletState v t.castSucc (g1, g2, U)
    set a : Fin 3 → ℝ := fun i ↦ probPlus (v t) (st i)
    set b : Fin 3 → ℝ := fun i ↦ probMinus (v t) (st i)
    have hnice : ∀ i, a i ≤ 1 / 3 ∧ b i ≤ 1 / 3 ∧ 1 / 3 ≤ a i + b i :=
      fun i ↦ nice_probs (hv t) (st i)
    by_cases hmem : st j ∈ A
    · have hfn : (fun u : ℝ ↦ Eset.indicator (1 : GaussianTripletSpace d T → ℝ≥0∞)
          (g1, g2, Function.update U t u)) =
          {u : ℝ | threeWayCouplingStep a b u j = s}.indicator 1 := by
        funext u
        have hupd := tripletState_update_eq v t g1 g2 U u
        have hfrac : tripletFracSigns v t (g1, g2, Function.update U t u) =
            threeWayCouplingStep a b u := by
          unfold tripletFracSigns
          rw [hupd]
          dsimp only
          rw [Function.update_self]
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Pi.one_apply, Eset, hupd, hfrac, st, hmem, true_and]
      have hmeas_u : MeasurableSet {u : ℝ | threeWayCouplingStep a b u j = s} :=
        ((measurable_pi_apply j).comp
          (measurable_threeWayCouplingStep.comp
            ((measurable_const (a := (a, b))).prodMk measurable_id)))
          (measurableSet_singleton s)
      rw [hfn, lintegral_indicator_one hmeas_u, Set.indicator_of_mem hmem]
      exact hp_spec a b (fun i ↦ probPlus_nonneg _ _) (fun i ↦ (hnice i).1)
        (fun i ↦ probMinus_nonneg _ _) (fun i ↦ (hnice i).2.1)
        (fun i ↦ (hnice i).2.2) (st j) rfl rfl
    · have hfn : (fun u : ℝ ↦ Eset.indicator (1 : GaussianTripletSpace d T → ℝ≥0∞)
          (g1, g2, Function.update U t u)) = fun _ ↦ 0 := by
        funext u
        have hupd := tripletState_update_eq v t g1 g2 U u
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Eset, hupd, st, hmem, false_and, ↓reduceIte]
      rw [hfn, lintegral_zero, Set.indicator_of_notMem hmem]
  -- Step 3: Fold back into `gaussianTripletMeasure d T` and change variables via `hIH`.
  rw [hstep1]
  simp_rw [hinner]
  have htarget_meas : Measurable (fun ω : GaussianTripletSpace d T ↦
      A.indicator (fun x ↦ ENNReal.ofReal (p x)) (tripletState v t.castSucc ω j)) :=
    ((hp_meas.ennreal_ofReal).indicator hA).comp (measurable_tripletState_coord v t.castSucc j)
  rw [← lintegral_gaussianTripletMeasure htarget_meas,
    ← lintegral_map ((hp_meas.ennreal_ofReal).indicator hA)
      (measurable_tripletState_coord v t.castSucc j), hIH.map_eq, lintegral_indicator hA]

/-- Every auxiliary Gaussian walk `G_{t, j}` maintains the exact marginal distribution `N(0, I_d)`
for all `0 ≤ t ≤ T` and `j ∈ Fin 3`. -/
theorem tripletState_hasLaw_stdGaussian {d T : ℕ} {v : Fin T → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ t, ‖v t‖ ≤ 1) (t : Fin (T + 1)) (j : Fin 3) :
    HasLaw (fun ω ↦ tripletState v t ω j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianTripletMeasure d T) := by
  induction t using Fin.inductionOn with
  | zero =>
      exact hasLaw_initTriplet j
  | succ i ih =>
      have hupd : (fun ω ↦ tripletState v i.succ ω j) =
          (fun ω ↦ tripletState v i.castSucc ω j + (tripletFracSigns v i ω j : ℝ) • v i) := by
        funext ω; exact tripletState_succ v i ω j
      rw [hupd]
      refine gaussian_markov_chain (v i) ih ?_ ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun ω ↦ (tripletSign_mem_pm_one hv i ω).1 j
      · exact ((measurable_pi_apply j).comp (measurable_tripletFracSigns v i)).aemeasurable
      · intro A hA
        exact measure_tripletState_inter_tripletFracSigns hv i j (-1) (probMinus (v i))
          (measurable_probMinus (v i))
          (fun a b ha0 ha1 hb0 hb1 hsum x _ hb ↦ by
            rw [((three_way_coupling ha0 ha1 hb0 hb1 hsum).2 j).2.1, hb])
          ih hA
      · intro A hA
        exact measure_tripletState_inter_tripletFracSigns hv i j 1 (probPlus (v i))
          (measurable_probPlus (v i))
          (fun a b ha0 ha1 hb0 hb1 hsum x ha _ ↦ by
            rw [((three_way_coupling ha0 ha1 hb0 hb1 hsum).2 j).1, ha])
          ih hA
      · intro A hA
        exact measure_tripletState_inter_tripletFracSigns hv i j 0 (probZero (v i))
          (measurable_probZero (v i))
          (fun a b ha0 ha1 hb0 hb1 hsum x ha hb ↦ by
            rw [((three_way_coupling ha0 ha1 hb0 hb1 hsum).2 j).2.2, ha, hb]
            congr 1
            linarith [probPlus_add_probMinus_add_probZero (v i) x])
          ih hA

/-! ## Unit-cost real-RAM implementation of Algorithm 2 (`O(dT)` time) -/

/-- Sequence a `Fin n`-indexed family of `Cslib.FreeM` computations. -/
def seqFinProg {F : Type → Type} {α : Type} :
    ∀ {n : ℕ}, (Fin n → Cslib.FreeM F α) → Cslib.FreeM F (Fin n → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
      let head ← f 0
      let tail ← seqFinProg (fun i ↦ f i.succ)
      return Fin.cons head tail

private theorem eval_seqFinProg {F : Type → Type} {α : Type}
    (oracle : {ι : Type} → F ι → ι) :
    ∀ {n : ℕ} (f : Fin n → Cslib.FreeM F α),
      (seqFinProg f).eval oracle = fun i ↦ (f i).eval oracle
  | 0, _ => by
      funext i; exact Fin.elim0 i
  | _ + 1, f => by
      simp only [seqFinProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
        eval_seqFinProg oracle]
      funext i
      refine Fin.cases ?_ ?_ i <;> simp

private theorem countQueries_seqFinProg {F : Type → Type} {α : Type}
    (oracle : {ι : Type} → F ι → ι) :
    ∀ {n : ℕ} (f : Fin n → Cslib.FreeM F α),
      (seqFinProg f).countQueries oracle = ∑ i : Fin n, (f i).countQueries oracle
  | 0, _ => by simp [seqFinProg]
  | _ + 1, f => by
      simp only [seqFinProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
        countQueries_seqFinProg oracle, add_zero, Fin.sum_univ_succ]

/-- Sum a `Fin n`-indexed family of real-RAM computations using `n` additions. -/
def sumFinProg : ∀ {n : ℕ}, (Fin n → Cslib.FreeM RealRAMOp ℝ) → Cslib.FreeM RealRAMOp ℝ
  | 0, _ => pure 0
  | _ + 1, f => do
      let head ← f 0
      let tail ← sumFinProg (fun i ↦ f i.succ)
      RealRAMOp.doAdd head tail

private theorem eval_honest_sumFinProg {d T : ℕ} (ω : GaussianTripletSpace d T) :
    ∀ {n : ℕ} (f : Fin n → Cslib.FreeM RealRAMOp ℝ),
      (sumFinProg f).eval (RealRAMOp.honest ω) = ∑ i : Fin n, (f i).eval (RealRAMOp.honest ω)
  | 0, _ => by simp [sumFinProg]
  | _ + 1, f => by
      simp only [sumFinProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, RealRAMOp.honest_add,
        eval_honest_sumFinProg ω, Fin.sum_univ_succ]

private theorem countQueries_sumFinProg (oracle : {ι : Type} → RealRAMOp ι → ι) :
    ∀ {n : ℕ} (f : Fin n → Cslib.FreeM RealRAMOp ℝ),
      (sumFinProg f).countQueries oracle = (∑ i : Fin n, (f i).countQueries oracle) + n
  | 0, _ => by simp [sumFinProg]
  | n + 1, f => by
      simp only [sumFinProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
        countQueries_sumFinProg oracle, Fin.sum_univ_succ]
      omega

/-- Sample a `d`-dimensional standard Gaussian vector in `d` queries. -/
def sampleGaussianVecProg (d : ℕ) (which : Bool) :
    Cslib.FreeM RealRAMOp (EuclideanSpace ℝ (Fin d)) := do
  let coords ← seqFinProg (fun k : Fin d ↦ RealRAMOp.doSampleGaussian which k.1)
  return WithLp.toLp 2 coords

private theorem eval_honest_sampleGaussianVecProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (which : Bool) :
    (sampleGaussianVecProg d which).eval (RealRAMOp.honest ω) = if which then ω.2.1 else ω.1 := by
  simp only [sampleGaussianVecProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
    eval_seqFinProg, Cslib.FreeM.eval_lift]
  ext k
  cases which <;> simp

private theorem countQueries_sampleGaussianVecProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    (d : ℕ) (which : Bool) :
    (sampleGaussianVecProg d which).countQueries oracle = d := by
  simp [sampleGaussianVecProg, countQueries_seqFinProg]

/-- Compute `α • x + β • y` coordinatewise in `3 * d` queries. -/
def linCombVecProg {d : ℕ} (α β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    Cslib.FreeM RealRAMOp (EuclideanSpace ℝ (Fin d)) := do
  let coords ← seqFinProg fun k : Fin d ↦ do
    let a ← RealRAMOp.doMul α (x k)
    let b ← RealRAMOp.doMul β (y k)
    RealRAMOp.doAdd a b
  return WithLp.toLp 2 coords

private theorem eval_honest_linCombVecProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (α β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    (linCombVecProg α β x y).eval (RealRAMOp.honest ω) = α • x + β • y := by
  simp only [linCombVecProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, eval_seqFinProg,
    Cslib.FreeM.eval_lift, RealRAMOp.honest_mul, RealRAMOp.honest_add]
  ext k
  simp

private theorem countQueries_linCombVecProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    {d : ℕ} (α β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    (linCombVecProg α β x y).countQueries oracle = 3 * d := by
  simp only [linCombVecProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
    countQueries_seqFinProg, Cslib.FreeM.countQueries_lift, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, add_zero]
  omega

/-- Compute the Euclidean inner product `⟪x, y⟫` in `2 * d` queries. -/
def dotProg {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : Cslib.FreeM RealRAMOp ℝ :=
  sumFinProg fun k : Fin d ↦ RealRAMOp.doMul (x k) (y k)

private theorem eval_honest_dotProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (dotProg x y).eval (RealRAMOp.honest ω) = ⟪x, y⟫ := by
  simp only [dotProg, eval_honest_sumFinProg, Cslib.FreeM.eval_lift, RealRAMOp.honest_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private theorem countQueries_dotProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (dotProg x y).countQueries oracle = 2 * d := by
  simp only [dotProg, countQueries_sumFinProg, Cslib.FreeM.countQueries_lift, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Compute `x + s • v` coordinatewise in `2 * d` queries. -/
def updateVecProg {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (s : ℤ) :
    Cslib.FreeM RealRAMOp (EuclideanSpace ℝ (Fin d)) := do
  let coords ← seqFinProg fun k : Fin d ↦ do
    let p ← RealRAMOp.doMul (s : ℝ) (v k)
    RealRAMOp.doAdd (x k) p
  return WithLp.toLp 2 coords

private theorem eval_honest_updateVecProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (x v : EuclideanSpace ℝ (Fin d)) (s : ℤ) :
    (updateVecProg x v s).eval (RealRAMOp.honest ω) = x + (s : ℝ) • v := by
  simp only [updateVecProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, eval_seqFinProg,
    Cslib.FreeM.eval_lift, RealRAMOp.honest_mul, RealRAMOp.honest_add]
  ext k
  simp

private theorem countQueries_updateVecProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (s : ℤ) :
    (updateVecProg x v s).countQueries oracle = 2 * d := by
  simp only [updateVecProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
    countQueries_seqFinProg, Cslib.FreeM.countQueries_lift, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, add_zero]
  omega

/-- Compute `(p_v^+(x), p_v^-(x))` from `ip = ⟪x, v⟫` and `halfNormSq = ‖v‖² / 2` in `9` queries. -/
noncomputable def probPairProg (halfNormSq ip : ℝ) : Cslib.FreeM RealRAMOp (ℝ × ℝ) := do
  let negIp ← RealRAMOp.doSub 0 ip
  let ePos ← RealRAMOp.doExp (← RealRAMOp.doSub negIp halfNormSq)
  let pPos ← RealRAMOp.doMul (1 / 3 : ℝ) (← RealRAMOp.doMin 1 ePos)
  let eNeg ← RealRAMOp.doExp (← RealRAMOp.doSub ip halfNormSq)
  let pNeg ← RealRAMOp.doMul (1 / 3 : ℝ) (← RealRAMOp.doMin 1 eNeg)
  return (pPos, pNeg)

private theorem eval_honest_probPairProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (v x : EuclideanSpace ℝ (Fin d)) :
    (probPairProg (‖v‖ ^ 2 / 2) ⟪x, v⟫).eval (RealRAMOp.honest ω) =
      (probPlus v x, probMinus v x) := by
  simp only [probPairProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure,
    RealRAMOp.honest_sub, RealRAMOp.honest_exp, RealRAMOp.honest_mul, RealRAMOp.eval_honest_doMin,
    zero_sub]
  rw [probPlus_eq_mul_min, probMinus_eq_mul_min]

private theorem countQueries_probPairProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    (halfNormSq ip : ℝ) : (probPairProg halfNormSq ip).countQueries oracle = 9 := by
  simp [probPairProg]

/-- Initialization phase of Algorithm 2: sample `G, G' ~ N(0, I_d)` and form `initTriplet G G'`
in `8 * d + 4` queries. -/
def initTripletProg (d : ℕ) :
    Cslib.FreeM RealRAMOp (Fin 3 → EuclideanSpace ℝ (Fin d)) := do
  let G ← sampleGaussianVecProg d false
  let G' ← sampleGaussianVecProg d true
  let s3 ← RealRAMOp.doSqrt 3
  let c2 ← RealRAMOp.doDiv s3 2
  let c3 ← RealRAMOp.doSub 0 c2
  let c1 ← RealRAMOp.doDiv (-1) 2
  let g1 ← linCombVecProg c1 c2 G G'
  let g2 ← linCombVecProg c1 c3 G G'
  return fun j ↦ if j = 0 then G else if j = 1 then g1 else g2

private theorem eval_honest_initTripletProg {d T : ℕ} (ω : GaussianTripletSpace d T) :
    (initTripletProg d).eval (RealRAMOp.honest ω) = initTriplet ω.1 ω.2.1 := by
  simp only [initTripletProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure,
    eval_honest_sampleGaussianVecProg, eval_honest_linCombVecProg, RealRAMOp.honest_sqrt,
    RealRAMOp.honest_div, RealRAMOp.honest_sub, zero_sub, Bool.false_eq_true, ↓reduceIte]
  funext j
  simp only [initTriplet, neg_smul, sub_eq_add_neg]

private theorem countQueries_initTripletProg (oracle : {ι : Type} → RealRAMOp ι → ι) (d : ℕ) :
    (initTripletProg d).countQueries oracle = 8 * d + 4 := by
  simp only [initTripletProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
    Cslib.FreeM.countQueries_pure, countQueries_sampleGaussianVecProg, countQueries_linCombVecProg]
  omega

/-- Single online step of Algorithm 2 processing vector `v_t` at step `t`. -/
noncomputable def tripletStepProg {d : ℕ} (step : ℕ) (state : Fin 3 → EuclideanSpace ℝ (Fin d))
    (S v : EuclideanSpace ℝ (Fin d)) :
    Cslib.FreeM RealRAMOp ((Fin 3 → EuclideanSpace ℝ (Fin d)) × ℤ × EuclideanSpace ℝ (Fin d)) := do
  let normSq ← dotProg v v
  let halfNormSq ← RealRAMOp.doDiv normSq 2
  let ip0 ← dotProg (state 0) v
  let ip1 ← dotProg (state 1) v
  let ip2 ← dotProg (state 2) v
  let pp0 ← probPairProg halfNormSq ip0
  let pp1 ← probPairProg halfNormSq ip1
  let pp2 ← probPairProg halfNormSq ip2
  let pPos : Fin 3 → ℝ := fun j ↦ if j = 0 then pp0.1 else if j = 1 then pp1.1 else pp2.1
  let pNeg : Fin 3 → ℝ := fun j ↦ if j = 0 then pp0.2 else if j = 1 then pp1.2 else pp2.2
  let δ ← threeWayCouplingProg step pPos pNeg
  let next0 ← updateVecProg (state 0) v (δ 0)
  let next1 ← updateVecProg (state 1) v (δ 1)
  let next2 ← updateVecProg (state 2) v (δ 2)
  let ε : ℤ := δ 0 + δ 1 + δ 2
  let nextS ← updateVecProg S v ε
  return (fun j ↦ if j = 0 then next0 else if j = 1 then next1 else next2, ε, nextS)

private theorem eval_honest_tripletStepProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (t : Fin T) (state : Fin 3 → EuclideanSpace ℝ (Fin d)) (S v : EuclideanSpace ℝ (Fin d)) :
    (tripletStepProg t.1 state S v).eval (RealRAMOp.honest ω) =
      let δ := threeWayCouplingStep
        (fun j ↦ probPlus v (state j)) (fun j ↦ probMinus v (state j)) (ω.2.2 t)
      let ε := ∑ j : Fin 3, δ j
      (fun j ↦ state j + (δ j : ℝ) • v, ε, S + (ε : ℝ) • v) := by
  have hnorm : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simp only [tripletStepProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure,
    eval_honest_dotProg, hnorm, RealRAMOp.honest_div, eval_honest_probPairProg,
    eval_honest_updateVecProg]
  have hp_eq : (fun j : Fin 3 ↦ if j = 0 then probPlus v (state 0)
      else if j = 1 then probPlus v (state 1) else probPlus v (state 2)) =
      (fun j : Fin 3 ↦ probPlus v (state j)) := by
    funext j; fin_cases j <;> rfl
  have hm_eq : (fun j : Fin 3 ↦ if j = 0 then probMinus v (state 0)
      else if j = 1 then probMinus v (state 1) else probMinus v (state 2)) =
      (fun j : Fin 3 ↦ probMinus v (state j)) := by
    funext j; fin_cases j <;> rfl
  rw [hp_eq, hm_eq, threeWayCouplingProg_eval_honest ω t]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j; fin_cases j <;> rfl
  · rw [Fin.sum_univ_three]
  · rw [Fin.sum_univ_three]

private theorem countQueries_tripletStepProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    {d : ℕ} (step : ℕ) (state : Fin 3 → EuclideanSpace ℝ (Fin d))
    (S v : EuclideanSpace ℝ (Fin d)) :
    (tripletStepProg step state S v).countQueries oracle ≤ 16 * d + 88 := by
  simp only [tripletStepProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
    Cslib.FreeM.countQueries_pure, Cslib.FreeM.eval_lift, countQueries_dotProg,
    countQueries_probPairProg, countQueries_updateVecProg]
  have h3 := threeWayCouplingProg_countQueries_le oracle step
    (fun j ↦ if j = 0 then
        ((probPairProg (oracle (.div ((dotProg v v).eval oracle) 2))
          ((dotProg (state 0) v).eval oracle)).eval oracle).1
      else if j = 1 then
        ((probPairProg (oracle (.div ((dotProg v v).eval oracle) 2))
          ((dotProg (state 1) v).eval oracle)).eval oracle).1
      else
        ((probPairProg (oracle (.div ((dotProg v v).eval oracle) 2))
          ((dotProg (state 2) v).eval oracle)).eval oracle).1)
    (fun j ↦ if j = 0 then
        ((probPairProg (oracle (.div ((dotProg v v).eval oracle) 2))
          ((dotProg (state 0) v).eval oracle)).eval oracle).2
      else if j = 1 then
        ((probPairProg (oracle (.div ((dotProg v v).eval oracle) 2))
          ((dotProg (state 1) v).eval oracle)).eval oracle).2
      else
        ((probPairProg (oracle (.div ((dotProg v v).eval oracle) 2))
          ((dotProg (state 2) v).eval oracle)).eval oracle).2)
  omega

/-- Iterative loop of Algorithm 2 running the first `k ≤ T` steps. -/
noncomputable def tripletWalkLoopProg {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    (k : ℕ) → k ≤ T →
      Cslib.FreeM RealRAMOp
        ((Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin k → ℤ) × EuclideanSpace ℝ (Fin d))
  | 0, _ => do
      let init ← initTripletProg d
      return (init, Fin.elim0, 0)
  | k + 1, hk => do
      let res ← tripletWalkLoopProg v k (Nat.le_of_succ_le hk)
      let stepRes ← tripletStepProg k res.1 res.2.2 (v ⟨k, hk⟩)
      return (stepRes.1, Fin.snoc res.2.1 stepRes.2.1, stepRes.2.2)

private theorem eval_honest_tripletWalkLoopProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (tripletWalkLoopProg v k hk).eval (RealRAMOp.honest ω) =
        (tripletState v ⟨k, Nat.lt_succ_of_le hk⟩ ω,
         fun i : Fin k ↦ tripletSign v ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ω,
         tripletPrefixSum v ⟨k, Nat.lt_succ_of_le hk⟩ ω)
  | 0, _ => by
      simp only [tripletWalkLoopProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
        eval_honest_initTripletProg]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext i; exact Fin.elim0 i
      · exact (tripletPrefixSum_zero v ω).symm
  | k + 1, hk => by
      have ih := eval_honest_tripletWalkLoopProg ω v k (Nat.le_of_succ_le hk)
      simp only [tripletWalkLoopProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, ih]
      have hstep := eval_honest_tripletStepProg ω ⟨k, hk⟩
        (tripletState v ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ω)
        (tripletPrefixSum v ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ω)
        (v ⟨k, hk⟩)
      rw [hstep]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext j
        exact (tripletState_succ v ⟨k, hk⟩ ω j).symm
      · funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last, tripletSign, tripletFracSigns]
        · intro m
          simp [Fin.snoc_castSucc]
      · exact (tripletPrefixSum_succ v ⟨k, hk⟩ ω).symm

private theorem countQueries_tripletWalkLoopProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (tripletWalkLoopProg v k hk).countQueries oracle ≤ (8 * d + 4) + k * (16 * d + 88)
  | 0, _ => by
      simp only [tripletWalkLoopProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
        countQueries_initTripletProg, zero_mul, add_zero, le_refl]
  | k + 1, hk => by
      have ih := countQueries_tripletWalkLoopProg oracle v k (Nat.le_of_succ_le hk)
      simp only [tripletWalkLoopProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
        add_zero]
      have hstep := countQueries_tripletStepProg oracle k
        ((tripletWalkLoopProg v k (Nat.le_of_succ_le hk)).eval oracle).1
        ((tripletWalkLoopProg v k (Nat.le_of_succ_le hk)).eval oracle).2.2
        (v ⟨k, hk⟩)
      have hmul : (k + 1) * (16 * d + 88) = k * (16 * d + 88) + (16 * d + 88) := by ring
      omega

/-- **Algorithm 2 (`alg:online-gaussian-coupled-coloring`)** as a unit-cost real-RAM program over
`Cslib.FreeM RealRAMOp`, returning both the online sign sequence `(ε_0, ..., ε_{T-1})` and the
final prefix sum `S_T`. -/
noncomputable def gaussianTripletWalkProg {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    Cslib.FreeM RealRAMOp ((Fin T → ℤ) × EuclideanSpace ℝ (Fin d)) := do
  let res ← tripletWalkLoopProg v T le_rfl
  return (res.2.1, res.2.2)

/-- Under the honest real-RAM oracle driven by `ω : GaussianTripletSpace d T`,
`gaussianTripletWalkProg v` outputs the exact sign sequence `tripletSign v · ω` and final prefix
sum `tripletPrefixSum v (Fin.last T) ω`. -/
theorem gaussianTripletWalkProg_eval_honest {d T : ℕ} (ω : GaussianTripletSpace d T)
    (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    (gaussianTripletWalkProg v).eval (RealRAMOp.honest ω) =
      (fun t : Fin T ↦ tripletSign v t ω, tripletPrefixSum v (Fin.last T) ω) := by
  simp only [gaussianTripletWalkProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
    eval_honest_tripletWalkLoopProg]
  rfl

/-- Exact query-count bound for `gaussianTripletWalkProg v` valid for all `d, T : ℕ`. -/
theorem gaussianTripletWalkProg_countQueries_le_exact
    (oracle : {ι : Type} → RealRAMOp ι → ι) {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    (gaussianTripletWalkProg v).countQueries oracle ≤ (8 * d + 4) + T * (16 * d + 88) := by
  simp only [gaussianTripletWalkProg, Cslib.FreeM.countQueries_bind,
    Cslib.FreeM.countQueries_pure, add_zero]
  exact countQueries_tripletWalkLoopProg oracle v T le_rfl

/-- **Linear-time bound (`O(dT)`)**: for all `1 ≤ d` and `1 ≤ T`, `gaussianTripletWalkProg v`
executes at most `116 * (d * T)` primitive real-RAM operations under any oracle. -/
theorem gaussianTripletWalkProg_countQueries_linear
    (oracle : {ι : Type} → RealRAMOp ι → ι) {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    (gaussianTripletWalkProg v).countQueries oracle ≤ 116 * (d * T) := by
  have h := gaussianTripletWalkProg_countQueries_le_exact oracle v
  have hdT1 : 1 ≤ d * T := Nat.mul_le_mul hd hT
  have hd_le : d ≤ d * T := Nat.le_mul_of_pos_right d (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hT_le : T ≤ d * T := Nat.le_mul_of_pos_left T (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hexpand : T * (16 * d + 88) = 16 * (d * T) + 88 * T := by ring
  omega

/-- **Theorem 1 (`thm:3gaussians`)**: Fix a sequence `v_0, ..., v_{T-1} ∈ ℝ^d` with `‖v_i‖₂ ≤ 1`.
Algorithm 2 (`Gaussian-Triplet-Walk`) produces online random signs `ε_t ∈ {-1, 1}` such that:
1. Every prefix sum `∑_{i < t} ε_i v_i` equals `G_{t, 0} + G_{t, 1} + G_{t, 2}` deterministically;
2. Each `G_{t, j}` has marginal distribution `N(0, I_d)` for all `0 ≤ t ≤ T` and `j ∈ Fin 3`;
3. The real-RAM implementation `gaussianTripletWalkProg v` computes the exact same signs and final
   sum in `O(dT)` operations (at most `116 * d * T` for `1 ≤ d, 1 ≤ T`). -/
theorem three_gaussians {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (hv : ∀ i : Fin T, ‖v i‖ ≤ 1) :
    (∀ ω : GaussianTripletSpace d T, ∀ t : Fin T, tripletSign v t ω ∈ ({-1, 1} : Set ℤ)) ∧
    (∀ ω : GaussianTripletSpace d T, ∀ t : Fin (T + 1),
      tripletPrefixSum v t ω =
        tripletState v t ω 0 + tripletState v t ω 1 + tripletState v t ω 2) ∧
    (∀ t : Fin (T + 1), ∀ j : Fin 3,
      HasLaw (fun ω ↦ tripletState v t ω j)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianTripletMeasure d T)) ∧
    (∀ ω : GaussianTripletSpace d T,
      (gaussianTripletWalkProg v).eval (RealRAMOp.honest ω) =
        (fun t : Fin T ↦ tripletSign v t ω, tripletPrefixSum v (Fin.last T) ω)) ∧
    (1 ≤ d → 1 ≤ T → ∀ oracle : {ι : Type} → RealRAMOp ι → ι,
      (gaussianTripletWalkProg v).countQueries oracle ≤ 116 * (d * T)) :=
  ⟨fun ω t ↦ (tripletSign_mem_pm_one hv t ω).2,
   fun ω t ↦ tripletPrefixSum_eq_sum_tripletState v t ω,
   fun t j ↦ tripletState_hasLaw_stdGaussian hv t j,
   fun ω ↦ gaussianTripletWalkProg_eval_honest ω v,
   fun hd hT oracle ↦ gaussianTripletWalkProg_countQueries_linear oracle hd hT v⟩

end Papers.arxiv_2607_04388
