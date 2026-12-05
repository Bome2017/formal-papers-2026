module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04444.TreeTomographyFactor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Node Fidelity Invariant & Core Correctness for Binary-Tree Tomography

Completes Section 3.2 of `arXiv:2601.04444` by proving:
- Lemma `lem:node-fidelity-invariant` (`node_fidelity_invariant`): bottom-up Markov induction on
  height `k = 0, ..., n` using first-hit suffix-independence coupling (`coupledPick_dist`) and
  Lemma `lem:find coeffs` (`findCoeffsSelect_accurate` + `frobenius_classical_sigma_simultaneous`).
- Core tomography guarantee (`tomographyCore_correct`): constant failure probability `≤ 1 / 3`
  with `Õ(2^n * (n + log(2/ε))^12 / ε)` nonadaptive Pauli product basis measurements.

## Main definitions
- `NodeInvariant`: per-height node Frobenius distance invariant (`0 < p_x → d_F ≤ (k + 1) √ε_x`).

## Main results
- `node_fidelity_invariant`: Lemma `lem:node-fidelity-invariant`.
- `tomographyCore_correct`: constant-failure-probability (`≤ 1 / 3`) pure-state tomography core.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

section NodeFidelityInvariant

/-- Per-height node Frobenius distance invariant (Lemma `lem:node-fidelity-invariant`, Section 3.2
of `arXiv:2601.04444`): for every node `x ∈ {0,1}^{n - k}` with `p_x > 0`, the decoded state
satisfies `d_F(|ψ̂_x⟩, |ψ_x⟩) ≤ (k + 1) √ε_x`. -/
def NodeInvariant {n : ℕ} (ε : ℝ) (ψ : QubitState n) {k : ℕ} (hk : k ≤ n)
    (codes : (Fin (n - k) → Bool) → NodeCode n ε k) : Prop :=
  ∀ x : Fin (n - k) → Bool,
    0 < prefixProb ψ (Nat.sub_le n k) x →
      pureFrobDist (decodeNodeCode (codes x))
        (castQubitState (by omega : n - (n - k) = k)
          (condPureState ψ (Nat.sub_le n k) x)) ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (nodeEps ε ψ (Nat.sub_le n k) x)

/-- Single-scale `Find-Coeffs` coupling bound: when `gridEps n ℓ ε g ≤ 0.1 * nodeEps` and child
codes satisfy the height-`k` invariant, the joint probability that scale `g` has hits for every
slot `q` AND `scaleReconPMF` produces error `> (k + 2) √ε_x` is at most `1 / (12 * 2^n * G)`. -/
private lemma singleScale_findCoeffs_fail_le {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hfc : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      (cfg.fcScheme ℓ g).EstimatesFrobenius
        (Real.sqrt (gridEps n ℓ ε g) / 3)
        ((1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) /
          (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ)))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (ℓ : Fin n) (g : Fin (gridSize n ε))
    (x : Fin ℓ → Bool) (hpx : 0 < prefixProb ψ (Nat.le_of_lt ℓ.2) x)
    (hg_le : gridEps n ℓ ε g ≤ (1 / 10 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1)))
    (hc₀ : 0 < prefixProb ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x false) →
      pureFrobDist (decodeNodeCode c₀)
        (condPureState ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x false)) ≤
        ((n - (ℓ + 1) + 1 : ℕ) : ℝ) *
          Real.sqrt (nodeEps ε ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x false)))
    (hc₁ : 0 < prefixProb ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x true) →
      pureFrobDist (decodeNodeCode c₁)
        (condPureState ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x true)) ≤
        ((n - (ℓ + 1) + 1 : ℕ) : ℝ) *
          Real.sqrt (nodeEps ε ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x true))) :
    let badC : Set (NodeCode n ε (n - (ℓ + 1) + 1)) :=
      {c | ((n - (ℓ + 1) + 2 : ℕ) : ℝ) * Real.sqrt (nodeEps ε ψ (Nat.le_of_lt ℓ.2) x) <
        pureFrobDist (decodeNodeCode c)
          (castQubitState (by omega : n - (ℓ : ℕ) = n - (ℓ + 1) + 1)
            (condPureState ψ (Nat.le_of_lt ℓ.2) x))}
    ∑ d : ScaleData cfg ℓ g,
      (scaleJointPMF cfg ψ hψ ℓ g d).toReal *
        (if allHitsFromScale cfg d x = true then
          ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal else 0) ≤
      1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ)) := by
  classical
  intro badC
  let k : ℕ := n - (ℓ + 1)
  let eps' : ℝ := gridEps n ℓ ε g
  have heps'_pos : 0 < eps' := gridEps_pos n ℓ hε0 g
  let M : ℕ := cfg.fcQueries ℓ g
  let N : ℕ := cfg.reps ℓ g
  let S := cfg.fcScheme ℓ g
  let φ₀ : QubitState k := decodeNodeCode c₀
  let φ₁ : QubitState k := decodeNodeCode c₁
  have hφ₀ : ‖φ₀‖ = 1 := norm_decodeNodeCode c₀
  have hφ₁ : ‖φ₁‖ = 1 := norm_decodeNodeCode c₁
  have hℓ1 : (ℓ : ℕ) + 1 ≤ n := by omega
  let ψ₀ : QubitState k := condPureState ψ hℓ1 (Fin.snoc x false)
  let ψ₁ : QubitState k := condPureState ψ hℓ1 (Fin.snoc x true)
  have hψ₀ : ‖ψ₀‖ = 1 := norm_condPureState ψ hℓ1 (Fin.snoc x false)
  have hψ₁ : ‖ψ₁‖ = 1 := norm_condPureState ψ hℓ1 (Fin.snoc x true)
  let px := prefixProb ψ (Nat.le_of_lt ℓ.2) x
  let px0 := prefixProb ψ hℓ1 (Fin.snoc x false)
  let px1 := prefixProb ψ hℓ1 (Fin.snoc x true)
  let w₀ : ℝ := px0 / px
  let w₁ : ℝ := px1 / px
  have hw₀ : 0 ≤ w₀ := div_nonneg (prefixProb_nonneg ψ hℓ1 _) hpx.le
  have hw₁ : 0 ≤ w₁ := div_nonneg (prefixProb_nonneg ψ hℓ1 _) hpx.le
  have hw_sum : w₀ + w₁ = 1 := by
    dsimp only [w₀, w₁]
    rw [← add_div, ← prefixProb_child_sum ψ hℓ1 x]
    exact div_self hpx.ne'
  let eps0 : ℝ := if 0 < px0 then nodeEps ε ψ hℓ1 (Fin.snoc x false) else 2
  let eps1 : ℝ := if 0 < px1 then nodeEps ε ψ hℓ1 (Fin.snoc x true) else 2
  have heps0_nn : 0 ≤ eps0 := by
    dsimp only [eps0]
    split_ifs with h0
    · exact nodeEps_nonneg hε0.le ψ hℓ1 _
    · norm_num
  have heps1_nn : 0 ≤ eps1 := by
    dsimp only [eps1]
    split_ifs with h1
    · exact nodeEps_nonneg hε0.le ψ hℓ1 _
    · norm_num
  have hweighted : w₀ * eps0 + w₁ * eps1 ≤ nodeEps ε ψ (Nat.le_of_lt ℓ.2) x := by
    have hterm0 : w₀ * eps0 ≤ (1 / 2 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x := by
      dsimp only [w₀, eps0]
      split_ifs with h0
      · rw [nodeEps_eq, nodeEps_eq]
        dsimp only [px, px0]
        have h2l : (0 : ℝ) < (2 ^ (ℓ : ℕ) : ℝ) := by positivity
        rw [pow_succ]
        field_simp [hpx.ne', h0.ne', h2l.ne']
        rw [div_self h0.ne']
      · have hpx0_eq : px0 = 0 := le_antisymm (not_lt.mp h0) (prefixProb_nonneg ψ hℓ1 _)
        rw [hpx0_eq, zero_div, zero_mul]
        have := nodeEps_nonneg hε0.le ψ (Nat.le_of_lt ℓ.2) x
        positivity
    have hterm1 : w₁ * eps1 ≤ (1 / 2 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x := by
      dsimp only [w₁, eps1]
      split_ifs with h1
      · rw [nodeEps_eq, nodeEps_eq]
        dsimp only [px, px1]
        have h2l : (0 : ℝ) < (2 ^ (ℓ : ℕ) : ℝ) := by positivity
        rw [pow_succ]
        field_simp [hpx.ne', h1.ne', h2l.ne']
        rw [div_self h1.ne']
      · have hpx1_eq : px1 = 0 := le_antisymm (not_lt.mp h1) (prefixProb_nonneg ψ hℓ1 _)
        rw [hpx1_eq, zero_div, zero_mul]
        have := nodeEps_nonneg hε0.le ψ (Nat.le_of_lt ℓ.2) x
        positivity
    linarith only [hterm0, hterm1]
  have hdist0 : pureFrobDist φ₀ ψ₀ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt eps0 := by
    dsimp only [eps0]
    split_ifs with h0
    · exact hc₀ h0
    · refine (pureFrobDist_le_sqrt_two hφ₀ hψ₀).trans ?_
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hdist1 : pureFrobDist φ₁ ψ₁ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt eps1 := by
    dsimp only [eps1]
    split_ifs with h1
    · exact hc₁ h1
    · refine (pureFrobDist_le_sqrt_two hφ₁ hψ₁).trans ?_
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  let ψ_x : QubitState (k + 1) :=
    glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁
  have hψ_x_norm : ‖ψ_x‖ = 1 := norm_glueState (by
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hw₀, Real.sq_sqrt hw₁, hw_sum]) hψ₀ hψ₁
  have hcast_eq :
      castQubitState (by omega : n - (ℓ : ℕ) = k + 1) (condPureState ψ (Nat.le_of_lt ℓ.2) x) =
        ψ_x := by
    rw [condPureState_decomp ψ hℓ1 x hpx, castQubitState_castQubitState, castQubitState_rfl]
  let cand := gluingCandidates eps' φ₀ φ₁
  let hcand := gluingCandidates_isDensityMatrix eps' hφ₀ hφ₁
  let Q_slot : PauliObs (k + 1) → PMF (Fin (n - ℓ) → Bool) := fun P ↦
    (pauliBasisPOVM (fun j : Fin (n - ℓ) ↦
      (P (finCongr (by omega : n - ℓ = k + 1) j)).toPauliAxis)).measureDensity
        (pureState (condPureState ψ (Nat.le_of_lt ℓ.2) x))
        (isDensityMatrix_pureState (norm_condPureState ψ (Nat.le_of_lt ℓ.2) x))
  let coupledPMF :
      PMF ((ScaleData cfg ℓ g × (Fin M → (Fin (n - ℓ) → Bool))) ×
        (CoeffNetType (Real.sqrt eps' / 3) → (Fin M → Bool))) :=
    (scaleJointPMF cfg ψ hψ ℓ g).bind fun d ↦
      (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (d.1.2 q))).bind fun ybak ↦
        (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
          Cslib.Probability.PMF.pi (fun q : Fin M ↦
            (pauliObsPOVM (d.1.2 q)).measureDensity (cand u) (hcand u)))).map
          fun ys ↦ ((d, ybak), ys)
  let proj :
      ((ScaleData cfg ℓ g × (Fin M → (Fin (n - ℓ) → Bool))) ×
        (CoeffNetType (Real.sqrt eps' / 3) → (Fin M → Bool))) →
      (((S.Seed × (Fin M → PauliObs (k + 1))) × (Fin M → Bool)) ×
        (CoeffNetType (Real.sqrt eps' / 3) → (Fin M → Bool))) :=
    fun z ↦
      ((z.1.1.1, fun q ↦ pauliParity (z.1.1.1.2 q)
        (fun i : Fin (k + 1) ↦
          coupledPick x (sliceFromScale cfg z.1.1 q) (z.1.2 q)
            (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i))),
       z.2)
  have hproj_dist :
      coupledPMF.map proj =
        S.classicalMultiOutcomeDist (pureState ψ_x) (isDensityMatrix_pureState hψ_x_norm)
          cand hcand := by
    dsimp only [coupledPMF]
    rw [scaleJointPMF_eq_bind, TwoStateNonadaptivePauliScheme.classicalMultiOutcomeDist_eq_bind]
    simp only [PMF.bind_bind, PMF.map_bind]
    congr 1
    funext sq
    rw [PMF.bind_map]
    have h_inner_map :
        ((Cslib.Probability.PMF.pi (fun q : Fin M ↦
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).bind fun rawLG ↦
          (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (sq.2 q))).bind fun ybak ↦
            (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
              Cslib.Probability.PMF.pi (fun q : Fin M ↦
                (pauliObsPOVM (sq.2 q)).measureDensity (cand u) (hcand u)))).map fun ys ↦
              (((sq, rawLG), ybak), ys)).map proj =
        ((Cslib.Probability.PMF.pi (fun q : Fin M ↦
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).bind fun rawLG ↦
          (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (sq.2 q))).map fun ybak ↦
            (sq, fun q ↦ pauliParity (sq.2 q)
              (fun i : Fin (k + 1) ↦
                coupledPick x (sliceFromScale cfg (sq, rawLG) q) (ybak q)
                  (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i)))).bind fun r ↦
          (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
            Cslib.Probability.PMF.pi (fun q : Fin M ↦
              (pauliObsPOVM (r.1.2 q)).measureDensity (cand u) (hcand u)))).map (r, ·) := by
      rw [PMF.map_bind, PMF.bind_bind]
      congr 1
      funext rawLG
      rw [PMF.map_bind, PMF.bind_map]
      congr 1
      funext ybak
      rw [PMF.map_comp]
      rfl
    have h_xs_dist :
        ((Cslib.Probability.PMF.pi (fun q : Fin M ↦
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).bind fun rawLG ↦
          (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (sq.2 q))).map fun ybak ↦
            (sq, fun q ↦ pauliParity (sq.2 q)
              (fun i : Fin (k + 1) ↦
                coupledPick x (sliceFromScale cfg (sq, rawLG) q) (ybak q)
                  (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i)))) =
        (Cslib.Probability.PMF.pi (fun q : Fin M ↦
          (pauliObsPOVM (sq.2 q)).measureDensity (pureState ψ_x)
            (isDensityMatrix_pureState hψ_x_norm))).map (sq, ·) := by
      have h_each_q : ∀ q : Fin M,
          ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ))).bind fun row ↦
            (Q_slot (sq.2 q)).map fun yb ↦
              pauliParity (sq.2 q)
                (fun i : Fin (k + 1) ↦
                  coupledPick x (fun r ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (row r)) yb
                    (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i))) =
          (pauliObsPOVM (sq.2 q)).measureDensity (pureState ψ_x)
            (isDensityMatrix_pureState hψ_x_norm) := by
        intro q
        let joint_q : PMF ((Fin ℓ → Bool) × (Fin (n - ℓ) → Bool)) :=
          ((pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity (pureState ψ)
            (isDensityMatrix_pureState hψ)).map (prefixSplitEquiv (Nat.le_of_lt ℓ.2))
        have hstep1 :
            ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦
              (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
                (pureState ψ) (isDensityMatrix_pureState hψ))).bind fun row ↦
              (Q_slot (sq.2 q)).map fun yb ↦
                pauliParity (sq.2 q)
                  (fun i : Fin (k + 1) ↦
                    coupledPick x (fun r ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (row r)) yb
                      (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i))) =
            (((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ joint_q)).bind fun s ↦
              (Q_slot (sq.2 q)).map fun yb ↦ coupledPick x s yb).map fun y ↦
                pauliParity (sq.2 q)
                  (fun i : Fin (k + 1) ↦ y (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i))) := by
          rw [PMF.map_bind]
          have hpi_map : Cslib.Probability.PMF.pi (fun _ : Fin N ↦ joint_q) =
              (Cslib.Probability.PMF.pi (fun _ : Fin N ↦
                (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
                  (pureState ψ) (isDensityMatrix_pureState hψ))).map
                (fun row r ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (row r)) :=
            Cslib.Probability.PMF.pi_map _ _
          rw [hpi_map, PMF.bind_map]
          congr 1
          funext row
          dsimp only [Function.comp_def]
          rw [PMF.map_comp]
          rfl
        rw [hstep1]
        have hcp : ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ joint_q)).bind fun s ↦
            (Q_slot (sq.2 q)).map fun yb ↦ coupledPick x s yb) = Q_slot (sq.2 q) :=
          coupledPick_dist x joint_q (ENNReal.ofReal px) (Q_slot (sq.2 q))
            (fun y ↦ levelQueryBasis_measure_split ℓ (sq.2 q) hψ x y) N
        rw [hcp]
        have hpar := pauliBasisPOVM_map_parity_cast (by omega : n - (ℓ : ℕ) = k + 1) (sq.2 q)
          (norm_condPureState ψ (Nat.le_of_lt ℓ.2) x)
        simp only [hcast_eq] at hpar
        exact hpar
      have h_pi_eq :
          Cslib.Probability.PMF.pi (fun q : Fin M ↦
            (pauliObsPOVM (sq.2 q)).measureDensity (pureState ψ_x)
              (isDensityMatrix_pureState hψ_x_norm)) =
          ((Cslib.Probability.PMF.pi (fun q : Fin M ↦
            Cslib.Probability.PMF.pi (fun _ : Fin N ↦
              (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
                (pureState ψ) (isDensityMatrix_pureState hψ)))).bind fun rawLG ↦
            (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (sq.2 q))).map fun ybak q ↦
              pauliParity (sq.2 q)
                (fun i : Fin (k + 1) ↦
                  coupledPick x (sliceFromScale cfg (sq, rawLG) q) (ybak q)
                    (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i))) := by
        simp_rw [← h_each_q]
        rw [Cslib.Probability.PMF.pi_bind]
        congr 1
        funext rawLG
        rw [Cslib.Probability.PMF.pi_map]
        rfl
      rw [h_pi_eq, PMF.map_bind]
      congr 1
      funext rawLG
      rw [PMF.map_comp]
      rfl
    have h_lhs_pull :
        ((Cslib.Probability.PMF.pi (fun q : Fin M ↦
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).bind
          ((fun a : ScaleData cfg ℓ g ↦
            (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (a.1.2 q))).bind fun a_1 ↦
              ((Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
                Cslib.Probability.PMF.pi (fun q : Fin M ↦
                  (pauliObsPOVM (a.1.2 q)).measureDensity (cand u) (hcand u)))).map
                fun ys ↦ ((a, a_1), ys)).map proj) ∘ fun x ↦ (sq, x))) =
        ((Cslib.Probability.PMF.pi (fun q : Fin M ↦
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).bind fun rawLG ↦
          (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (sq.2 q))).bind fun ybak ↦
            (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
              Cslib.Probability.PMF.pi (fun q : Fin M ↦
                (pauliObsPOVM (sq.2 q)).measureDensity (cand u) (hcand u)))).map fun ys ↦
              (((sq, rawLG), ybak), ys)).map proj := by
      rw [PMF.map_bind]
      congr 1
      funext rawLG
      rw [Function.comp_apply, PMF.map_bind]
    rw [h_lhs_pull, h_inner_map, h_xs_dist]
  let badMulti :
      Set (((S.Seed × (Fin M → PauliObs (k + 1))) × (Fin M → Bool)) ×
        (CoeffNetType (Real.sqrt eps' / 3) → (Fin M → Bool))) :=
    {w | ∃ u : CoeffNetType (Real.sqrt eps' / 3),
      Real.sqrt eps' / 3 < |S.estimate w.1.1.1 w.1.1.2 w.1.2 (w.2 u) -
        ‖pureState ψ_x - cand u‖|}
  have h_lhs_le :
      (∑ d : ScaleData cfg ℓ g,
        (scaleJointPMF cfg ψ hψ ℓ g d).toReal *
          (if allHitsFromScale cfg d x = true then
            ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal else 0)) ≤
      (coupledPMF.toOuterMeasure (proj ⁻¹' badMulti)).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    refine Finset.sum_le_sum (fun d _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with hhit
    · rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      have h_each_ybak : ∀ ybak : Fin M → (Fin (n - ℓ) → Bool),
          ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal ≤
          (((Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
            Cslib.Probability.PMF.pi (fun q : Fin M ↦
              (pauliObsPOVM (d.1.2 q)).measureDensity (cand u) (hcand u)))).map
            fun ys ↦ ((d, ybak), ys)).toOuterMeasure (proj ⁻¹' badMulti)).toReal := by
        intro ybak
        rw [scaleReconPMF_eq_map]
        dsimp only
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        refine (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
          (toOuterMeasure_ne_top _ _)).mpr (PMF.toOuterMeasure _ |>.mono ?_)
        intro ys hys
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badC] at hys
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badMulti, proj]
        have hxs_eq :
            (fun q : Fin M ↦ pauliParity (d.1.2 q)
              (fun i : Fin (k + 1) ↦
                coupledPick x (sliceFromScale cfg d q) (ybak q)
                  (finCongr (by omega : k + 1 = n - (ℓ : ℕ)) i))) =
            extractParityFromScale cfg d x := by
          funext q
          have hall : ∀ q' : Fin M, (firstHit x (sliceFromScale cfg d q')).isSome :=
            (allHitsFromScale_eq_true_iff cfg d x).mp hhit
          rcases Option.isSome_iff_exists.mp (hall q) with ⟨y, hy⟩
          rw [extractParityFromScale_eq_of_firstHit cfg d x q hy, coupledPick_of_firstHit_some hy]
        rw [hxs_eq]
        by_contra hnot
        push Not at hnot
        have hacc := findCoeffsSelect_accurate heps'_pos heps0_nn heps1_nn hg_le hw₀ hw₁ hw_sum
          hweighted hψ₀ hψ₁ hφ₀ hφ₁ hdist0 hdist1 S d.1.1 d.1.2
          (extractParityFromScale cfg d x) ys hnot
        have hdec :
            decodeNodeCode
              (NodeCode.glue g
                ((level_inv_sub ℓ).symm ▸
                  @argminFin (CoeffNetType (Real.sqrt eps' / 3)) _
                    ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
                    (fun u ↦ S.estimate d.1.1 d.1.2 (extractParityFromScale cfg d x) (ys u)))
                c₀ c₁) =
            glueState
              (findCoeffsSelect eps' S d.1.1 d.1.2 (extractParityFromScale cfg d x) ys).1
              (findCoeffsSelect eps' S d.1.1 d.1.2 (extractParityFromScale cfg d x) ys).2
              φ₀ φ₁ := by
          rw [decodeNodeCode_glue, findCoeffsSelect_eq_netCoeff]
          dsimp only [φ₀, φ₁, eps', S]
          rw [netCoeff_eqRec (level_inv_sub ℓ).symm g]
        rw [hdec, hcast_eq] at hys
        linarith only [hacc, hys]
      have h_sum_ybak :
          ∑ ybak : Fin M → (Fin (n - ℓ) → Bool),
            (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (d.1.2 q)) ybak).toReal = 1 := by
        set P_yb := Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (d.1.2 q))
        have h1 := Cslib.Probability.PMF.toOuterMeasure_apply_toReal P_yb Set.univ
        have h2 : P_yb.toOuterMeasure Set.univ = 1 := by
          simpa using Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal P_yb Set.univ
        rw [h2, ENNReal.toReal_one] at h1
        simpa using h1.symm
      calc ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal
          = (∑ ybak : Fin M → (Fin (n - ℓ) → Bool),
              (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (d.1.2 q)) ybak).toReal) *
            ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal := by
            rw [h_sum_ybak, one_mul]
        _ = ∑ ybak : Fin M → (Fin (n - ℓ) → Bool),
              (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (d.1.2 q)) ybak).toReal *
              ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal := Finset.sum_mul _ _ _
        _ ≤ ∑ ybak : Fin M → (Fin (n - ℓ) → Bool),
              (Cslib.Probability.PMF.pi (fun q : Fin M ↦ Q_slot (d.1.2 q)) ybak).toReal *
              (((Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
                Cslib.Probability.PMF.pi (fun q : Fin M ↦
                  (pauliObsPOVM (d.1.2 q)).measureDensity (cand u) (hcand u)))).map
                fun ys ↦ ((d, ybak), ys)).toOuterMeasure (proj ⁻¹' badMulti)).toReal :=
            Finset.sum_le_sum (fun ybak _ ↦
              mul_le_mul_of_nonneg_left (h_each_ybak ybak) ENNReal.toReal_nonneg)
    · exact ENNReal.toReal_nonneg
  refine h_lhs_le.trans ?_
  rw [← PMF.toOuterMeasure_map_apply, hproj_dist]
  have hsim := frobenius_classical_sigma_simultaneous S (hfc ℓ g)
    (pureState ψ_x) (isDensityMatrix_pureState hψ_x_norm) cand hcand
  have hcard_pos : (0 : ℝ) < (Fintype.card (CoeffNetType (Real.sqrt eps' / 3)) : ℝ) := by
    exact_mod_cast (by have := card_coeffNetType_pos (Real.sqrt eps' / 3); omega :
      0 < Fintype.card (CoeffNetType (Real.sqrt eps' / 3)))
  have hcancel :
      (Fintype.card (CoeffNetType (Real.sqrt eps' / 3)) : ℝ) *
        ((1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) /
          (Fintype.card (CoeffNetType (Real.sqrt eps' / 3)) : ℝ)) =
      1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ)) :=
    mul_div_cancel₀ _ hcard_pos.ne'
  rw [hcancel] at hsim
  exact hsim

/-- Single-node level reconstruction failure bound (`≤ 1 / (6 * 2^n)` for any node `(ℓ, x)` with
`p_x > 0` given accurate child codes). -/
private lemma singleNode_level_fail_le {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hfc : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      (cfg.fcScheme ℓ g).EstimatesFrobenius
        (Real.sqrt (gridEps n ℓ ε g) / 3)
        ((1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) /
          (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ)))
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (ℓ : Fin n) (x : Fin ℓ → Bool)
    (hpx : 0 < prefixProb ψ (Nat.le_of_lt ℓ.2) x)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1)))
    (hc₀ : 0 < prefixProb ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x false) →
      pureFrobDist (decodeNodeCode c₀)
        (condPureState ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x false)) ≤
        ((n - (ℓ + 1) + 1 : ℕ) : ℝ) *
          Real.sqrt (nodeEps ε ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x false)))
    (hc₁ : 0 < prefixProb ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x true) →
      pureFrobDist (decodeNodeCode c₁)
        (condPureState ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x true)) ≤
        ((n - (ℓ + 1) + 1 : ℕ) : ℝ) *
          Real.sqrt (nodeEps ε ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x true))) :
    let badC : Set (NodeCode n ε (n - (ℓ + 1) + 1)) :=
      {c | ((n - (ℓ + 1) + 2 : ℕ) : ℝ) * Real.sqrt (nodeEps ε ψ (Nat.le_of_lt ℓ.2) x) <
        pureFrobDist (decodeNodeCode c)
          (castQubitState (by omega : n - (ℓ : ℕ) = n - (ℓ + 1) + 1)
            (condPureState ψ (Nat.le_of_lt ℓ.2) x))}
    (((levelJointPMF cfg ψ hψ ℓ).bind fun L ↦
        reconstructNodeFromLevel cfg L x c₀ c₁).toOuterMeasure badC).toReal ≤
      1 / (6 * (2 ^ n : ℝ)) := by
  classical
  intro badC
  by_cases heps_ge2 : 2 ≤ nodeEps ε ψ (Nat.le_of_lt ℓ.2) x
  · have hempty : badC = ∅ := by
      ext c
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_lt, badC]
      have hle2 : pureFrobDist (decodeNodeCode c)
          (castQubitState (by omega : n - (ℓ : ℕ) = n - (ℓ + 1) + 1)
            (condPureState ψ (Nat.le_of_lt ℓ.2) x)) ≤ Real.sqrt 2 :=
        pureFrobDist_le_sqrt_two (norm_decodeNodeCode c)
          (by rw [norm_castQubitState]; exact norm_condPureState ψ _ x)
      have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt (nodeEps ε ψ (Nat.le_of_lt ℓ.2) x) :=
        Real.sqrt_le_sqrt heps_ge2
      have hk2 : (1 : ℝ) ≤ ((n - (ℓ + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith [Real.sqrt_nonneg (nodeEps ε ψ (Nat.le_of_lt ℓ.2) x)]
    have hzero :
        (((levelJointPMF cfg ψ hψ ℓ).bind fun L ↦
          reconstructNodeFromLevel cfg L x c₀ c₁).toOuterMeasure ∅) = 0 := by simp
    rw [hempty, hzero, ENNReal.toReal_zero]
    positivity
  · push Not at heps_ge2
    rcases exists_gridEps_in_window (Nat.le_of_lt ℓ.2) hψ hε0 hpx heps_ge2 with
      ⟨g₀, hg₀_ge, hg₀_le⟩
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hpt : ∀ L : LevelData cfg ℓ,
        ((reconstructNodeFromLevel cfg L x c₀ c₁).toOuterMeasure badC).toReal ≤
          (if allHitsFromScale cfg (L g₀) x = false then (1 : ℝ) else 0) +
          ∑ g : Fin (gridSize n ε),
            if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
              ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0 := by
      intro L
      cases hhit0 : allHitsFromScale cfg (L g₀) x with
      | false =>
          simp only [↓reduceIte]
          have hle1 : ((reconstructNodeFromLevel cfg L x c₀ c₁).toOuterMeasure badC).toReal ≤
            1 := by
            rw [← ENNReal.toReal_one]
            exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
              (toOuterMeasure_le_one _ _)
          have hsum_nn : 0 ≤ ∑ g : Fin (gridSize n ε),
              if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
                ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0 :=
            Finset.sum_nonneg (fun _ _ ↦ by split_ifs <;> positivity)
          linarith only [hle1, hsum_nn]
      | true =>
          simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
          rcases firstValidGridFromLevel_spec cfg L x hhit0 with ⟨g, hg_eq, hhit_g, hg_le⟩
          rw [reconstructNodeFromLevel_eq_of_some cfg L x c₀ c₁ hg_eq]
          have hterm :
              ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal =
              (if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
                ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0) := by
            simp [hg_le, hhit_g]
          rw [hterm]
          exact Finset.single_le_sum
            (f := fun g' : Fin (gridSize n ε) ↦
              if g' ≤ g₀ ∧ allHitsFromScale cfg (L g') x = true then
                ((scaleReconPMF cfg (L g') x c₀ c₁).toOuterMeasure badC).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ g)
    have hsum_le :
        (∑ L : LevelData cfg ℓ,
          (levelJointPMF cfg ψ hψ ℓ L).toReal *
            ((reconstructNodeFromLevel cfg L x c₀ c₁).toOuterMeasure badC).toReal) ≤
        (∑ L : LevelData cfg ℓ,
          (levelJointPMF cfg ψ hψ ℓ L).toReal *
            (if allHitsFromScale cfg (L g₀) x = false then (1 : ℝ) else 0)) +
        ∑ g : Fin (gridSize n ε),
          ∑ L : LevelData cfg ℓ,
            (levelJointPMF cfg ψ hψ ℓ L).toReal *
              (if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
                ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0) := by
      have h1 :
          (∑ L : LevelData cfg ℓ,
            (levelJointPMF cfg ψ hψ ℓ L).toReal *
              ((reconstructNodeFromLevel cfg L x c₀ c₁).toOuterMeasure badC).toReal) ≤
          ∑ L : LevelData cfg ℓ,
            ((levelJointPMF cfg ψ hψ ℓ L).toReal *
              (if allHitsFromScale cfg (L g₀) x = false then (1 : ℝ) else 0) +
             (levelJointPMF cfg ψ hψ ℓ L).toReal *
              (∑ g : Fin (gridSize n ε),
                if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
                  ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0)) :=
        Finset.sum_le_sum (fun L _ ↦ by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hpt L) ENNReal.toReal_nonneg)
      rw [Finset.sum_add_distrib] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    refine hsum_le.trans ?_
    have hterm1 :
        (∑ L : LevelData cfg ℓ,
          (levelJointPMF cfg ψ hψ ℓ L).toReal *
            (if allHitsFromScale cfg (L g₀) x = false then (1 : ℝ) else 0)) ≤
        1 / (12 * (2 ^ n : ℝ)) := by
      rw [levelJointPMF_eq_pi, Cslib.Probability.PMF.sum_pi_mul_eval _ g₀
        (fun d ↦ if allHitsFromScale cfg d x = false then (1 : ℝ) else 0)]
      have heq :
          (∑ d : ScaleData cfg ℓ g₀,
            (scaleJointPMF cfg ψ hψ ℓ g₀ d).toReal *
              (if allHitsFromScale cfg d x = false then (1 : ℝ) else 0)) =
          ((scaleJointPMF cfg ψ hψ ℓ g₀).toOuterMeasure
            {d | allHitsFromScale cfg d x = false}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        rfl
      rw [heq]
      exact singleScale_missingHit_prob_le hε0 cfg hreps hψ ℓ g₀ x hpx hg₀_ge
    have hterm2 :
        (∑ g : Fin (gridSize n ε),
          ∑ L : LevelData cfg ℓ,
            (levelJointPMF cfg ψ hψ ℓ L).toReal *
              (if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
                ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0)) ≤
        1 / (12 * (2 ^ n : ℝ)) := by
      have h_each_g : ∀ g : Fin (gridSize n ε),
          (∑ L : LevelData cfg ℓ,
            (levelJointPMF cfg ψ hψ ℓ L).toReal *
              (if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
                ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0)) ≤
          1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ)) := by
        intro g
        by_cases hgle : g ≤ g₀
        · have heq :
              (∑ L : LevelData cfg ℓ,
                (levelJointPMF cfg ψ hψ ℓ L).toReal *
                  (if g ≤ g₀ ∧ allHitsFromScale cfg (L g) x = true then
                    ((scaleReconPMF cfg (L g) x c₀ c₁).toOuterMeasure badC).toReal else 0)) =
              ∑ d : ScaleData cfg ℓ g,
                (scaleJointPMF cfg ψ hψ ℓ g d).toReal *
                  (if allHitsFromScale cfg d x = true then
                    ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal else 0) := by
            simp only [hgle, true_and]
            rw [levelJointPMF_eq_pi]
            exact Cslib.Probability.PMF.sum_pi_mul_eval _ g
              (fun d ↦ if allHitsFromScale cfg d x = true then
                ((scaleReconPMF cfg d x c₀ c₁).toOuterMeasure badC).toReal else 0)
          rw [heq]
          have hgeps_le : gridEps n ℓ ε g ≤ (1 / 10 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x := by
            have h1 := (gridEps_mono n ℓ hε0 hgle).trans hg₀_le
            have hnn : 0 ≤ nodeEps ε ψ (Nat.le_of_lt ℓ.2) x := nodeEps_nonneg hε0.le ψ _ x
            linarith only [h1, hnn]
          exact singleScale_findCoeffs_fail_le hε0 cfg hfc hψ ℓ g x hpx hgeps_le c₀ c₁ hc₀ hc₁
        · simp only [hgle, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          positivity
      have hsum_g := Finset.sum_le_sum (fun g (_ : g ∈ Finset.univ) ↦ h_each_g g)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_g
      have hG_pos : (0 : ℝ) < (gridSize n ε : ℝ) := by
        have := gridSize_pos n ε
        exact_mod_cast (by omega : 0 < gridSize n ε)
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hcancel : (gridSize n ε : ℝ) * (1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) =
          1 / (12 * (2 ^ n : ℝ)) := by field_simp [hG_pos.ne', h2n_pos.ne']
      linarith only [hsum_g, hcancel]
    have hadd : 1 / (12 * (2 ^ n : ℝ)) + 1 / (12 * (2 ^ n : ℝ)) = 1 / (6 * (2 ^ n : ℝ)) := by
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      field_simp [h2n_pos.ne']
      ring
    linarith only [hterm1, hterm2, hadd]

/-- Core height-induction lemma on `allLevelsJointPMF` (Lemma `lem:node-fidelity-invariant`). -/
private lemma node_fidelity_invariant_allLevels {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hfc : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      (cfg.fcScheme ℓ g).EstimatesFrobenius
        (Real.sqrt (gridEps n ℓ ε g) / 3)
        ((1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) /
          (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ)))
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (((allLevelsJointPMF cfg ψ hψ).bind fun D ↦
          reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
            (allLevelsEquiv cfg D).2 k hk).toOuterMeasure
        {codes | ¬ NodeInvariant ε ψ hk codes}).toReal ≤
        (∑ j ∈ Finset.range k, (2 ^ (n - 1 - j) : ℝ)) / (6 * (2 ^ n : ℝ))
  | 0, hk => by
      simp only [Finset.range_zero, Finset.sum_empty, zero_div]
      simp_rw [reconstructHeightPMF_zero]
      rw [PMF.bind_const]
      have hinv0 : NodeInvariant ε ψ hk (fun _ ↦ .leaf) := by
        intro x _
        have h0 := pureFrobDist_zero_qubits
          (norm_decodeNodeCode (NodeCode.leaf : NodeCode n ε 0))
          (show ‖castQubitState (by omega : n - (n - 0) = 0)
            (condPureState ψ (Nat.sub_le n 0) x)‖ = 1 by
            rw [norm_castQubitState]; exact norm_condPureState ψ (Nat.sub_le n 0) x)
        rw [h0]
        positivity
      have hzero :
          (PMF.pure (fun _ : Fin (n - 0) → Bool ↦
            (NodeCode.leaf : NodeCode n ε 0))).toOuterMeasure
            {codes | ¬ NodeInvariant ε ψ hk codes} = 0 := by
        simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hinv0,
          not_true_eq_false, ↓reduceIte]
      rw [hzero, ENNReal.toReal_zero]
  | k + 1, hk => by
      set ℓ : Fin n := ⟨n - (k + 1), height_level_lt hk⟩
      have h_sub : n - (ℓ + 1) = k := height_sub_eq hk
      have h_len : n - k = (ℓ : ℕ) + 1 := height_len_eq hk
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      let childDist : PMF ((Fin (n - k) → Bool) → NodeCode n ε k) :=
        (allLevelsJointPMF cfg ψ hψ).bind fun D ↦
          reconstructHeightPMF cfg (allLevelsEquiv cfg D).1 (allLevelsEquiv cfg D).2 k hk_le
      let stepKernel :
          ((Fin (n - k) → Bool) → NodeCode n ε k) →
          PMF ((Fin (n - (k + 1)) → Bool) → NodeCode n ε (k + 1)) :=
        fun childCodes ↦
          (levelJointPMF cfg ψ hψ ℓ).bind fun L ↦
            Cslib.Probability.PMF.pi (fun x : Fin (n - (k + 1)) → Bool ↦
              let x' : Fin ℓ → Bool := fun i ↦ x i
              let c₀ : NodeCode n ε (n - (ℓ + 1)) :=
                (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                  Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr (height_len_eq hk) i))
              let c₁ : NodeCode n ε (n - (ℓ + 1)) :=
                (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                  Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr (height_len_eq hk) i))
              (reconstructNodeFromLevel cfg L x' c₀ c₁).map (fun c ↦
                height_succ_eq hk ▸ c))
      have h_markov :
          ((allLevelsJointPMF cfg ψ hψ).bind fun D ↦
            reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
              (allLevelsEquiv cfg D).2 (k + 1) hk) =
          childDist.bind stepKernel := by
        dsimp only [childDist]
        rw [allLevelsJointPMF_eq_pi]
        have h_lhs_eq :
            ((Cslib.Probability.PMF.pi (levelJointPMF cfg ψ hψ)).bind fun D ↦
              reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                (allLevelsEquiv cfg D).2 (k + 1) hk) =
            (levelJointPMF cfg ψ hψ ℓ).bind fun L ↦
              (Cslib.Probability.PMF.pi
                (Function.update (levelJointPMF cfg ψ hψ) ℓ (PMF.pure L))).bind fun D ↦
                (reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                  (allLevelsEquiv cfg D).2 k hk_le).bind fun childCodes ↦
                  Cslib.Probability.PMF.pi (fun x : Fin (n - (k + 1)) → Bool ↦
                    let x' : Fin ℓ → Bool := fun i ↦ x i
                    let c₀ : NodeCode n ε (n - (ℓ + 1)) :=
                      (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                        Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr (height_len_eq hk) i))
                    let c₁ : NodeCode n ε (n - (ℓ + 1)) :=
                      (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                        Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr (height_len_eq hk) i))
                    (reconstructNodeFromLevel cfg L x' c₀ c₁).map (fun c ↦
                      height_succ_eq hk ▸ c)) := by
          rw [Cslib.Probability.PMF.bind_pi_update (levelJointPMF cfg ψ hψ) ℓ]
          congr 1
          funext D
          rw [reconstructHeightPMF_succ]
          congr 1
          funext childCodes
          dsimp only
          congr 1
          funext x
          congr 1
          rw [reconstructNodePMF_allLevelsEquiv]
        rw [h_lhs_eq]
        have h_indep : ∀ (L : LevelData cfg ℓ),
            ((Cslib.Probability.PMF.pi
              (Function.update (levelJointPMF cfg ψ hψ) ℓ (PMF.pure L))).bind fun D ↦
              reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                (allLevelsEquiv cfg D).2 k hk_le) =
            ((Cslib.Probability.PMF.pi (levelJointPMF cfg ψ hψ)).bind fun D ↦
              reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                (allLevelsEquiv cfg D).2 k hk_le) := by
          intro L
          have h_each : ∀ L' : LevelData cfg ℓ,
              ((Cslib.Probability.PMF.pi
                (Function.update (levelJointPMF cfg ψ hψ) ℓ (PMF.pure L'))).bind fun D ↦
                reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                  (allLevelsEquiv cfg D).2 k hk_le) =
              ((Cslib.Probability.PMF.pi
                (Function.update (levelJointPMF cfg ψ hψ) ℓ (PMF.pure L))).bind fun D ↦
                reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                  (allLevelsEquiv cfg D).2 k hk_le) := by
            intro L'
            have hupd_dist :
                (Cslib.Probability.PMF.pi
                  (Function.update (levelJointPMF cfg ψ hψ) ℓ (PMF.pure L'))).map
                  (fun D ↦ Function.update D ℓ L) =
                Cslib.Probability.PMF.pi
                  (Function.update (levelJointPMF cfg ψ hψ) ℓ (PMF.pure L)) := by
              let fupd : ∀ ℓ' : Fin n, LevelData cfg ℓ' → LevelData cfg ℓ' :=
                fun ℓ' v ↦ if h : ℓ' = ℓ then h ▸ L else v
              have hcomp :
                  (fun D : AllLevelsData cfg ↦ Function.update D ℓ L) =
                  fun D ℓ' ↦ fupd ℓ' (D ℓ') := by
                funext D ℓ'; simp [Function.update, fupd]
              rw [hcomp, ← Cslib.Probability.PMF.pi_map _ fupd]
              congr 1
              funext ℓ'
              by_cases hℓ' : ℓ' = ℓ
              · subst hℓ'
                simp only [fupd, ↓reduceDIte, Function.update_self]
                exact PMF.map_const _ L
              · simp only [fupd, hℓ', ↓reduceDIte, Function.update_of_ne hℓ']
                exact PMF.map_id _
            rw [← hupd_dist, PMF.bind_map]
            congr 1
            funext D
            dsimp only [Function.comp_def]
            exact reconstructHeightPMF_eq_of_eq_ge cfg D (Function.update D ℓ L) k hk_le
              (fun ℓ' hℓ' ↦ by
                have hne : ℓ' ≠ ℓ := by
                  intro heq; subst heq; dsimp only [ℓ] at hℓ'; omega
                simp [Function.update_of_ne hne])
          rw [← Cslib.Probability.PMF.pi_bind_update (levelJointPMF cfg ψ hψ) ℓ, PMF.bind_bind]
          simp_rw [h_each]
          exact (PMF.bind_const _ _).symm
        have h_swap :
            ((levelJointPMF cfg ψ hψ ℓ).bind fun L ↦
              ((Cslib.Probability.PMF.pi
                (Function.update (levelJointPMF cfg ψ hψ) ℓ (PMF.pure L))).bind fun D ↦
                reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                  (allLevelsEquiv cfg D).2 k hk_le).bind fun childCodes ↦
                Cslib.Probability.PMF.pi (fun x : Fin (n - (k + 1)) → Bool ↦
                  let x' : Fin ℓ → Bool := fun i ↦ x i
                  let c₀ : NodeCode n ε (n - (ℓ + 1)) :=
                    (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                      Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr (height_len_eq hk) i))
                  let c₁ : NodeCode n ε (n - (ℓ + 1)) :=
                    (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                      Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr (height_len_eq hk) i))
                  (reconstructNodeFromLevel cfg L x' c₀ c₁).map (fun c ↦
                    height_succ_eq hk ▸ c))) =
            ((Cslib.Probability.PMF.pi (levelJointPMF cfg ψ hψ)).bind fun D ↦
              reconstructHeightPMF cfg (allLevelsEquiv cfg D).1
                (allLevelsEquiv cfg D).2 k hk_le).bind stepKernel := by
          simp_rw [h_indep]
          exact PMF.bind_comm _ _ _
        simpa only [PMF.bind_bind] using h_swap
      rw [h_markov]
      have h_step_bound :
          ∀ childCodes ∈ childDist.support,
            childCodes ∈ {c | NodeInvariant ε ψ hk_le c} →
            ((stepKernel childCodes).toOuterMeasure
              {codes | ¬ NodeInvariant ε ψ hk codes}).toReal ≤
              (2 ^ (n - 1 - k) : ℝ) / (6 * (2 ^ n : ℝ)) := by
        intro childCodes _ hchild
        simp only [Set.mem_ofPred_eq] at hchild
        let bad_x : (Fin (n - (k + 1)) → Bool) →
            Set ((Fin (n - (k + 1)) → Bool) → NodeCode n ε (k + 1)) := fun x ↦
          {codes | 0 < prefixProb ψ (Nat.sub_le n (k + 1)) x ∧
            ((k + 2 : ℕ) : ℝ) * Real.sqrt (nodeEps ε ψ (Nat.sub_le n (k + 1)) x) <
              pureFrobDist (decodeNodeCode (codes x))
                (castQubitState (by omega : n - (n - (k + 1)) = k + 1)
                  (condPureState ψ (Nat.sub_le n (k + 1)) x))}
        have hsub : {codes | ¬ NodeInvariant ε ψ hk codes} ⊆
            ⋃ x ∈ (Finset.univ : Finset (Fin (n - (k + 1)) → Bool)), bad_x x := by
          intro codes hcodes
          simp only [Set.mem_ofPred_eq, NodeInvariant, not_forall, not_le] at hcodes
          rcases hcodes with ⟨x, hpx, hgt⟩
          exact Set.mem_biUnion (Finset.mem_univ x) ⟨hpx, hgt⟩
        have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
          (toOuterMeasure_ne_top _ _)).mpr ((stepKernel childCodes).toOuterMeasure.mono hsub)
        refine hmono.trans ?_
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
          (stepKernel childCodes) Finset.univ bad_x).trans ?_
        have h_each_x : ∀ x : Fin (n - (k + 1)) → Bool,
            ((stepKernel childCodes).toOuterMeasure (bad_x x)).toReal ≤
              1 / (6 * (2 ^ n : ℝ)) := by
          intro x
          by_cases hpx : 0 < prefixProb ψ (Nat.sub_le n (k + 1)) x
          · let x' : Fin ℓ → Bool := fun i ↦ x i
            let c₀ : NodeCode n ε (n - (ℓ + 1)) :=
              (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr (height_len_eq hk) i))
            let c₁ : NodeCode n ε (n - (ℓ + 1)) :=
              (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
                Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr (height_len_eq hk) i))
            have hmarg_x : (stepKernel childCodes).map (fun codes ↦ codes x) =
                ((levelJointPMF cfg ψ hψ ℓ).bind fun L ↦
                  reconstructNodeFromLevel cfg L x' c₀ c₁).map (fun c ↦
                    height_succ_eq hk ▸ c) := by
              dsimp only [stepKernel]
              rw [PMF.map_bind, PMF.map_bind]
              congr 1
              funext L
              exact Cslib.Probability.PMF.pi_map_eval _ x
            have hbad_eq :
                (stepKernel childCodes).toOuterMeasure (bad_x x) =
                ((levelJointPMF cfg ψ hψ ℓ).bind fun L ↦
                  reconstructNodeFromLevel cfg L x' c₀ c₁).toOuterMeasure
                  {c | ((n - (ℓ + 1) + 2 : ℕ) : ℝ) *
                      Real.sqrt (nodeEps ε ψ (Nat.le_of_lt ℓ.2) x') <
                    pureFrobDist (decodeNodeCode c)
                      (castQubitState (by omega : n - (ℓ : ℕ) = n - (ℓ + 1) + 1)
                        (condPureState ψ (Nat.le_of_lt ℓ.2) x'))} := by
              have h1 : (stepKernel childCodes).toOuterMeasure (bad_x x) =
                  ((stepKernel childCodes).map (fun codes ↦ codes x)).toOuterMeasure
                    {c : NodeCode n ε (k + 1) |
                      ((k + 2 : ℕ) : ℝ) * Real.sqrt (nodeEps ε ψ (Nat.sub_le n (k + 1)) x) <
                        pureFrobDist (decodeNodeCode c)
                          (castQubitState (by omega : n - (n - (k + 1)) = k + 1)
                            (condPureState ψ (Nat.sub_le n (k + 1)) x))} := by
                rw [PMF.toOuterMeasure_map_apply]
                congr 1
                ext codes
                simp [bad_x, hpx]
              rw [h1, hmarg_x, PMF.toOuterMeasure_map_apply]
              congr 1
              ext c
              simp only [Set.mem_preimage, Set.mem_ofPred_eq]
              have hk2 : n - (ℓ + 1) + 2 = k + 2 := by dsimp only [ℓ]; omega
              have hcast_cond :
                  castQubitState (by omega : n - (n - (k + 1)) = k + 1)
                    (condPureState ψ (Nat.sub_le n (k + 1)) x) =
                  castQubitState (height_succ_eq hk)
                    (castQubitState (by omega : n - (ℓ : ℕ) = n - (ℓ + 1) + 1)
                      (condPureState ψ (Nat.le_of_lt ℓ.2) x')) := by
                rw [castQubitState_castQubitState]
              rw [decodeNodeCode_eqRec (height_succ_eq hk) c, hk2,
                hcast_cond, pureFrobDist_castQubitState]
            rw [hbad_eq]
            refine singleNode_level_fail_le hε0 cfg hfc hreps hψ ℓ x' hpx c₀ c₁ ?_ ?_
            · intro hpx0
              have hpx0' : 0 < prefixProb ψ (Nat.sub_le n k)
                  (fun i : Fin (n - k) ↦
                    Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr h_len i)) := by
                rwa [prefixProb_cast h_len (Nat.sub_le n k) (by omega : (ℓ : ℕ) + 1 ≤ n)]
              have hch := hchild _ hpx0'
              rw [nodeEps_cast h_len (Nat.sub_le n k) (by omega : (ℓ : ℕ) + 1 ≤ n)] at hch
              have hc0_eq : pureFrobDist (decodeNodeCode c₀)
                  (condPureState ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x' false)) =
                  pureFrobDist
                    (decodeNodeCode (childCodes (fun i : Fin (n - k) ↦
                      Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr h_len i))))
                    (castQubitState (by omega : n - (n - k) = k)
                      (condPureState ψ (Nat.sub_le n k) (fun i : Fin (n - k) ↦
                        Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr h_len i)))) := by
                dsimp only [c₀]
                rw [decodeNodeCode_eqRec h_sub.symm,
                  condPureState_cast h_len (Nat.sub_le n k) (by omega : (ℓ : ℕ) + 1 ≤ n)
                    (by omega) h_sub]
                rw [← pureFrobDist_castQubitState h_sub.symm, castQubitState_castQubitState,
                  castQubitState_rfl]
              rw [hc0_eq, h_sub]
              exact hch
            · intro hpx1
              have hpx1' : 0 < prefixProb ψ (Nat.sub_le n k)
                  (fun i : Fin (n - k) ↦
                    Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr h_len i)) := by
                rwa [prefixProb_cast h_len (Nat.sub_le n k) (by omega : (ℓ : ℕ) + 1 ≤ n)]
              have hch := hchild _ hpx1'
              rw [nodeEps_cast h_len (Nat.sub_le n k) (by omega : (ℓ : ℕ) + 1 ≤ n)] at hch
              have hc1_eq : pureFrobDist (decodeNodeCode c₁)
                  (condPureState ψ (by omega : (ℓ : ℕ) + 1 ≤ n) (Fin.snoc x' true)) =
                  pureFrobDist
                    (decodeNodeCode (childCodes (fun i : Fin (n - k) ↦
                      Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr h_len i))))
                    (castQubitState (by omega : n - (n - k) = k)
                      (condPureState ψ (Nat.sub_le n k) (fun i : Fin (n - k) ↦
                        Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr h_len i)))) := by
                dsimp only [c₁]
                rw [decodeNodeCode_eqRec h_sub.symm,
                  condPureState_cast h_len (Nat.sub_le n k) (by omega : (ℓ : ℕ) + 1 ≤ n)
                    (by omega) h_sub]
                rw [← pureFrobDist_castQubitState h_sub.symm, castQubitState_castQubitState,
                  castQubitState_rfl]
              rw [hc1_eq, h_sub]
              exact hch
          · have hempty : bad_x x = ∅ := by
              ext codes; simp [bad_x, hpx]
            have hzero : (stepKernel childCodes).toOuterMeasure ∅ = 0 := by simp
            rw [hempty, hzero, ENNReal.toReal_zero]
            positivity
        have hsum_x := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ h_each_x x)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_x
        have hpow_eq : (2 ^ (n - (k + 1)) : ℝ) = (2 ^ (n - 1 - k) : ℝ) := by
          congr 1; omega
        rw [hpow_eq] at hsum_x
        have hdiv : (2 ^ (n - 1 - k) : ℝ) * (1 / (6 * (2 ^ n : ℝ))) =
            (2 ^ (n - 1 - k) : ℝ) / (6 * (2 ^ n : ℝ)) := by ring
        linarith only [hsum_x, hdiv]
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le childDist stepKernel
        {c | NodeInvariant ε ψ hk_le c} {codes | ¬ NodeInvariant ε ψ hk codes}
        (by positivity : 0 ≤ (2 ^ (n - 1 - k) : ℝ) / (6 * (2 ^ n : ℝ))) h_step_bound
      have hcompl : ({c | NodeInvariant ε ψ hk_le c} : Set _)ᶜ =
          {c | ¬ NodeInvariant ε ψ hk_le c} := rfl
      rw [hcompl] at hbind
      have ih := node_fidelity_invariant_allLevels hε0 cfg hfc hreps hψ k hk_le
      rw [Finset.sum_range_succ, add_div]
      linarith only [hbind, ih]

/-- Lemma `lem:node-fidelity-invariant` (Section 3.2 of `arXiv:2601.04444`):
Under any configuration `cfg` meeting the `Find-Coeffs` and repetition specifications of
`exists_tomographyCoreConfig`, running Algorithm 1 (`buildMeasurementSet`) on `|ψ⟩` followed by
bottom-up reconstruction (`reconstructHeightPMF`) up to height `k ≤ n` satisfies the invariant
`d_F(|ψ̂_x⟩, |ψ_x⟩) ≤ (k + 1) √ε_x` simultaneously for all `x ∈ {0,1}^{n - k}` with `p_x > 0`,
with failure probability at most `(∑_{j < k} 2^{n - 1 - j}) / (6 * 2^n) < 1 / 6`. -/
theorem node_fidelity_invariant {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hfc : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      (cfg.fcScheme ℓ g).EstimatesFrobenius
        (Real.sqrt (gridEps n ℓ ε g) / 3)
        ((1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) /
          (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ)))
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (k : ℕ) (hk : k ≤ n) :
    let heightDist := (buildMeasurementSet cfg).bind fun sb ↦
      (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
        (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
          (isDensityMatrix_pureState hψ))).bind fun raw ↦
        reconstructHeightPMF cfg sb.1 raw k hk
    (heightDist.toOuterMeasure {codes | ¬ NodeInvariant ε ψ hk codes}).toReal ≤
      (∑ j ∈ Finset.range k, (2 ^ (n - 1 - j) : ℝ)) / (6 * (2 ^ n : ℝ)) := by
  dsimp only
  have hdist_eq :
      ((buildMeasurementSet cfg).bind fun sb ↦
        (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
          (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
            (isDensityMatrix_pureState hψ))).bind fun raw ↦
          reconstructHeightPMF cfg sb.1 raw k hk) =
      (allLevelsJointPMF cfg ψ hψ).bind fun D ↦
        reconstructHeightPMF cfg (allLevelsEquiv cfg D).1 (allLevelsEquiv cfg D).2 k hk := by
    have h1 :
        ((buildMeasurementSet cfg).bind fun sb ↦
          (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
            (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
              (isDensityMatrix_pureState hψ))).bind fun raw ↦
            reconstructHeightPMF cfg sb.1 raw k hk) =
        (((buildMeasurementSet cfg).bind fun sb ↦
          (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
            (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
              (isDensityMatrix_pureState hψ))).map fun raw ↦ (sb.1, raw)).bind fun sr ↦
          reconstructHeightPMF cfg sr.1 sr.2 k hk) := by
      rw [PMF.bind_bind]
      congr 1
      funext sb
      rw [PMF.bind_map]
      rfl
    rw [h1, buildAndMeasure_eq_allLevelsJointPMF cfg ψ hψ, PMF.bind_map]
    rfl
  rw [hdist_eq]
  exact node_fidelity_invariant_allLevels hε0 cfg hfc hreps hψ k hk

/-- Failure probability bound (`≤ 1 / 3`) for `tomographyCoreDist cfg ψ hψ` under any valid
configuration `cfg` satisfying the `Find-Coeffs` and repetition specifications. -/
theorem tomographyCoreDist_fail_le {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hfc : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      (cfg.fcScheme ℓ g).EstimatesFrobenius
        (Real.sqrt (gridEps n ℓ ε g) / 3)
        ((1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) /
          (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ)))
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    ((tomographyCoreDist cfg ψ hψ).toOuterMeasure
      {c | ((n + 1 : ℕ) : ℝ) * Real.sqrt ε <
        pureFrobDist (decodeNodeCode c) ψ}).toReal ≤ 1 / 3 := by
  set heightDist := (buildMeasurementSet cfg).bind fun sb ↦
    (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
      (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
        (isDensityMatrix_pureState hψ))).bind fun raw ↦
      reconstructHeightPMF cfg sb.1 raw n le_rfl
  have hcore_eq : tomographyCoreDist cfg ψ hψ =
      heightDist.map (fun f ↦ f (fun i ↦ Fin.elim0 (finCongr (Nat.sub_self n) i))) := by
    rw [tomographyCoreDist_eq_bind]
    simp_rw [tomographyFromMeasurements_eq_map]
    dsimp only [heightDist]
    rw [PMF.map_bind]
    congr 1
    funext sb
    rw [PMF.map_bind]
  rw [hcore_eq, PMF.toOuterMeasure_map_apply]
  have hsub :
      ((fun f : (Fin (n - n) → Bool) → NodeCode n ε n ↦
          f (fun i ↦ Fin.elim0 (finCongr (Nat.sub_self n) i))) ⁻¹'
        {c | ((n + 1 : ℕ) : ℝ) * Real.sqrt ε < pureFrobDist (decodeNodeCode c) ψ}) ⊆
      {codes | ¬ NodeInvariant ε ψ le_rfl codes} := by
    intro codes hcodes hinv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hcodes
    set x0 : Fin (n - n) → Bool := fun i ↦ Fin.elim0 (finCongr (Nat.sub_self n) i)
    have hpx0 : prefixProb ψ (Nat.sub_le n n) x0 = 1 := by
      have h := prefixProb_cast (Nat.sub_self n) (Nat.sub_le n n) (Nat.zero_le n) ψ Fin.elim0
      rw [prefixProb_zero_eq_one hψ] at h
      exact h
    have hnode := hinv x0 (by rw [hpx0]; norm_num)
    have heps0 : nodeEps ε ψ (Nat.sub_le n n) x0 = ε := by
      have h := nodeEps_cast (Nat.sub_self n) (Nat.sub_le n n) (Nat.zero_le n) ε ψ Fin.elim0
      rw [h, nodeEps_eq, pow_zero, prefixProb_zero_eq_one hψ, one_mul, div_one]
    have hcond0 :
        castQubitState (by omega : n - (n - n) = n) (condPureState ψ (Nat.sub_le n n) x0) =
          castQubitState (Nat.sub_zero n) (condPureState ψ (Nat.zero_le n) Fin.elim0) :=
      condPureState_cast (Nat.sub_self n) (Nat.sub_le n n) (Nat.zero_le n)
        (by omega) (Nat.sub_zero n) ψ Fin.elim0
    rw [heps0, hcond0] at hnode
    have htri := pureFrobDist_triangle (decodeNodeCode (codes x0))
      (castQubitState (Nat.sub_zero n) (condPureState ψ (Nat.zero_le n) Fin.elim0)) ψ
    rw [pureFrobDist_condPureState_zero hψ, add_zero] at htri
    linarith only [hcodes, hnode, htri]
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top heightDist _)
    (toOuterMeasure_ne_top heightDist _)).mpr (heightDist.toOuterMeasure.mono hsub)
  refine hmono.trans ?_
  refine (node_fidelity_invariant hε0 cfg hfc hreps hψ n le_rfl).trans ?_
  have hgeom : ∑ j ∈ Finset.range n, (2 ^ (n - 1 - j) : ℝ) ≤ (2 ^ n : ℝ) := by
    have hrew : ∑ j ∈ Finset.range n, (2 ^ (n - 1 - j) : ℝ) =
        ∑ r ∈ Finset.range n, (2 : ℝ) ^ r := by
      have h1 := Finset.sum_range_reflect (fun r ↦ (2 : ℝ) ^ r) n
      simpa [Nat.sub_sub] using h1
    rw [hrew]
    have hsum := geom_sum_mul (2 : ℝ) n
    linarith
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  calc (∑ j ∈ Finset.range n, (2 ^ (n - 1 - j) : ℝ)) / (6 * (2 ^ n : ℝ))
      ≤ (2 ^ n : ℝ) / (6 * (2 ^ n : ℝ)) := by gcongr
    _ = 1 / 6 := by field_simp [h2n_pos.ne']
    _ ≤ 1 / 3 := by norm_num

/-- Constant-failure-probability (`≤ 1 / 3`) pure-state tomography core theorem (Section 3.2 of
`arXiv:2601.04444`): for every `n ≥ 1` and `ε ∈ (0, 1]`, there exists a fixed nonadaptive
configuration `cfg : TreeTomographyConfig n ε` using at most `C * 2^n * (n + log(2/ε))^12 / ε`
Pauli product basis measurements such that for every normalized `n`-qubit pure state `|ψ⟩`,
Algorithm 1 + Algorithm 2 outputs a code `c : NodeCode n ε n` with
`d_F(decodeNodeCode c, |ψ⟩) ≤ (n + 1) √ε` with failure probability at most `1 / 3`. -/
theorem tomographyCore_correct :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ cfg : TreeTomographyConfig n ε,
          (cfg.totalMeasurements : ℝ) ≤
            C * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (2 / ε)) ^ 12 / ε ∧
          ∀ (ψ : QubitState n) (hψ : ‖ψ‖ = 1),
            ((tomographyCoreDist cfg ψ hψ).toOuterMeasure
              {c | ((n + 1 : ℕ) : ℝ) * Real.sqrt ε <
                pureFrobDist (decodeNodeCode c) ψ}).toReal ≤ 1 / 3 := by
  rcases exists_tomographyCoreConfig with ⟨C, hC, hCfg⟩
  refine ⟨C, hC, fun n hn ε hε0 hε1 ↦ ?_⟩
  rcases hCfg n hn ε hε0 hε1 with ⟨cfg, hM_le, hfc, hreps⟩
  exact ⟨cfg, hM_le, fun ψ hψ ↦ tomographyCoreDist_fail_le hε0 cfg hfc hreps hψ⟩

end NodeFidelityInvariant

end Papers.arxiv_2601_04444
