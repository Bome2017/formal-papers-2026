module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Martin Steinbach, Bence
   Temesi, Andreea-Iulia Lefterovici, Antonio F. Rotundo, "Approximate Sparse State Preparation
   with the Grover-Rudolph Algorithm", arXiv:2604.24973, https://arxiv.org/abs/2604.24973.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24973.ExactOpt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Merging, Overlap Estimation, and Rigorous Overlap Lower Bound

Formalization of Section 4 (*The Approximate Optimization*) of
*Approximate Sparse State Preparation with the Grover--Rudolph Algorithm* (`arXiv:2604.24973`).

## Main definitions

* `Papers.arxiv_2604_24973.patternProb`: probability weight `P_x^{(G)} = ∑_{b ∈ B(x)} |α_b|^2`
  of a control pattern `x` in an active circuit (`main.tex:610-614`).
* `Papers.arxiv_2604_24973.ActiveCluster`, `Papers.arxiv_2604_24973.ValidActiveClusters`:
  active clusters tracking baseline control patterns absorbed into merged gates
  (`main.tex:578-591`).
* `Papers.arxiv_2604_24973.clusterLoss`, `Papers.arxiv_2604_24973.overlapEstimator`:
  cluster overlap loss `L_C` and repeated-merge overlap estimator `F_est = 1 - ∑_C L_C`
  (`main.tex:646-659`).
* `Papers.arxiv_2604_24973.clusterX`, `Papers.arxiv_2604_24973.clusterY`,
  `Papers.arxiv_2604_24973.optimalClusterAngle`: optimal merged angle
  `θ_C = 2 arg(X_C + i Y_C)` (`eq:theta_C`, `main.tex:678-687`).
* `Papers.arxiv_2604_24973.amplificationFactor`,
  `Papers.arxiv_2604_24973.clusterAmplification`: prefix amplification factors `R_x^{(k)}` and
  cluster maxima `R_C` (`main.tex:709-729`).
* `Papers.arxiv_2604_24973.thresholdSchedule`: linear overlap threshold schedule `F^{(s)}`
  (`main.tex:548-551`).

## Main results

* `Papers.arxiv_2604_24973.single_merge_overlap` (**Proposition 1**, `prop:single-merge`,
  `main.tex:616-639`): exact overlap after merging two control patterns into an arbitrary angle
  `θ_C`.
* `Papers.arxiv_2604_24973.overlapEstimator_merge`,
  `Papers.arxiv_2604_24973.overlapEstimator_strip`: incremental estimator update identities
  (`main.tex:660-671`).
* `Papers.arxiv_2604_24973.optimalClusterAngle_minimizes_clusterLoss`,
  `Papers.arxiv_2604_24973.optimalClusterAngle_mem_Icc`: optimality and `[0, π]`-invariance of
  `θ_C = 2 arg(X_C + i Y_C)` (`main.tex:673-691`).
* `Papers.arxiv_2604_24973.overlapEstimator_exact_single_layer` (**Proposition 2**,
  `main.tex:693-702`): exactness `F_est = ⟨ψ̃ | ψ⟩` when all merges occur within a single layer.
* `Papers.arxiv_2604_24973.overlap_lower_bound`,
  `Papers.arxiv_2604_24973.rootFidelity_lower_bound` (**Theorem 1**, `thm:rigorous_bound`,
  `main.tex:731-837`): rigorous multi-layer overlap lower bound `⟨ψ̃ | ψ⟩ ≥ 1 - ∑_C R_C L_C`.
* `Papers.arxiv_2604_24973.example_not_allowed_stripping`,
  `Papers.arxiv_2604_24973.example_cascaded_stripping`,
  `Papers.arxiv_2604_24973.example_clusters`,
  `Papers.arxiv_2604_24973.nonvacuity_multilayer_witness`: Section 4 worked examples and
  intended-domain joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2604_24973

open Finset Real
open scoped BigOperators

/-! ### Pattern probabilities and single-layer overlap master formula -/

/-- Probability weight `P_x^{(G)} = ∑_{b ∈ B(x)} |α_b|^2` of a control pattern `x` in the
coarse-grained state entering layer `k` of circuit `Θ` (`main.tex:610-614`). -/
noncomputable def patternProb {n : ℕ} (Θ : AngleTable n) (k : Fin n) (x : ControlPattern k.1) :
    ℝ :=
  ∑ b ∈ consistentBitstrings x, preparedAmp Θ k.1 k.2.le b ^ 2

/-- `patternProb Θ k x` coincides with `Cslib.Quantum.measureProb` of the entering layer state on
`B(x)`. -/
theorem patternProb_eq_measureProb {n : ℕ} (Θ : AngleTable n) (k : Fin n)
    (x : ControlPattern k.1) :
    patternProb Θ k x =
      Cslib.Quantum.measureProb (layerState Θ k.1 k.2.le) (consistentBitstrings x) := by
  unfold patternProb Cslib.Quantum.measureProb
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [layerState_apply, sq_abs]

private theorem suffix_inner_eq_of_agree_after {n : ℕ} (k₀ : Fin n) (Θ Θ' : AngleTable n)
    (hafter : ∀ j : Fin n, k₀.1 < j.1 → Θ' j = Θ j) :
    ∀ (d : ℕ) (m : ℕ) (hm : m ≤ n) (_hd : n - m = d) (_hkm : k₀.1 + 1 ≤ m) (s : Fin m → Bool),
      ∑ t : Fin (n - m) → Bool,
          preparedAmp Θ' n le_rfl (extendBits hm s t) *
            preparedAmp Θ n le_rfl (extendBits hm s t) =
        preparedAmp Θ' m hm s * preparedAmp Θ m hm s := by
  intro d
  induction d with
  | zero =>
    intro m hm hd _ s
    have hmn : m = n := by omega
    subst hmn
    exact sum_extendBits_refl s fun b ↦
      preparedAmp Θ' m le_rfl b * preparedAmp Θ m le_rfl b
  | succ d ih =>
    intro m hm hd hkm s
    have hms : m + 1 ≤ n := by omega
    rw [sum_suffix_eq_add hms s fun b ↦
      preparedAmp Θ' n le_rfl b * preparedAmp Θ n le_rfl b]
    rw [ih (m + 1) hms (by omega) (by omega), ih (m + 1) hms (by omega) (by omega)]
    rw [preparedAmp_snoc, preparedAmp_snoc, preparedAmp_snoc, preparedAmp_snoc]
    have hθeq : Θ' ⟨m, hms⟩ s = Θ ⟨m, hms⟩ s := congrFun (hafter ⟨m, hms⟩ (by dsimp; omega)) s
    rw [hθeq]
    simp only [branchFactor_false, branchFactor_true]
    have hcs := Real.cos_sq_add_sin_sq (Θ ⟨m, hms⟩ s / 2)
    calc
      preparedAmp Θ' m hm s * Real.cos (Θ ⟨m, hms⟩ s / 2) *
          (preparedAmp Θ m hm s * Real.cos (Θ ⟨m, hms⟩ s / 2)) +
        preparedAmp Θ' m hm s * Real.sin (Θ ⟨m, hms⟩ s / 2) *
          (preparedAmp Θ m hm s * Real.sin (Θ ⟨m, hms⟩ s / 2))
          = preparedAmp Θ' m hm s * preparedAmp Θ m hm s *
              (Real.cos (Θ ⟨m, hms⟩ s / 2) ^ 2 + Real.sin (Θ ⟨m, hms⟩ s / 2) ^ 2) := by ring
      _ = preparedAmp Θ' m hm s * preparedAmp Θ m hm s := by rw [hcs, mul_one]

/-- **General single-layer overlap formula**: if two circuits `Θ` and `Θ'` agree on every layer
other than `k₀`, then the overlap between their prepared states equals
`1 - ∑_{b ∈ {0,1}^{k₀}} (1 - cos((Θ_{k₀}(b) - Θ'_{k₀}(b)) / 2)) |α_b|²`. -/
theorem singleLayer_overlap_complex {n : ℕ} (k₀ : Fin n) (Θ Θ' : AngleTable n)
    (hother : ∀ j : Fin n, j ≠ k₀ → Θ' j = Θ j) :
    inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false))
      ((groverRudolphCircuit Θ).run (fun _ ↦ false)) =
      ((1 - ∑ b : Fin k₀.1 → Bool,
        (1 - Real.cos ((Θ k₀ b - Θ' k₀ b) / 2)) *
          preparedAmp Θ k₀.1 k₀.2.le b ^ 2 : ℝ) : ℂ) := by
  rw [groverRudolphCircuit_run_zero, groverRudolphCircuit_run_zero, inner_realState]
  congr 1
  have hpre : ∀ (s : Fin k₀.1 → Bool),
      preparedAmp Θ' k₀.1 k₀.2.le s = preparedAmp Θ k₀.1 k₀.2.le s := fun s ↦
    preparedAmp_eq_of_agree_lt k₀.2.le (fun j hj ↦
      hother j (fun h ↦ by rw [h] at hj; exact lt_irrefl _ hj)) s
  have hafter : ∀ j : Fin n, k₀.1 < j.1 → Θ' j = Θ j := fun j hj ↦
    hother j (fun h ↦ by rw [h] at hj; exact lt_irrefl _ hj)
  rw [Fintype.sum_equiv (splitBitsEquiv k₀.2.le) _
    (fun p ↦ preparedAmp Θ' n le_rfl (extendBits k₀.2.le p.1 p.2) *
      preparedAmp Θ n le_rfl (extendBits k₀.2.le p.1 p.2))
    (fun b ↦ by
      have hrb : extendBits k₀.2.le (splitBitsEquiv k₀.2.le b).1 (splitBitsEquiv k₀.2.le b).2 =
          b := by
        rw [← splitBitsEquiv_symm_apply, Equiv.symm_apply_apply]
      rw [hrb])]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ s : Fin k₀.1 → Bool,
      ∑ t : Fin (n - k₀.1) → Bool,
          preparedAmp Θ' n le_rfl (extendBits k₀.2.le s t) *
            preparedAmp Θ n le_rfl (extendBits k₀.2.le s t) =
        preparedAmp Θ k₀.1 k₀.2.le s ^ 2 * Real.cos ((Θ k₀ s - Θ' k₀ s) / 2) := by
    intro s
    rw [sum_suffix_eq_add k₀.2 s fun b ↦
      preparedAmp Θ' n le_rfl b * preparedAmp Θ n le_rfl b]
    rw [suffix_inner_eq_of_agree_after k₀ Θ Θ' hafter (n - (k₀.1 + 1)) (k₀.1 + 1) k₀.2 rfl le_rfl,
      suffix_inner_eq_of_agree_after k₀ Θ Θ' hafter (n - (k₀.1 + 1)) (k₀.1 + 1) k₀.2 rfl le_rfl]
    rw [preparedAmp_snoc, preparedAmp_snoc, preparedAmp_snoc, preparedAmp_snoc, hpre s]
    simp only [branchFactor_false, branchFactor_true]
    have hdiff : (Θ k₀ s - Θ' k₀ s) / 2 = Θ k₀ s / 2 - Θ' k₀ s / 2 := by ring
    rw [hdiff, Real.cos_sub]
    ring
  simp_rw [hrow]
  have hnorm := sum_preparedAmp_sq Θ k₀.1 k₀.2.le
  calc
    ∑ s : Fin k₀.1 → Bool, preparedAmp Θ k₀.1 k₀.2.le s ^ 2 * Real.cos ((Θ k₀ s - Θ' k₀ s) / 2)
        = (∑ s : Fin k₀.1 → Bool, preparedAmp Θ k₀.1 k₀.2.le s ^ 2) -
            ∑ s : Fin k₀.1 → Bool,
              (1 - Real.cos ((Θ k₀ s - Θ' k₀ s) / 2)) * preparedAmp Θ k₀.1 k₀.2.le s ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = 1 - ∑ s : Fin k₀.1 → Bool,
          (1 - Real.cos ((Θ k₀ s - Θ' k₀ s) / 2)) * preparedAmp Θ k₀.1 k₀.2.le s ^ 2 := by
          rw [hnorm]

/-- **Proposition 1 (Single-merge overlap, complex inner product)** (`prop:single-merge`,
`main.tex:616-639`): merging two disjoint control patterns `x` and `y` at layer `k₀` (with angles
`θx` and `θy`) into an arbitrary angle `θC` yields overlap
`1 - (1 - cos((θx - θC)/2)) P_x^{(G)} - (1 - cos((θy - θC)/2)) P_y^{(G)}`. -/
theorem single_merge_overlap_complex {n : ℕ} (k₀ : Fin n) (Θ Θ' : AngleTable n)
    {x y : ControlPattern k₀.1} (hdisj : Disjoint (consistentBitstrings x) (consistentBitstrings y))
    (θx θy θC : ℝ)
    (hother : ∀ j : Fin n, j ≠ k₀ → Θ' j = Θ j)
    (hx : ∀ b ∈ consistentBitstrings x, Θ k₀ b = θx)
    (hy : ∀ b ∈ consistentBitstrings y, Θ k₀ b = θy)
    (hmerged : ∀ b ∈ consistentBitstrings x ∪ consistentBitstrings y, Θ' k₀ b = θC)
    (hout : ∀ b ∉ consistentBitstrings x ∪ consistentBitstrings y, Θ' k₀ b = Θ k₀ b) :
    inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false))
      ((groverRudolphCircuit Θ).run (fun _ ↦ false)) =
      ((1 - ((1 - Real.cos ((θx - θC) / 2)) * patternProb Θ k₀ x +
        (1 - Real.cos ((θy - θC) / 2)) * patternProb Θ k₀ y) : ℝ) : ℂ) := by
  rw [singleLayer_overlap_complex k₀ Θ Θ' hother]
  congr 1
  congr 1
  let U : Finset (Fin k₀.1 → Bool) := consistentBitstrings x ∪ consistentBitstrings y
  have hsub :
      ∑ b : Fin k₀.1 → Bool,
          (1 - Real.cos ((Θ k₀ b - Θ' k₀ b) / 2)) * preparedAmp Θ k₀.1 k₀.2.le b ^ 2 =
        ∑ b ∈ U,
          (1 - Real.cos ((Θ k₀ b - Θ' k₀ b) / 2)) * preparedAmp Θ k₀.1 k₀.2.le b ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    intro b _ hbU
    rw [hout b hbU, sub_self, zero_div, Real.cos_zero, sub_self, zero_mul]
  rw [hsub, Finset.sum_union hdisj]
  congr 1
  · unfold patternProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hbx ↦ ?_
    rw [hx b hbx, hmerged b (Finset.mem_union_left _ hbx)]
  · unfold patternProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hby ↦ ?_
    rw [hy b hby, hmerged b (Finset.mem_union_right _ hby)]

/-- **Proposition 1 (Single-merge overlap, real overlap)** (`prop:single-merge`,
`main.tex:616-639`). -/
theorem single_merge_overlap {n : ℕ} (k₀ : Fin n) (Θ Θ' : AngleTable n)
    {x y : ControlPattern k₀.1} (hdisj : Disjoint (consistentBitstrings x) (consistentBitstrings y))
    (θx θy θC : ℝ)
    (hother : ∀ j : Fin n, j ≠ k₀ → Θ' j = Θ j)
    (hx : ∀ b ∈ consistentBitstrings x, Θ k₀ b = θx)
    (hy : ∀ b ∈ consistentBitstrings y, Θ k₀ b = θy)
    (hmerged : ∀ b ∈ consistentBitstrings x ∪ consistentBitstrings y, Θ' k₀ b = θC)
    (hout : ∀ b ∉ consistentBitstrings x ∪ consistentBitstrings y, Θ' k₀ b = Θ k₀ b) :
    (inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false))
      ((groverRudolphCircuit Θ).run (fun _ ↦ false))).re =
      1 - ((1 - Real.cos ((θx - θC) / 2)) * patternProb Θ k₀ x +
        (1 - Real.cos ((θy - θC) / 2)) * patternProb Θ k₀ y) := by
  rw [single_merge_overlap_complex k₀ Θ Θ' hdisj θx θy θC hother hx hy hmerged hout,
    Complex.ofReal_re]

/-- Specialization of Proposition 1 to a neighboring merge (`x.IsNeighbor y j`) into
`z = x.strip j`. -/
theorem single_merge_overlap_neighbor {n : ℕ} (k₀ : Fin n) (Θ Θ' : AngleTable n)
    {x y : ControlPattern k₀.1} {j : Fin k₀.1} (hnb : x.IsNeighbor y j) (θx θy θC : ℝ)
    (hother : ∀ l : Fin n, l ≠ k₀ → Θ' l = Θ l)
    (hx : ∀ b ∈ consistentBitstrings x, Θ k₀ b = θx)
    (hy : ∀ b ∈ consistentBitstrings y, Θ k₀ b = θy)
    (hmerged : ∀ b ∈ consistentBitstrings (x.strip j), Θ' k₀ b = θC)
    (hout : ∀ b ∉ consistentBitstrings (x.strip j), Θ' k₀ b = Θ k₀ b) :
    (inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false))
      ((groverRudolphCircuit Θ).run (fun _ ↦ false))).re =
      1 - ((1 - Real.cos ((θx - θC) / 2)) * patternProb Θ k₀ x +
        (1 - Real.cos ((θy - θC) / 2)) * patternProb Θ k₀ y) := by
  rcases consistentBitstrings_neighbor_merge hnb with ⟨hunion, hdisj⟩
  rw [hunion] at hmerged hout
  exact single_merge_overlap k₀ Θ Θ' hdisj θx θy θC hother hx hy hmerged hout

/-- Specialization of Proposition 1 to an approximate control-stripping move, where the flipped
sibling `x' = x.flipAt j` carries angle `0` (`main.tex:519, 603`). -/
theorem single_merge_overlap_strip {n : ℕ} (k₀ : Fin n) (Θ Θ' : AngleTable n)
    {x : ControlPattern k₀.1} {j : Fin k₀.1} (hxj : x j ≠ .empty) (θx θC : ℝ)
    (hother : ∀ l : Fin n, l ≠ k₀ → Θ' l = Θ l)
    (hx : ∀ b ∈ consistentBitstrings x, Θ k₀ b = θx)
    (hzero : ∀ b ∈ consistentBitstrings (x.flipAt j), Θ k₀ b = 0)
    (hmerged : ∀ b ∈ consistentBitstrings (x.strip j), Θ' k₀ b = θC)
    (hout : ∀ b ∉ consistentBitstrings (x.strip j), Θ' k₀ b = Θ k₀ b) :
    (inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false))
      ((groverRudolphCircuit Θ).run (fun _ ↦ false))).re =
      1 - ((1 - Real.cos ((θx - θC) / 2)) * patternProb Θ k₀ x +
        (1 - Real.cos (θC / 2)) * patternProb Θ k₀ (x.flipAt j)) := by
  have hnb : x.IsNeighbor (x.flipAt j) j := ControlPattern.isNeighbor_iff.mpr ⟨hxj, rfl⟩
  have h := single_merge_overlap_neighbor k₀ Θ Θ' hnb θx 0 θC hother hx hzero hmerged hout
  have hneg : (0 - θC) / 2 = -(θC / 2) := by ring
  simpa only [hneg, Real.cos_neg] using h

/-! ### Active clusters, cluster loss, estimator updates, and optimal merged angle -/

/-- An active cluster in layer `layer : Fin n`, recording the set `prefixes` of baseline control
patterns absorbed into a single active gate with merged angle `angle` (`main.tex:578-591, 644`). -/
@[ext]
structure ActiveCluster (n : ℕ) where
  /-- The circuit layer `k ∈ {0, …, n - 1}` on which the active gate acts. -/
  layer : Fin n
  /-- The baseline concrete prefixes `x ∈ {0, 1}^k` absorbed into this active gate. -/
  prefixes : Finset (Fin layer.1 → Bool)
  /-- The current rotation angle `θ_C` assigned to the active gate. -/
  angle : ℝ

/-- Membership of a concrete prefix `(k, x)` in an active cluster `C`. -/
def ActiveCluster.Contains {n : ℕ} (C : ActiveCluster n) (k : Fin n) (x : Fin k.1 → Bool) : Prop :=
  ∃ h : k = C.layer, (h ▸ x) ∈ C.prefixes

theorem ActiveCluster.contains_self {n : ℕ} (C : ActiveCluster n) (x : Fin C.layer.1 → Bool) :
    C.Contains C.layer x ↔ x ∈ C.prefixes := by
  constructor
  · rintro ⟨_, hx⟩; exact hx
  · intro hx; exact ⟨rfl, hx⟩

theorem ActiveCluster.layer_eq_of_contains {n : ℕ} {C : ActiveCluster n} {k : Fin n}
    {x : Fin k.1 → Bool} (h : C.Contains k x) : C.layer = k :=
  h.1.symm

instance ActiveCluster.decidableContains {n : ℕ} (C : ActiveCluster n) (k : Fin n)
    (x : Fin k.1 → Bool) : Decidable (C.Contains k x) := by
  by_cases h : k = C.layer
  · subst h
    exact decidable_of_iff (x ∈ C.prefixes) (C.contains_self x).symm
  · exact isFalse fun hc ↦ h (ActiveCluster.layer_eq_of_contains hc).symm

/-- Overlap loss `L_C = ∑_{x ∈ C} (1 - cos((θ_x - θ_C) / 2)) P_x` associated with an active
cluster `C` using baseline probabilities `P_x = P_x^{(0)}` (`eq:cluster_loss`,
`main.tex:646-654`). -/
noncomputable def clusterLoss {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n) : ℝ :=
  ∑ x ∈ C.prefixes,
    (1 - Real.cos ((baselineAngle ψ C.layer x - C.angle) / 2)) *
      prefixProb ψ C.layer.1 C.layer.2.le x

theorem clusterLoss_nonneg {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n) :
    0 ≤ clusterLoss ψ C := by
  unfold clusterLoss
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ (prefixProb_nonneg ψ _ _ _)
  linarith [Real.cos_le_one ((baselineAngle ψ C.layer x - C.angle) / 2)]

theorem clusterLoss_eq_sum {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n) :
    clusterLoss ψ C =
      ∑ x ∈ C.prefixes,
        (1 - Real.cos ((baselineAngle ψ C.layer x - C.angle) / 2)) *
          prefixProb ψ C.layer.1 C.layer.2.le x := by
  rfl

theorem clusterLoss_singleton {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (x : Fin k.1 → Bool) (θ : ℝ) :
    clusterLoss ψ ⟨k, {x}, θ⟩ =
      (1 - Real.cos ((baselineAngle ψ k x - θ) / 2)) * prefixProb ψ k.1 k.2.le x := by
  rw [clusterLoss_eq_sum, Finset.sum_singleton]

/-- Repeated-merge overlap estimator `F_est = 1 - ∑_{C ∈ C_act} L_C` (`main.tex:656-659`). -/
noncomputable def overlapEstimator {n : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (clusters : Finset (ActiveCluster n)) : ℝ :=
  1 - ∑ C ∈ clusters, clusterLoss ψ C

theorem overlapEstimator_empty {n : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    overlapEstimator ψ ∅ = 1 := by
  unfold overlapEstimator
  simp

theorem overlapEstimator_cons {n : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (clusters : Finset (ActiveCluster n)) (C : ActiveCluster n) (hC : C ∉ clusters) :
    overlapEstimator ψ (clusters.cons C hC) =
      overlapEstimator ψ clusters - clusterLoss ψ C := by
  unfold overlapEstimator
  rw [Finset.sum_cons]
  ring

theorem overlapEstimator_singleton {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n) :
    overlapEstimator ψ {C} = 1 - clusterLoss ψ C := by
  unfold overlapEstimator
  rw [Finset.sum_singleton]

/-- **Estimator update for merging two active clusters** (`main.tex:660-665`):
replacing distinct clusters `A, B` by `C` alongside the remaining active clusters `rest` updates
`F'_est = F_est + L_A + L_B - L_C`. -/
theorem overlapEstimator_merge {n : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (rest : Finset (ActiveCluster n)) {A B C : ActiveCluster n}
    (hA : A ∉ rest) (hB : B ∉ rest) (hAB : A ≠ B) (hC : C ∉ rest) :
    overlapEstimator ψ (rest.cons C hC) =
      overlapEstimator ψ ((rest.cons B hB).cons A (by simp [hAB, hA])) +
        clusterLoss ψ A + clusterLoss ψ B - clusterLoss ψ C := by
  unfold overlapEstimator
  rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
  ring

/-- **Estimator update for control stripping** (`main.tex:666-671`):
replacing a single active cluster `A` by `C` alongside the remaining active clusters `rest`
updates `F'_est = F_est + L_A - L_C`. -/
theorem overlapEstimator_strip {n : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (rest : Finset (ActiveCluster n)) {A C : ActiveCluster n}
    (hA : A ∉ rest) (hC : C ∉ rest) :
    overlapEstimator ψ (rest.cons C hC) =
      overlapEstimator ψ (rest.cons A hA) + clusterLoss ψ A - clusterLoss ψ C := by
  unfold overlapEstimator
  rw [Finset.sum_cons, Finset.sum_cons]
  ring

/-- **Phase-combination trigonometric identity** (`main.tex:690`):
`A cos α + B sin α = √(A² + B²) cos(α - arg(A + i B))`. -/
theorem trig_linear_comb_eq_sqrt_cos_sub_arg (A B α : ℝ) :
    A * Real.cos α + B * Real.sin α =
      Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (α - Complex.arg (⟨A, B⟩ : ℂ)) := by
  let z : ℂ := ⟨A, B⟩
  have hnorm : ‖z‖ = Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, sq]
  by_cases hz : z = 0
  · have hA : A = 0 := congrArg Complex.re hz
    have hB : B = 0 := congrArg Complex.im hz
    simp [hA, hB]
  · have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hre : z.re = A := rfl
    have him : z.im = B := rfl
    change A * Real.cos α + B * Real.sin α =
      Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (α - Complex.arg z)
    rw [Real.cos_sub, Complex.cos_arg hz, Complex.sin_arg, ← hnorm, hre, him]
    field_simp [hnorm_ne]

/-- Cosine weight sum `X_C = ∑_{x ∈ C} P_x cos(θ_x / 2)` (`main.tex:679`). -/
noncomputable def clusterX {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (S : Finset (Fin k.1 → Bool)) : ℝ :=
  ∑ x ∈ S, prefixProb ψ k.1 k.2.le x * Real.cos (baselineAngle ψ k x / 2)

/-- Sine weight sum `Y_C = ∑_{x ∈ C} P_x sin(θ_x / 2)` (`main.tex:680`). -/
noncomputable def clusterY {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (S : Finset (Fin k.1 → Bool)) : ℝ :=
  ∑ x ∈ S, prefixProb ψ k.1 k.2.le x * Real.sin (baselineAngle ψ k x / 2)

/-- **Optimal merged angle** (`eq:theta_C`, `main.tex:683-687`):
`θ_C = 2 arg(X_C + i Y_C)`. -/
noncomputable def optimalClusterAngle {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (S : Finset (Fin k.1 → Bool)) : ℝ :=
  2 * Complex.arg (⟨clusterX ψ k S, clusterY ψ k S⟩ : ℂ)

theorem weighted_cos_eq_sqrt_cos_sub {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (S : Finset (Fin k.1 → Bool)) (θ : ℝ) :
    ∑ x ∈ S, prefixProb ψ k.1 k.2.le x * Real.cos ((baselineAngle ψ k x - θ) / 2) =
      Real.sqrt (clusterX ψ k S ^ 2 + clusterY ψ k S ^ 2) *
        Real.cos (θ / 2 - Complex.arg (⟨clusterX ψ k S, clusterY ψ k S⟩ : ℂ)) := by
  have hsum :
      ∑ x ∈ S, prefixProb ψ k.1 k.2.le x * Real.cos ((baselineAngle ψ k x - θ) / 2) =
        clusterX ψ k S * Real.cos (θ / 2) + clusterY ψ k S * Real.sin (θ / 2) := by
    unfold clusterX clusterY
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdiff : (baselineAngle ψ k x - θ) / 2 = baselineAngle ψ k x / 2 - θ / 2 := by ring
    rw [hdiff, Real.cos_sub]
    ring
  rw [hsum, trig_linear_comb_eq_sqrt_cos_sub_arg]

/-- `optimalClusterAngle` attains the exact maximum `√(X_C² + Y_C²)` of the weighted cosine
objective `∑_{x ∈ C} P_x cos((θ_x - θ) / 2)` (`main.tex:673-687`). -/
theorem optimalClusterAngle_maximizes_weighted_cos {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (S : Finset (Fin k.1 → Bool)) (θ : ℝ) :
    ∑ x ∈ S, prefixProb ψ k.1 k.2.le x * Real.cos ((baselineAngle ψ k x - θ) / 2) ≤
      ∑ x ∈ S, prefixProb ψ k.1 k.2.le x *
        Real.cos ((baselineAngle ψ k x - optimalClusterAngle ψ k S) / 2) := by
  rw [weighted_cos_eq_sqrt_cos_sub, weighted_cos_eq_sqrt_cos_sub]
  have hopt : optimalClusterAngle ψ k S / 2 -
      Complex.arg (⟨clusterX ψ k S, clusterY ψ k S⟩ : ℂ) = 0 := by
    unfold optimalClusterAngle; ring
  rw [hopt, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)

/-- **Optimality of `θ_C = 2 arg(X_C + i Y_C)`** (`eq:theta_C`, `main.tex:673-687`):
for any cluster `(k, S)` and any angle `θ ∈ ℝ`, `L_C(θ_C) ≤ L_C(θ)`. -/
theorem optimalClusterAngle_minimizes_clusterLoss {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (S : Finset (Fin k.1 → Bool)) (θ : ℝ) :
    clusterLoss ψ ⟨k, S, optimalClusterAngle ψ k S⟩ ≤ clusterLoss ψ ⟨k, S, θ⟩ := by
  have hexpand : ∀ φ : ℝ,
      clusterLoss ψ ⟨k, S, φ⟩ =
        (∑ x ∈ S, prefixProb ψ k.1 k.2.le x) -
          ∑ x ∈ S, prefixProb ψ k.1 k.2.le x * Real.cos ((baselineAngle ψ k x - φ) / 2) := by
    intro φ
    unfold clusterLoss
    dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hexpand, hexpand]
  linarith [optimalClusterAngle_maximizes_weighted_cos ψ k S θ]

/-- Since baseline Grover--Rudolph angles lie in `[0, π]`, `X_C ≥ 0` and `Y_C ≥ 0`, so the
optimal merged angle `θ_C = 2 arg(X_C + i Y_C)` also lies in `[0, π]`. -/
theorem optimalClusterAngle_mem_Icc {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n)
    (S : Finset (Fin k.1 → Bool)) :
    optimalClusterAngle ψ k S ∈ Set.Icc 0 π := by
  have hX : 0 ≤ clusterX ψ k S := by
    unfold clusterX
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (prefixProb_nonneg ψ _ _ _) ?_
    have hb := baselineAngle_mem_Icc ψ k x
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hb.1], by linarith [hb.2]⟩
  have hY : 0 ≤ clusterY ψ k S := by
    unfold clusterY
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (prefixProb_nonneg ψ _ _ _) ?_
    have hb := baselineAngle_mem_Icc ψ k x
    exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hb.1], by linarith [hb.2, Real.pi_pos]⟩
  let z : ℂ := ⟨clusterX ψ k S, clusterY ψ k S⟩
  have harg_nn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hY
  have harg_le : Complex.arg z ≤ π / 2 := by
    by_cases hz : z = 0
    · rw [hz, Complex.arg_zero]; positivity
    · by_contra hgt
      push Not at hgt
      have hcos_neg : Real.cos (Complex.arg z) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt
          (lt_of_le_of_lt (Complex.arg_mem_Ioc z).2 (by linarith [Real.pi_pos]))
      rw [Complex.cos_arg hz] at hcos_neg
      have hre_nn : 0 ≤ z.re / ‖z‖ := div_nonneg hX (norm_nonneg z)
      linarith
  unfold optimalClusterAngle
  constructor <;> linarith

/-! ### Valid active cluster families and Proposition 2 (Exactness within one layer) -/

/-- Well-formedness of a finite family of active clusters `clusters` with respect to baseline
state `ψ` and final active angle table `Θ'`:
1. Clusters on the same layer have pairwise disjoint prefix sets;
2. Every prefix `x ∈ C` receives the active cluster's angle `Θ'_{C.layer}(x) = C.angle`;
3. Every supported prefix whose angle changed (`Θ'_k(x) ≠ θ_k(x)`) belongs to an active cluster. -/
structure ValidActiveClusters {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (Θ' : AngleTable n)
    (clusters : Finset (ActiveCluster n)) : Prop where
  /-- Distinct clusters do not share any prefix on the same layer. -/
  disjoint : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, C₁ ≠ C₂ →
    ∀ (k : Fin n) (x : Fin k.1 → Bool), C₁.Contains k x → ¬C₂.Contains k x
  /-- Every prefix in an active cluster carries that cluster's active angle in `Θ'`. -/
  consistent : ∀ C ∈ clusters, ∀ x ∈ C.prefixes, Θ' C.layer x = C.angle
  /-- Every supported prefix whose angle changed from the baseline belongs to an active cluster. -/
  covers : ∀ (k : Fin n) (x : Fin k.1 → Bool),
    x ∈ supportPrefixes ψ k.1 k.2.le → Θ' k x ≠ baselineAngle ψ k x →
      ∃ C ∈ clusters, C.Contains k x

/-- Before any merges, the empty cluster family is valid for the baseline Grover--Rudolph angles. -/
theorem validActiveClusters_empty {n : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    ValidActiveClusters ψ (baselineAngle ψ) ∅ where
  disjoint := by intro C₁ h₁; exact absurd h₁ (Finset.notMem_empty C₁)
  consistent := by intro C hC; exact absurd hC (Finset.notMem_empty C)
  covers := by intro _ _ _ hne; exact absurd rfl hne

/-- Any single active cluster `C` modifying the baseline angle table on `C.prefixes` in layer
`C.layer` forms a valid active-cluster family `{C}`. -/
theorem validActiveClusters_singleton {n : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (C : ActiveCluster n) (Θ' : AngleTable n)
    (hother : ∀ j : Fin n, j ≠ C.layer → Θ' j = baselineAngle ψ j)
    (hin : ∀ x ∈ C.prefixes, Θ' C.layer x = C.angle)
    (hout : ∀ x ∉ C.prefixes, Θ' C.layer x = baselineAngle ψ C.layer x) :
    ValidActiveClusters ψ Θ' {C} where
  disjoint := by
    intro C₁ h₁ C₂ h₂ hne
    rw [Finset.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  consistent := by
    intro A hA x hx
    rw [Finset.mem_singleton] at hA
    subst hA
    exact hin x hx
  covers := by
    intro k x _ hchg
    by_cases hk : k = C.layer
    · subst hk
      by_cases hx : x ∈ C.prefixes
      · exact ⟨C, Finset.mem_singleton_self C, ⟨rfl, hx⟩⟩
      · exact absurd (hout x hx) hchg
    · exact absurd (congrFun (hother k hk) x) hchg

/-- **Proposition 2 (Exactness within one layer)** (`main.tex:693-702`):
if all merges are performed within a single layer `k₀`, then the repeated-merge estimator equals
the exact overlap `F_est = ⟨ψ̃ | ψ⟩`. -/
theorem overlapEstimator_exact_single_layer {n : ℕ} (k₀ : Fin n)
    {ψ : (Fin n → Bool) → ℝ} (hψ : ∀ b, 0 ≤ ψ b) (hnorm : ∑ b, ψ b ^ 2 = 1)
    (Θ' : AngleTable n) (clusters : Finset (ActiveCluster n))
    (hsingle : ∀ j : Fin n, j ≠ k₀ → Θ' j = baselineAngle ψ j)
    (hvalid : ValidActiveClusters ψ Θ' clusters) :
    overlapEstimator ψ clusters =
      (inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false)) (realState ψ)).re := by
  classical
  rw [← groverRudolph_prepares_state hψ hnorm,
    singleLayer_overlap_complex k₀ (baselineAngle ψ) Θ' hsingle, Complex.ofReal_re]
  unfold overlapEstimator
  congr 1
  have hprob : ∀ b : Fin k₀.1 → Bool,
      preparedAmp (baselineAngle ψ) k₀.1 k₀.2.le b ^ 2 = prefixProb ψ k₀.1 k₀.2.le b := by
    intro b
    rw [prefixProb_eq_sq_coarseAmp, preparedAmp_baselineAngle hnorm k₀.1 k₀.2.le b]
  simp_rw [hprob]
  let clustersK0 : Finset (ActiveCluster n) := clusters.filter (fun C ↦ C.layer = k₀)
  have hsum_filter :
      ∑ C ∈ clusters, clusterLoss ψ C = ∑ C ∈ clustersK0, clusterLoss ψ C := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun C : ActiveCluster n ↦ C.layer = k₀) clusters)]
    intro C hC hnot
    have hne : C.layer ≠ k₀ := by simpa [clustersK0, hC] using hnot
    unfold clusterLoss
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hθ : C.angle = baselineAngle ψ C.layer x := by
      rw [← hvalid.consistent C hC x hx, hsingle C.layer hne]
    rw [hθ, sub_self, zero_div, Real.cos_zero, sub_self, zero_mul]
  rw [hsum_filter]
  let f : (Fin k₀.1 → Bool) → ℝ :=
    fun b ↦ (1 - Real.cos ((baselineAngle ψ k₀ b - Θ' k₀ b) / 2)) * prefixProb ψ k₀.1 k₀.2.le b
  have hC_eq : ∀ C ∈ clustersK0,
      clusterLoss ψ C = ∑ b ∈ Finset.univ.filter (fun b ↦ C.Contains k₀ b), f b := by
    intro C hC
    have hmem : C ∈ clusters := (Finset.mem_filter.mp hC).1
    have hlay : C.layer = k₀ := (Finset.mem_filter.mp hC).2
    rcases C with ⟨lay, prefs, ang⟩
    dsimp only at hlay
    subst hlay
    unfold clusterLoss
    dsimp only
    have hfilt : Finset.univ.filter (fun b : Fin lay.1 → Bool ↦
        (ActiveCluster.mk lay prefs ang).Contains lay b) = prefs := by
      ext b
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact ActiveCluster.contains_self ⟨lay, prefs, ang⟩ b
    rw [hfilt]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hθ := hvalid.consistent ⟨lay, prefs, ang⟩ hmem b hb
    dsimp only [f] at hθ ⊢
    rw [hθ]
  rw [Finset.sum_congr rfl hC_eq]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbnot ↦ ?_
    by_cases hsupp : b ∈ supportPrefixes ψ k₀.1 k₀.2.le
    · by_cases hchg : Θ' k₀ b = baselineAngle ψ k₀ b
      · simp [f, hchg]
      · exfalso
        obtain ⟨C, hC, hCb⟩ := hvalid.covers k₀ b hsupp hchg
        have hlay : C.layer = k₀ := ActiveCluster.layer_eq_of_contains hCb
        apply hbnot
        exact Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_filter.mpr ⟨hC, hlay⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hCb⟩⟩
    · have h0 : coarseAmp ψ k₀.1 k₀.2.le b = 0 := by
        simpa [mem_supportPrefixes] using hsupp
      simp [f, prefixProb_eq_sq_coarseAmp, h0]
  · intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint (Finset.univ.filter fun b ↦ C₁.Contains k₀ b)
      (Finset.univ.filter fun b ↦ C₂.Contains k₀ b)
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    exact hvalid.disjoint C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hne
      k₀ b (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2

/-- Square-root fidelity corollary of Proposition 2 when the active angles at layer `k₀` remain in
`[0, π]` (for instance, when chosen via `optimalClusterAngle`). -/
theorem rootFidelity_eq_overlapEstimator_single_layer {n : ℕ} (k₀ : Fin n)
    {ψ : (Fin n → Bool) → ℝ} (hψ : ∀ b, 0 ≤ ψ b) (hnorm : ∑ b, ψ b ^ 2 = 1)
    (Θ' : AngleTable n) (clusters : Finset (ActiveCluster n))
    (hsingle : ∀ j : Fin n, j ≠ k₀ → Θ' j = baselineAngle ψ j)
    (hvalid : ValidActiveClusters ψ Θ' clusters)
    (hΘ'_Icc : ∀ s : Fin k₀.1 → Bool, Θ' k₀ s ∈ Set.Icc 0 π) :
    Cslib.Quantum.rootFidelity
      (Cslib.Quantum.pureState ((groverRudolphCircuit Θ').run (fun _ ↦ false)))
      (Cslib.Quantum.pureState (realState ψ)) =
      overlapEstimator ψ clusters := by
  have hall_Icc : ∀ (j : Fin n) (s : Fin j.1 → Bool), Θ' j s ∈ Set.Icc 0 π := by
    intro j s
    by_cases hjk : j = k₀
    · subst hjk; exact hΘ'_Icc s
    · rw [hsingle j hjk]; exact baselineAngle_mem_Icc ψ j s
  rw [groverRudolphCircuit_run_zero,
    rootFidelity_realState_eq_overlap (preparedAmp_nonneg le_rfl hall_Icc) hψ
      (sum_preparedAmp_sq Θ' n le_rfl) hnorm,
    ← groverRudolphCircuit_run_zero,
    ← overlapEstimator_exact_single_layer k₀ hψ hnorm Θ' clusters hsingle hvalid]

/-! ### Amplification factors and Theorem 1 (`thm:rigorous_bound`, Lower bound) -/

/-- Amplification factor `R_x^{(k)} = ∏_{l=1}^k g(θ̃_{x_{<l}}, x_l) / g(θ_{x_{<l}}, x_l)` at the
entrance of layer `k` (`main.tex:709-718`). -/
noncomputable def amplificationFactor {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (Θ' : AngleTable n)
    (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool) : ℝ :=
  ∏ l : Fin k,
    branchFactor (Θ' ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩ (prefixBits x l.1 l.2.le)) (x l) /
      branchFactor (baselineAngle ψ ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩ (prefixBits x l.1 l.2.le))
        (x l)

theorem amplificationFactor_eq_div {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hnorm : ∑ b, ψ b ^ 2 = 1)
    (Θ' : AngleTable n) (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool) :
    amplificationFactor ψ Θ' k hk x =
      preparedAmp Θ' k hk x / coarseAmp ψ k hk x := by
  unfold amplificationFactor
  rw [Finset.prod_div_distrib, ← preparedAmp_eq_prod Θ' k hk x,
    ← preparedAmp_eq_prod (baselineAngle ψ) k hk x, preparedAmp_baselineAngle hnorm k hk x]

theorem prefixProb_mul_amplificationFactor {n : ℕ} {ψ : (Fin n → Bool) → ℝ}
    (hnorm : ∑ b, ψ b ^ 2 = 1) (Θ' : AngleTable n) (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool) :
    prefixProb ψ k hk x * amplificationFactor ψ Θ' k hk x =
      coarseAmp ψ k hk x * preparedAmp Θ' k hk x := by
  rw [amplificationFactor_eq_div hnorm, prefixProb_eq_sq_coarseAmp]
  by_cases h0 : coarseAmp ψ k hk x = 0
  · simp [h0]
  · field_simp [h0]

theorem amplificationFactor_zero {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (Θ' : AngleTable n)
    (s : Fin 0 → Bool) : amplificationFactor ψ Θ' 0 (Nat.zero_le n) s = 1 := by
  simp [amplificationFactor]

theorem amplificationFactor_nonneg {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hnorm : ∑ b, ψ b ^ 2 = 1)
    {Θ' : AngleTable n} (hΘ' : ∀ (j : Fin n) (s : Fin j.1 → Bool), Θ' j s ∈ Set.Icc 0 π)
    (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool) :
    0 ≤ amplificationFactor ψ Θ' k hk x := by
  rw [amplificationFactor_eq_div hnorm]
  exact div_nonneg (preparedAmp_nonneg hk hΘ' x) (coarseAmp_nonneg ψ k hk x)

/-- Cluster amplification bound `R_C = max_{x ∈ C ∩ S_k} R_x^{(k)}` over supported prefixes of `C`
(defaulting to `0` if `C ∩ S_k = ∅`, where `L_C = 0`; `main.tex:726-729, 910-912`). -/
noncomputable def clusterAmplification {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (Θ' : AngleTable n)
    (C : ActiveCluster n) : ℝ := by
  classical
  let supp := C.prefixes.filter (fun x ↦ x ∈ supportPrefixes ψ C.layer.1 C.layer.2.le)
  exact if h : supp.Nonempty then
    supp.sup' h (amplificationFactor ψ Θ' C.layer.1 C.layer.2.le)
  else 0

theorem amplificationFactor_le_clusterAmplification {n : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (Θ' : AngleTable n) (C : ActiveCluster n) {x : Fin C.layer.1 → Bool}
    (hx : x ∈ C.prefixes) (hsupp : x ∈ supportPrefixes ψ C.layer.1 C.layer.2.le) :
    amplificationFactor ψ Θ' C.layer.1 C.layer.2.le x ≤ clusterAmplification ψ Θ' C := by
  classical
  unfold clusterAmplification
  let supp := C.prefixes.filter (fun y ↦ y ∈ supportPrefixes ψ C.layer.1 C.layer.2.le)
  have hxmem : x ∈ supp := Finset.mem_filter.mpr ⟨hx, hsupp⟩
  have hne : supp.Nonempty := ⟨x, hxmem⟩
  simp only [supp, hne, ↓reduceDIte]
  exact Finset.le_sup' (amplificationFactor ψ Θ' C.layer.1 C.layer.2.le) hxmem

/-- Whenever all active angles lie in `[0, π]` (so `R_x^{(k)} ≥ 0` on supported prefixes and `0`
off `S_k`) and `C` meets the support `S_k`, `clusterAmplification` coincides verbatim with
`max_{x ∈ C} R_x^{(k)}` (`main.tex:728`). -/
theorem clusterAmplification_eq_sup'_of_nonneg {n : ℕ} {ψ : (Fin n → Bool) → ℝ}
    (hnorm : ∑ b, ψ b ^ 2 = 1) {Θ' : AngleTable n}
    (hΘ' : ∀ (j : Fin n) (s : Fin j.1 → Bool), Θ' j s ∈ Set.Icc 0 π)
    (C : ActiveCluster n)
    (hC_supp : (C.prefixes.filter (fun x ↦ x ∈ supportPrefixes ψ C.layer.1 C.layer.2.le)).Nonempty)
    (hC : C.prefixes.Nonempty) :
    clusterAmplification ψ Θ' C =
      C.prefixes.sup' hC (amplificationFactor ψ Θ' C.layer.1 C.layer.2.le) := by
  classical
  unfold clusterAmplification
  simp only [hC_supp, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le hC_supp _ fun x hx ↦ ?_
    exact Finset.le_sup' (amplificationFactor ψ Θ' C.layer.1 C.layer.2.le)
      (Finset.mem_filter.mp hx).1
  · refine Finset.sup'_le hC _ fun x hx ↦ ?_
    by_cases hs : x ∈ supportPrefixes ψ C.layer.1 C.layer.2.le
    · exact Finset.le_sup' (amplificationFactor ψ Θ' C.layer.1 C.layer.2.le)
        (Finset.mem_filter.mpr ⟨hx, hs⟩)
    · have h0 : coarseAmp ψ C.layer.1 C.layer.2.le x = 0 := by
        simpa [mem_supportPrefixes] using hs
      have hamp0 : amplificationFactor ψ Θ' C.layer.1 C.layer.2.le x = 0 := by
        rw [amplificationFactor_eq_div hnorm, h0, div_zero]
      rw [hamp0]
      obtain ⟨y, hy⟩ := hC_supp
      exact le_trans (amplificationFactor_nonneg hnorm hΘ' C.layer.1 C.layer.2.le y)
        (Finset.le_sup' (amplificationFactor ψ Θ' C.layer.1 C.layer.2.le) hy)

/-- Subtree overlap contribution `H_x = ∑_{b ∈ {0, 1}^{n - k}} ψ_{xb} ψ̃_{xb}` rooted at prefix
`x ∈ {0, 1}^k` (`main.tex:744`). -/
noncomputable def subtreeOverlap {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (Θ' : AngleTable n)
    (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool) : ℝ :=
  ∑ b : Fin (n - k) → Bool, ψ (extendBits hk x b) * preparedAmp Θ' n le_rfl (extendBits hk x b)

/-- Subtree contribution `L_C(x)` to `clusterLoss ψ C` coming from source prefixes `y ∈ C` that
extend `x ∈ {0, 1}^k` (`main.tex:757`). -/
noncomputable def subtreeClusterLoss {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n)
    (k : ℕ) (x : Fin k → Bool) : ℝ :=
  if h : k ≤ C.layer.1 then
    ∑ y ∈ C.prefixes.filter (fun y ↦ prefixBits y k h = x),
      (1 - Real.cos ((baselineAngle ψ C.layer y - C.angle) / 2)) *
        prefixProb ψ C.layer.1 C.layer.2.le y
  else 0

private theorem subtreeClusterLoss_zero {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n)
    (x : Fin 0 → Bool) : subtreeClusterLoss ψ C 0 x = clusterLoss ψ C := by
  unfold subtreeClusterLoss clusterLoss
  simp only [Nat.zero_le, ↓reduceDIte]
  have hfilt : C.prefixes.filter (fun y ↦ prefixBits y 0 (Nat.zero_le _) = x) = C.prefixes := by
    ext y
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    funext i
    exact Fin.elim0 i
  rw [hfilt]

private theorem subtreeClusterLoss_full {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n)
    (x : Fin n → Bool) : subtreeClusterLoss ψ C n x = 0 := by
  unfold subtreeClusterLoss
  have hnot : ¬n ≤ C.layer.1 := not_le_of_gt C.layer.2
  simp only [hnot, ↓reduceDIte]

private theorem subtreeClusterLoss_split {n k : ℕ} (hk : k + 1 ≤ n)
    (ψ : (Fin n → Bool) → ℝ) (C : ActiveCluster n) (x : Fin k → Bool) :
    subtreeClusterLoss ψ C k x =
      subtreeClusterLoss ψ C (k + 1) (Fin.snoc x false) +
      subtreeClusterLoss ψ C (k + 1) (Fin.snoc x true) +
      if C.Contains ⟨k, hk⟩ x then
        (1 - Real.cos ((baselineAngle ψ ⟨k, hk⟩ x - C.angle) / 2)) *
          prefixProb ψ k (Nat.le_of_succ_le hk) x
      else 0 := by
  classical
  by_cases hlt : k + 1 ≤ C.layer.1
  · have hle : k ≤ C.layer.1 := Nat.le_of_succ_le hlt
    have hnot : ¬C.Contains ⟨k, hk⟩ x := by
      intro hcont
      have hlay := ActiveCluster.layer_eq_of_contains hcont
      have : C.layer.1 = k := congrArg Fin.val hlay
      omega
    simp only [subtreeClusterLoss, hle, hlt, hnot, ↓reduceDIte, ↓reduceIte, add_zero]
    let S0 := C.prefixes.filter (fun y ↦ prefixBits y (k + 1) hlt = Fin.snoc x false)
    let S1 := C.prefixes.filter (fun y ↦ prefixBits y (k + 1) hlt = Fin.snoc x true)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro y hy0 hy1
      have h0 := (Finset.mem_filter.mp hy0).2
      have h1 := (Finset.mem_filter.mp hy1).2
      have hval := congrFun (h0.symm.trans h1) (Fin.last k)
      simp only [Fin.snoc_last] at hval
      cases hval
    have hunion :
        C.prefixes.filter (fun y ↦ prefixBits y k hle = x) = S0 ∪ S1 := by
      ext y
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hpx⟩
        cases hyk : y ⟨k, hlt⟩
        · left
          refine ⟨hy, funext fun i ↦ ?_⟩
          by_cases hi : i.1 < k
          · have hpi := congrFun hpx ⟨i.1, hi⟩
            rw [prefixBits_apply] at hpi ⊢
            simp only [Fin.snoc, hi, ↓reduceDIte, cast_eq]
            exact hpi
          · have hik : i = Fin.last k := by
              apply Fin.ext; rw [Fin.val_last]; omega
            subst hik
            rw [prefixBits_apply]
            simpa only [Fin.snoc_last, Fin.val_last] using hyk
        · right
          refine ⟨hy, funext fun i ↦ ?_⟩
          by_cases hi : i.1 < k
          · have hpi := congrFun hpx ⟨i.1, hi⟩
            rw [prefixBits_apply] at hpi ⊢
            simp only [Fin.snoc, hi, ↓reduceDIte, cast_eq]
            exact hpi
          · have hik : i = Fin.last k := by
              apply Fin.ext; rw [Fin.val_last]; omega
            subst hik
            rw [prefixBits_apply]
            simpa only [Fin.snoc_last, Fin.val_last] using hyk
      · rintro (⟨hy, h0⟩ | ⟨hy, h1⟩)
        · refine ⟨hy, ?_⟩
          rw [← prefixBits_prefixBits y hlt (Nat.le_succ k), h0, prefixBits_snoc]
        · refine ⟨hy, ?_⟩
          rw [← prefixBits_prefixBits y hlt (Nat.le_succ k), h1, prefixBits_snoc]
    rw [hunion, Finset.sum_union hdisj]
  · by_cases heq : C.layer.1 = k
    · have hlay : C.layer = ⟨k, hk⟩ := Fin.ext heq
      rcases C with ⟨lay, prefs, ang⟩
      dsimp only at hlay hlt
      subst hlay
      simp only [subtreeClusterLoss, le_rfl, hlt, ↓reduceDIte, zero_add]
      have hcont_iff :
          (ActiveCluster.mk ⟨k, hk⟩ prefs ang).Contains ⟨k, hk⟩ x ↔ x ∈ prefs :=
        ActiveCluster.contains_self ⟨⟨k, hk⟩, prefs, ang⟩ x
      rw [if_congr hcont_iff rfl rfl]
      have hfilt :
          prefs.filter (fun y ↦ prefixBits y k le_rfl = x) =
            if x ∈ prefs then {x} else ∅ := by
        ext y
        by_cases hx : x ∈ prefs
        · simp only [Finset.mem_filter, prefixBits_refl, hx, ↓reduceIte, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩
        · simp only [Finset.mem_filter, prefixBits_refl, hx, ↓reduceIte, Finset.notMem_empty,
            iff_false, not_and]
          intro hy hxy
          exact hx (hxy ▸ hy)
      rw [hfilt]
      by_cases hx : x ∈ prefs <;> simp [hx]
    · have hnotle : ¬k ≤ C.layer.1 := by omega
      have hnot : ¬C.Contains ⟨k, hk⟩ x := by
        intro hcont
        exact heq (congrArg Fin.val (ActiveCluster.layer_eq_of_contains hcont))
      simp only [subtreeClusterLoss, hnotle, hlt, hnot, ↓reduceDIte, ↓reduceIte, add_zero]

/-- **Backward-induction subtree inequality** (`eq:Hx_claim`, `main.tex:750-828`):
for every depth `k ≤ n` and prefix `x ∈ {0, 1}^k`,
`H_x ≥ P_x^{(k)} R_x^{(k)} - ∑_{C ∈ C_act} R_C L_C(x)`. -/
theorem subtreeOverlap_ge {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hψ : ∀ b, 0 ≤ ψ b)
    (hnorm : ∑ b, ψ b ^ 2 = 1) (Θ' : AngleTable n) (clusters : Finset (ActiveCluster n))
    (hvalid : ValidActiveClusters ψ Θ' clusters) :
    ∀ (d : ℕ) (k : ℕ) (hk : k ≤ n) (_hd : n - k = d) (x : Fin k → Bool),
      subtreeOverlap ψ Θ' k hk x ≥
        prefixProb ψ k hk x * amplificationFactor ψ Θ' k hk x -
          ∑ C ∈ clusters, clusterAmplification ψ Θ' C * subtreeClusterLoss ψ C k x := by
  classical
  intro d
  induction d with
  | zero =>
    intro k hk hd x
    have hkn : k = n := by omega
    subst hkn
    unfold subtreeOverlap
    rw [sum_extendBits_refl x (fun b ↦ ψ b * preparedAmp Θ' k le_rfl b),
      prefixProb_mul_amplificationFactor hnorm, coarseAmp_full hψ]
    have hloss0 :
        ∑ C ∈ clusters, clusterAmplification ψ Θ' C * subtreeClusterLoss ψ C k x = 0 :=
      Finset.sum_eq_zero fun C _ ↦ by rw [subtreeClusterLoss_full, mul_zero]
    rw [hloss0, sub_zero]
  | succ d ih =>
    intro k hk hd x
    have hks : k + 1 ≤ n := by omega
    have hsplit : subtreeOverlap ψ Θ' k hk x =
        subtreeOverlap ψ Θ' (k + 1) hks (Fin.snoc x false) +
          subtreeOverlap ψ Θ' (k + 1) hks (Fin.snoc x true) := by
      unfold subtreeOverlap
      exact sum_suffix_eq_add hks x fun b ↦ ψ b * preparedAmp Θ' n le_rfl b
    have h0 := ih (k + 1) hks (by omega) (Fin.snoc x false)
    have h1 := ih (k + 1) hks (by omega) (Fin.snoc x true)
    have hchild0 :
        prefixProb ψ (k + 1) hks (Fin.snoc x false) *
            amplificationFactor ψ Θ' (k + 1) hks (Fin.snoc x false) =
          coarseAmp ψ k hk x * preparedAmp Θ' k hk x *
            (Real.cos (baselineAngle ψ ⟨k, hks⟩ x / 2) * Real.cos (Θ' ⟨k, hks⟩ x / 2)) := by
      rw [prefixProb_mul_amplificationFactor hnorm, ← coarseAmp_mul_branchFactor ψ hks x false,
        preparedAmp_snoc, branchFactor_false, branchFactor_false]
      ring
    have hchild1 :
        prefixProb ψ (k + 1) hks (Fin.snoc x true) *
            amplificationFactor ψ Θ' (k + 1) hks (Fin.snoc x true) =
          coarseAmp ψ k hk x * preparedAmp Θ' k hk x *
            (Real.sin (baselineAngle ψ ⟨k, hks⟩ x / 2) * Real.sin (Θ' ⟨k, hks⟩ x / 2)) := by
      rw [prefixProb_mul_amplificationFactor hnorm, ← coarseAmp_mul_branchFactor ψ hks x true,
        preparedAmp_snoc, branchFactor_true, branchFactor_true]
      ring
    have hcos_step :
        prefixProb ψ (k + 1) hks (Fin.snoc x false) *
            amplificationFactor ψ Θ' (k + 1) hks (Fin.snoc x false) +
          prefixProb ψ (k + 1) hks (Fin.snoc x true) *
            amplificationFactor ψ Θ' (k + 1) hks (Fin.snoc x true) =
          prefixProb ψ k hk x * amplificationFactor ψ Θ' k hk x -
            prefixProb ψ k hk x * amplificationFactor ψ Θ' k hk x *
              (1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2)) := by
      rw [hchild0, hchild1, prefixProb_mul_amplificationFactor hnorm]
      have hdiff : (baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2 =
          baselineAngle ψ ⟨k, hks⟩ x / 2 - Θ' ⟨k, hks⟩ x / 2 := by ring
      rw [hdiff, Real.cos_sub]
      ring
    have hloss_split :
        ∑ C ∈ clusters, clusterAmplification ψ Θ' C * subtreeClusterLoss ψ C k x =
          (∑ C ∈ clusters,
              clusterAmplification ψ Θ' C * subtreeClusterLoss ψ C (k + 1) (Fin.snoc x false)) +
          (∑ C ∈ clusters,
              clusterAmplification ψ Θ' C * subtreeClusterLoss ψ C (k + 1) (Fin.snoc x true)) +
          ∑ C ∈ clusters,
            if C.Contains ⟨k, hks⟩ x then
              clusterAmplification ψ Θ' C *
                ((1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - C.angle) / 2)) *
                  prefixProb ψ k hk x)
            else 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [subtreeClusterLoss_split hks ψ C x]
      split_ifs <;> ring
    have hnode_le :
        prefixProb ψ k hk x * amplificationFactor ψ Θ' k hk x *
            (1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2)) ≤
          ∑ C ∈ clusters,
            if C.Contains ⟨k, hks⟩ x then
              clusterAmplification ψ Θ' C *
                ((1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - C.angle) / 2)) *
                  prefixProb ψ k hk x)
            else 0 := by
      by_cases hsupp : x ∈ supportPrefixes ψ k hk
      · by_cases hchg : Θ' ⟨k, hks⟩ x = baselineAngle ψ ⟨k, hks⟩ x
        · have hlhs :
              prefixProb ψ k hk x * amplificationFactor ψ Θ' k hk x *
                (1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2)) = 0 := by
            rw [hchg, sub_self, zero_div, Real.cos_zero, sub_self, mul_zero]
          have hrhs :
              ∑ C ∈ clusters,
                (if C.Contains ⟨k, hks⟩ x then
                  clusterAmplification ψ Θ' C *
                    ((1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - C.angle) / 2)) *
                      prefixProb ψ k hk x)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun C hC ↦ ?_
            split_ifs with hcont
            · rcases hcont with ⟨hlay, hxC⟩
              have hang : C.angle = baselineAngle ψ ⟨k, hks⟩ x := by
                have hcons := hvalid.consistent C hC _ hxC
                cases C with
                | mk lay prefs ang =>
                  dsimp only at hlay hxC hcons
                  subst hlay
                  exact hcons.symm.trans hchg
              rw [hang, sub_self, zero_div, Real.cos_zero, sub_self, zero_mul, mul_zero]
            · rfl
          rw [hlhs, hrhs]
        · obtain ⟨Cx, hCx, hCx_cont⟩ := hvalid.covers ⟨k, hks⟩ x hsupp hchg
          have hsum_single :
              ∑ C ∈ clusters,
                (if C.Contains ⟨k, hks⟩ x then
                  clusterAmplification ψ Θ' C *
                    ((1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - C.angle) / 2)) *
                      prefixProb ψ k hk x)
                else 0) =
              clusterAmplification ψ Θ' Cx *
                ((1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Cx.angle) / 2)) *
                  prefixProb ψ k hk x) := by
            rw [Finset.sum_eq_single Cx]
            · simp only [hCx_cont, ↓reduceIte]
            · intro C hC hne
              have hnot : ¬C.Contains ⟨k, hks⟩ x :=
                hvalid.disjoint Cx hCx C hC hne.symm ⟨k, hks⟩ x hCx_cont
              simp only [hnot, ↓reduceIte]
            · intro hnot; exact absurd hCx hnot
          rw [hsum_single]
          rcases Cx with ⟨lay, prefs, ang⟩
          rcases hCx_cont with ⟨hlay, hxC⟩
          dsimp only at hlay hxC
          subst hlay
          have hang : ang = Θ' ⟨k, hks⟩ x :=
            (hvalid.consistent ⟨⟨k, hks⟩, prefs, ang⟩ hCx x hxC).symm
          have hRle : amplificationFactor ψ Θ' k hk x ≤
              clusterAmplification ψ Θ' ⟨⟨k, hks⟩, prefs, ang⟩ :=
            amplificationFactor_le_clusterAmplification ψ Θ' ⟨⟨k, hks⟩, prefs, ang⟩ hxC hsupp
          have hfac_nn :
              0 ≤ (1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2)) *
                prefixProb ψ k hk x :=
            mul_nonneg
              (by linarith [Real.cos_le_one ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2)])
              (prefixProb_nonneg ψ k hk x)
          rw [hang]
          calc
            prefixProb ψ k hk x * amplificationFactor ψ Θ' k hk x *
                (1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2))
                = amplificationFactor ψ Θ' k hk x *
                    ((1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2)) *
                      prefixProb ψ k hk x) := by ring
            _ ≤ clusterAmplification ψ Θ' ⟨⟨k, hks⟩, prefs, ang⟩ *
                  ((1 - Real.cos ((baselineAngle ψ ⟨k, hks⟩ x - Θ' ⟨k, hks⟩ x) / 2)) *
                    prefixProb ψ k hk x) := mul_le_mul_of_nonneg_right hRle hfac_nn
      · have h0 : coarseAmp ψ k hk x = 0 := by simpa [mem_supportPrefixes] using hsupp
        have hp0 : prefixProb ψ k hk x = 0 := by simp [prefixProb_eq_sq_coarseAmp, h0]
        simp [hp0]
    linarith

/-- **Theorem 1 (Lower bound)** (`thm:rigorous_bound`, `main.tex:731-837`):
let `C_act` be the set of final active clusters for an approximate Grover--Rudolph circuit `Θ'`
preparing `|ψ̃⟩`. Then the overlap with the target state `|ψ⟩` satisfies
`⟨ψ̃ | ψ⟩ ≥ 1 - ∑_{C ∈ C_act} R_C L_C`. -/
theorem overlap_lower_bound {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hψ : ∀ b, 0 ≤ ψ b)
    (hnorm : ∑ b, ψ b ^ 2 = 1) (Θ' : AngleTable n) (clusters : Finset (ActiveCluster n))
    (hvalid : ValidActiveClusters ψ Θ' clusters) :
    (inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false)) (realState ψ)).re ≥
      1 - ∑ C ∈ clusters, clusterAmplification ψ Θ' C * clusterLoss ψ C := by
  have hroot := subtreeOverlap_ge hψ hnorm Θ' clusters hvalid n 0 (Nat.zero_le n) (Nat.sub_zero n)
    Fin.elim0
  have hH0 : subtreeOverlap ψ Θ' 0 (Nat.zero_le n) Fin.elim0 =
      (inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false)) (realState ψ)).re := by
    rw [groverRudolphCircuit_run_zero, re_inner_realState]
    unfold subtreeOverlap
    rw [sum_extendBits_zero Fin.elim0 fun b ↦ ψ b * preparedAmp Θ' n le_rfl b]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hP0 : prefixProb ψ 0 (Nat.zero_le n) Fin.elim0 = 1 := by
    rw [prefixProb_eq_sq_coarseAmp, coarseAmp_zero hnorm, one_pow]
  have hR0 : amplificationFactor ψ Θ' 0 (Nat.zero_le n) Fin.elim0 = 1 :=
    amplificationFactor_zero ψ Θ' Fin.elim0
  have hL0 :
      ∑ C ∈ clusters, clusterAmplification ψ Θ' C * subtreeClusterLoss ψ C 0 Fin.elim0 =
        ∑ C ∈ clusters, clusterAmplification ψ Θ' C * clusterLoss ψ C :=
    Finset.sum_congr rfl fun C _ ↦ by rw [subtreeClusterLoss_zero]
  rw [hH0, hP0, hR0, one_mul, hL0] at hroot
  exact hroot

/-- Square-root fidelity corollary of Theorem 1 (`thm:rigorous_bound`) when all active angles
lie in `[0, π]`. -/
theorem rootFidelity_lower_bound {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hψ : ∀ b, 0 ≤ ψ b)
    (hnorm : ∑ b, ψ b ^ 2 = 1) (Θ' : AngleTable n) (clusters : Finset (ActiveCluster n))
    (hvalid : ValidActiveClusters ψ Θ' clusters)
    (hΘ' : ∀ (j : Fin n) (s : Fin j.1 → Bool), Θ' j s ∈ Set.Icc 0 π) :
    Cslib.Quantum.rootFidelity
      (Cslib.Quantum.pureState ((groverRudolphCircuit Θ').run (fun _ ↦ false)))
      (Cslib.Quantum.pureState (realState ψ)) ≥
      1 - ∑ C ∈ clusters, clusterAmplification ψ Θ' C * clusterLoss ψ C := by
  rw [groverRudolphCircuit_run_zero,
    rootFidelity_realState_eq_overlap (preparedAmp_nonneg le_rfl hΘ') hψ
      (sum_preparedAmp_sq Θ' n le_rfl) hnorm,
    ← groverRudolphCircuit_run_zero]
  exact overlap_lower_bound hψ hnorm Θ' clusters hvalid

/-! ### Threshold schedule and worked examples from Section 4 -/

/-- Linearly spaced overlap thresholds `F^{(s)} = 1 - s (1 - F_min) / M` for `s = 1, …, M`
(`main.tex:548-551`). -/
noncomputable def thresholdSchedule (fMin : ℝ) (M s : ℕ) : ℝ :=
  1 - (s : ℝ) * ((1 - fMin) / (M : ℝ))

theorem thresholdSchedule_antitone {fMin : ℝ} {M : ℕ} (hf : fMin ≤ 1) :
    Antitone (thresholdSchedule fMin M) := by
  intro a b hab
  unfold thresholdSchedule
  have hstep : 0 ≤ (1 - fMin) / (M : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  nlinarith

theorem thresholdSchedule_last {fMin : ℝ} {M : ℕ} (hM : M ≠ 0) :
    thresholdSchedule fMin M M = fMin := by
  unfold thresholdSchedule
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  field_simp [hM']
  ring

/-- **Example (Not allowed Stripping)** (`main.tex:521-536`):
when the active circuit contains `0e0 ↦ θ_A` and `110 ↦ θ_B` (`θ_B ≠ 0`), stripping the first
control of `0e0` yields `ee0` with `B(ee0) = {000, 010, 100, 110}` and flipped sibling `1e0`
containing the active nonzero gate `110`. -/
theorem example_not_allowed_stripping {θA θB : ℝ} (hB : θB ≠ 0) :
    let x0e0 : ControlPattern 3 := ![.zero, .empty, .zero]
    let x110 : ControlPattern 3 := ![.one, .one, .zero]
    let xee0 : ControlPattern 3 := x0e0.strip 0
    let x1e0 : ControlPattern 3 := x0e0.flipAt 0
    let gates : List (ControlPattern 3 × ℝ) := [(x0e0, θA), (x110, θB)]
    consistentBitstrings xee0 =
      {![false, false, false], ![false, true, false],
       ![true, false, false], ![true, true, false]} ∧
    ![true, true, false] ∈ consistentBitstrings x1e0 ∧
    layerEffectiveAngle gates ![true, true, false] = θB ∧
    layerEffectiveAngle gates ![true, true, false] ≠ 0 := by
  intro x0e0 x110 xee0 x1e0 gates
  have hB_ee0 : consistentBitstrings xee0 =
      {![false, false, false], ![false, true, false],
       ![true, false, false], ![true, true, false]} := by decide
  have h110_in : ![true, true, false] ∈ consistentBitstrings x1e0 := by decide
  have hnot0e0 : ![true, true, false] ∉ consistentBitstrings x0e0 := by decide
  have hin110 : ![true, true, false] ∈ consistentBitstrings x110 := by decide
  have hang : layerEffectiveAngle gates ![true, true, false] = θB := by
    simp [gates, layerEffectiveAngle_cons, layerEffectiveAngle_nil, hnot0e0, hin110]
  exact ⟨hB_ee0, h110_in, hang, hang ▸ hB⟩

/-- **Example (Cascaded Stripping)** (`main.tex:563-576`):
stripping `11 → 1e` creates the new pattern `1e`, which can then be stripped again `1e → ee`. -/
theorem example_cascaded_stripping :
    let x11 : ControlPattern 2 := ![.one, .one]
    let x1e : ControlPattern 2 := ![.one, .empty]
    let xee : ControlPattern 2 := ![.empty, .empty]
    x11.strip 1 = x1e ∧ x1e.strip 0 = xee ∧
      x11.flipAt 1 = ![.one, .zero] ∧ x1e.flipAt 0 = ![.zero, .empty] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> rfl)

/-- **Example (Clusters)** (`main.tex:580-591`):
merging `10` and `11` produces `C_{1e} = {10, 11}`, and subsequently merging `1e` with `0e`
produces `C_{ee} = C_{1e} ∪ C_{0e} = {00, 01, 10, 11}`. -/
theorem example_clusters :
    let C00 : Finset (Fin 2 → Bool) := consistentBitstrings ![.zero, .zero]
    let C0e : Finset (Fin 2 → Bool) := consistentBitstrings ![.zero, .empty]
    let C1e : Finset (Fin 2 → Bool) := consistentBitstrings ![.one, .empty]
    let Cee : Finset (Fin 2 → Bool) := consistentBitstrings ![.empty, .empty]
    C00 = {![false, false]} ∧
    C1e = {![true, false], ![true, true]} ∧
    Cee = C1e ∪ C0e ∧
    Cee = {![false, false], ![false, true], ![true, false], ![true, true]} := by
  decide

/-! ### Intended-domain non-vacuity witness -/

/-- **Intended-domain multi-layer non-vacuity witness**: on the 3-qubit sparse state
`|ψ⟩ = (1/2)|001⟩ + (1/2)|011⟩ + (1/√2)|100⟩` (`eq:ex_state`), a concrete multi-layer
approximate circuit modifying both layer `1` (merging `0` and `1` into angle `π/4`) and layer `2`
(merging `00`, `01`, `10` into angle `π/2`) jointly satisfies all hypotheses of
`groverRudolph_prepares_state` and Theorem 1 (`overlap_lower_bound`, `rootFidelity_lower_bound`),
with strictly positive cluster losses and a strictly nontrivial overlap lower bound. -/
theorem nonvacuity_multilayer_witness :
    let ψ : (Fin 3 → Bool) → ℝ := exampleSparseState (1 / 2) (1 / 2) (1 / Real.sqrt 2)
    let C1 : ActiveCluster 3 := ⟨⟨1, by omega⟩, Finset.univ, π / 4⟩
    let C2 : ActiveCluster 3 := ⟨⟨2, by omega⟩, Finset.univ, π / 2⟩
    let hC12 : C1 ∉ ({C2} : Finset (ActiveCluster 3)) := by
      intro h
      rw [Finset.mem_singleton] at h
      have hv := congrArg (fun C : ActiveCluster 3 ↦ C.layer.1) h
      simp [C1, C2] at hv
    let clusters : Finset (ActiveCluster 3) := Finset.cons C1 {C2} hC12
    let Θ' : AngleTable 3 := fun k s ↦
      if k.1 = 0 then baselineAngle ψ k s
      else if k.1 = 1 then π / 4
      else π / 2
    (∀ b, 0 ≤ ψ b) ∧
    (∑ b, ψ b ^ 2 = 1) ∧
    ValidActiveClusters ψ Θ' clusters ∧
    (∀ (j : Fin 3) (s : Fin j.1 → Bool), Θ' j s ∈ Set.Icc 0 π) ∧
    0 < clusterLoss ψ C1 ∧
    0 < clusterLoss ψ C2 ∧
    1 - ∑ C ∈ clusters,
      clusterAmplification ψ Θ' C * clusterLoss ψ C ≤
      (inner ℂ ((groverRudolphCircuit Θ').run (fun _ ↦ false)) (realState ψ)).re := by
  intro ψ C1 C2 hC12 clusters Θ'
  have hnn : ∀ b, 0 ≤ ψ b := by
    intro b
    rw [show ψ b = exampleSparseState (1 / 2) (1 / 2) (1 / Real.sqrt 2) b from rfl,
      exampleSparseState_apply]
    split_ifs <;> positivity
  have hnorm : ∑ b : Fin 3 → Bool, ψ b ^ 2 = 1 := by
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun b ↦ (b 0, b 1, b 2)
        invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        left_inv := fun b ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b, c⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦ ψ ![p.1, p.2.1, p.2.2] ^ 2)
      (fun b ↦ by
        have hb : ![b 0, b 1, b 2] = b := by funext i; fin_cases i <;> rfl
        simp [e, hb])]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ψ, exampleSparseState_apply]
    have hneq : ∀ (a b c d e f : Bool),
        (![a, b, c] = ![d, e, f]) ↔ (a = d ∧ b = e ∧ c = f) := by
      intro a b c d e f
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
      · rintro ⟨rfl, rfl, rfl⟩; rfl
    simp only [hneq, Bool.true_eq_false, Bool.false_eq_true, and_false, and_true,
      ↓reduceIte, zero_pow two_ne_zero, add_zero, zero_add]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq2]
    norm_num
  have hC12_ne : C1 ≠ C2 := by
    intro h
    exact hC12 (Finset.mem_singleton.mpr h)
  have hvalid : ValidActiveClusters ψ Θ' clusters := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA B hB hAB k x hAx hBx
      have hA_lay := ActiveCluster.layer_eq_of_contains hAx
      have hB_lay := ActiveCluster.layer_eq_of_contains hBx
      simp only [clusters, Finset.mem_cons, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact hAB rfl
      · exact hC12_ne (by
          have : C1.layer = C2.layer := hA_lay.trans hB_lay.symm
          have hv := congrArg Fin.val this
          simp [C1, C2] at hv)
      · exact hC12_ne (by
          have : C2.layer = C1.layer := hA_lay.trans hB_lay.symm
          have hv := congrArg Fin.val this
          simp [C1, C2] at hv)
      · exact hAB rfl
    · intro A hA x _
      simp only [clusters, Finset.mem_cons, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> simp [C1, C2, Θ']
    · intro k x _ hchg
      fin_cases k
      · exfalso; exact hchg (by simp [Θ'])
      · refine ⟨C1, Finset.mem_cons_self _ _, ⟨rfl, Finset.mem_univ _⟩⟩
      · refine ⟨C2, Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self _)),
          ⟨rfl, Finset.mem_univ _⟩⟩
  have hΘ'_Icc : ∀ (j : Fin 3) (s : Fin j.1 → Bool), Θ' j s ∈ Set.Icc 0 π := by
    intro j s
    fin_cases j
    · simpa [Θ'] using baselineAngle_mem_Icc ψ ⟨0, by omega⟩ s
    · simp only [Θ', one_ne_zero, ↓reduceIte, Set.mem_Icc]
      constructor <;> linarith [Real.pi_pos]
    · simp only [Θ', OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Set.mem_Icc]
      constructor <;> linarith [Real.pi_pos]
  have hex := example_stripping_sparse_state (a := 1 / 2) (b := 1 / 2) (c := 1 / Real.sqrt 2)
    (by positivity) (by positivity) (by positivity)
  have hc00 : coarseAmp ψ 2 (by omega) ![false, false] = 1 / 2 := hex.1
  have hc01 : coarseAmp ψ 2 (by omega) ![false, true] = 1 / 2 := hex.2.1
  have hc10 : coarseAmp ψ 2 (by omega) ![true, false] = 1 / Real.sqrt 2 := hex.2.2.1
  have hc11 : coarseAmp ψ 2 (by omega) ![true, true] = 0 := hex.2.2.2.1
  have hc1_1 : coarseAmp ψ 1 (by omega) ![true] = 1 / Real.sqrt 2 := by
    rw [coarseAmp_rec ψ (by omega) ![true]]
    have hf : Fin.snoc ![true] false = ![true, false] := by funext i; fin_cases i <;> rfl
    have ht : Fin.snoc ![true] true = ![true, true] := by funext i; fin_cases i <;> rfl
    rw [hf, ht, hc10, hc11]
    simp only [zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_sq (by positivity)
  have hθ1_1 : baselineAngle ψ ⟨1, by omega⟩ ![true] = 0 := by
    have hne : coarseAmp ψ 1 (by omega) ![true] ≠ 0 := by rw [hc1_1]; positivity
    have hf : Fin.snoc ![true] false = ![true, false] := by funext i; fin_cases i <;> rfl
    rw [baselineAngle_of_ne_zero ψ ⟨1, by omega⟩ ![true] hne, hf, hc10, hc1_1,
      div_self (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0), Real.arccos_one, mul_zero]
  have hL1_pos : 0 < clusterLoss ψ C1 := by
    unfold clusterLoss
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x : Fin 1 → Bool ↦
      (1 - Real.cos ((baselineAngle ψ C1.layer x - C1.angle) / 2)) *
        prefixProb ψ C1.layer.1 C1.layer.2.le x)
      (fun x _ ↦ mul_nonneg
        (by linarith [Real.cos_le_one ((baselineAngle ψ C1.layer x - C1.angle) / 2)])
        (prefixProb_nonneg ψ _ _ _)) (Finset.mem_univ ![true]))
    dsimp only [C1]
    rw [hθ1_1]
    have hp : 0 < prefixProb ψ 1 (by omega) ![true] := by
      rw [prefixProb_eq_sq_coarseAmp, hc1_1]; positivity
    have hcos_lt : Real.cos ((0 - π / 4) / 2) < 1 := by
      have harg : (0 - π / 4) / 2 = -(π / 8) := by ring
      rw [harg, Real.cos_neg]
      have hlt : Real.cos (π / 8) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
      simpa using hlt
    exact mul_pos (by linarith) hp
  have hθ2_00 : baselineAngle ψ ⟨2, by omega⟩ ![false, false] = π := by
    have hne : coarseAmp ψ 2 (by omega) ![false, false] ≠ 0 := by rw [hc00]; norm_num
    have hf : Fin.snoc ![false, false] false = ![false, false, false] := by
      funext i; fin_cases i <;> rfl
    have h000 : coarseAmp ψ 3 le_rfl ![false, false, false] = 0 := by
      rw [coarseAmp_full hnn]
      simp [ψ, exampleSparseState_apply]
    rw [baselineAngle_of_ne_zero ψ ⟨2, by omega⟩ ![false, false] hne, hf, h000, zero_div,
      Real.arccos_zero]
    ring
  have hL2_pos : 0 < clusterLoss ψ C2 := by
    unfold clusterLoss
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x : Fin 2 → Bool ↦
      (1 - Real.cos ((baselineAngle ψ C2.layer x - C2.angle) / 2)) *
        prefixProb ψ C2.layer.1 C2.layer.2.le x)
      (fun x _ ↦ mul_nonneg
        (by linarith [Real.cos_le_one ((baselineAngle ψ C2.layer x - C2.angle) / 2)])
        (prefixProb_nonneg ψ _ _ _)) (Finset.mem_univ ![false, false]))
    dsimp only [C2]
    rw [hθ2_00]
    have hp : 0 < prefixProb ψ 2 (by omega) ![false, false] := by
      rw [prefixProb_eq_sq_coarseAmp, hc00]; positivity
    have hcos_lt : Real.cos ((π - π / 2) / 2) < 1 := by
      have harg : (π - π / 2) / 2 = π / 4 := by ring
      rw [harg, Real.cos_pi_div_four]
      have hsqrt : Real.sqrt 2 < 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      linarith
    exact mul_pos (by linarith) hp
  exact ⟨hnn, hnorm, hvalid, hΘ'_Icc, hL1_pos, hL2_pos,
    overlap_lower_bound hnn hnorm Θ' clusters hvalid⟩

end Papers.arxiv_2604_24973
