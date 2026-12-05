module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Topological
   shadowing for linear operators", arXiv:2608.12862 (v1), https://arxiv.org/abs/2608.12862v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.TopologicalShadowing
public import Papers.arxiv_2608_12862.Defs

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Linear Isometries and Closed Bounded-Orbit Subspaces under Topological Shadowing

This module formalizes Lemma 5 and Lemma 6 from Section 2 of Y. Yang and C. A. Morales,
*"Topological shadowing for linear operators"* (`arXiv:2608.12862v1`):

1. **Obstruction for linear isometries (`not_hasTopologicalBoundedShadowing_of_isometry`)**:
   no linear isometry `L : X ≃L[𝕜] X` (`Isometry (L : X → X)`) of a nontrivial Banach space over
   `ℝ` or `ℂ` has the topological bounded shadowing property, proved by splitting on whether the
   two-sided orbit of a unit vector is totally bounded or admits forward and backward `r`-separated
   subsequences.
2. **Closed bounded-orbit subspaces and expansivity (`boundedOrbitSubmodule`,
   `boundedOrbitSubmodule_eq_bot_of_hasTopologicalShadowing`,
   `isExpansiveCLM_of_hasTopologicalShadowing`)**:
   if `L : X ≃L[𝕜] X` on a Banach space has the topological shadowing property and its
   bounded-orbit locus `boundedOrbitSet L.toEquiv` is closed, then Banach–Steinhaus renorming on
   `E^c` yields an isometric Lipeomorphism conjugate with topological bounded shadowing, forcing
   `boundedOrbitSubmodule L = ⊥` and `Dynamics.IsExpansiveCLM L`.

## Main declarations

- `Papers.arxiv_2608_12862.not_hasTopologicalBoundedShadowing_of_isometry`: linear isometries of
  nontrivial Banach spaces over `ℝ` or `ℂ` fail topological bounded shadowing.
- `Papers.arxiv_2608_12862.boundedOrbitSubmodule`: the linear subspace `E^c` of vectors with
  bounded two-sided `L`-orbit.
- `Papers.arxiv_2608_12862.boundedOrbitSubmodule_eq_bot_of_hasTopologicalShadowing`: triviality
  `E^c = ⊥` when `L` has topological shadowing and `E^c` is closed.
- `Papers.arxiv_2608_12862.isExpansiveCLM_of_hasTopologicalShadowing`: expansivity
  (`Dynamics.IsExpansiveCLM L`) when `L` has topological shadowing and `E^c` is closed.

## Source correspondence

Corresponds to Section 2 of
`topological_shadowing_for_linear_operators_arxiv1.tex`
(`arXiv:2608.12862v1`):
- `\label{l1}` (Lemma 5, lines 313–372):
  `Papers.arxiv_2608_12862.not_hasTopologicalBoundedShadowing_of_isometry`.
- `\label{baja}` (Lemma 6, lines 374–402):
  `Papers.arxiv_2608_12862.boundedOrbitSubmodule`,
  `Papers.arxiv_2608_12862.boundedOrbitSubmodule_eq_bot_of_hasTopologicalShadowing`,
  `Papers.arxiv_2608_12862.isExpansiveCLM_of_hasTopologicalShadowing`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2) regarding the intermediate step in the proof of
`\label{l1}` (lines 330–332), where a finite $\delta(x)$-chain inside the compact segment
$S = \{tu : 0 \le t \le 3\}$ requires $\delta$ to be bounded away from zero along the shifted
iterates $L^{n+1}(q_n)$, which need not hold when the orbit of $u$ is non-precompact in infinite
dimensions; the proof here splits into totally bounded and non-totally-bounded orbit cases so the
statement holds unconditionally.
-/

public section

namespace Papers.arxiv_2608_12862

open Dynamics Filter Function Metric Set Topology
open scoped NNReal Topology

/-! ### 1. Linear isometries fail topological bounded shadowing -/

section LinearIsometryObstruction

private lemma cle_one_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : X) : (1 : X ≃L[𝕜] X) x = x :=
  rfl

private lemma cle_mul_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L₁ L₂ : X ≃L[𝕜] X) (x : X) : (L₁ * L₂) x = L₁ (L₂ x) :=
  rfl

private lemma coe_toEquiv_zpow_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℤ) (x : X) :
    (L.toEquiv ^ n) x = (L ^ n) x := by
  let φ : (X ≃L[𝕜] X) →* (X ≃ X) :=
    { toFun := fun Q ↦ Q.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (map_zpow φ L n).symm x

private lemma zpow_symm_eq_neg {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℤ) :
    L.symm ^ n = L ^ (-n) := by
  have hinv : L.symm = L⁻¹ := rfl
  rw [hinv, inv_zpow, ← zpow_neg]

private lemma inv_norm_smul_unit {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {x : X} (hx : x ≠ 0) :
    ‖((‖x‖ : 𝕜))⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma isometry_iff_norm_cle {𝕜 X : Type*} [SeminormedRing 𝕜] [NormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) :
    Isometry (L : X → X) ↔ ∀ x : X, ‖L x‖ = ‖x‖ := by
  simp only [isometry_iff_dist_eq, dist_eq_norm, ← map_sub]
  exact ⟨fun h x ↦ by simpa using h x 0, fun h x y ↦ h (x - y)⟩

private lemma isometry_symm_cle {𝕜 X : Type*} [SeminormedRing 𝕜] [NormedAddCommGroup X]
    [Module 𝕜 X] {L : X ≃L[𝕜] X} (hL : Isometry (L : X → X)) :
    Isometry (L.symm : X → X) := by
  rw [isometry_iff_norm_cle] at hL ⊢
  intro x
  rw [← hL (L.symm x), L.apply_symm_apply]

private lemma isometry_norm_zpow {𝕜 X : Type*} [SeminormedRing 𝕜] [NormedAddCommGroup X]
    [Module 𝕜 X] {L : X ≃L[𝕜] X} (hL : Isometry (L : X → X)) (n : ℤ) (x : X) :
    ‖(L ^ n) x‖ = ‖x‖ := by
  have hnorm : ∀ y : X, ‖L y‖ = ‖y‖ := (isometry_iff_norm_cle L).mp hL
  have hnorm_symm : ∀ y : X, ‖L.symm y‖ = ‖y‖ :=
    (isometry_iff_norm_cle L.symm).mp (isometry_symm_cle hL)
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add, zpow_one, cle_mul_apply, ih, hnorm]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, cle_mul_apply, ih]
    exact hnorm_symm x

private lemma isometry_dist_zpow {𝕜 X : Type*} [SeminormedRing 𝕜] [NormedAddCommGroup X]
    [Module 𝕜 X] {L : X ≃L[𝕜] X} (hL : Isometry (L : X → X)) (n : ℤ) (x y : X) :
    dist ((L ^ n) x) ((L ^ n) y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, isometry_norm_zpow hL]

private lemma not_hasTopologicalBoundedShadowing_of_totallyBounded_orbit {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {L : X ≃L[𝕜] X} (hL : Isometry (L : X → X))
    (hs : HasTopologicalBoundedShadowing L.toEquiv) {u : X} (hu : ‖u‖ = 1)
    (htb : TotallyBounded (Set.range fun n : ℤ ↦ (L ^ n) u)) : False := by
  let O : Set X := Set.range fun n : ℤ ↦ (L ^ n) u
  have hO_cpt : IsCompact (closure O) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  let S : Set X := (fun p : ℝ × X ↦ (p.1 : 𝕜) • p.2) '' (Set.Icc (0 : ℝ) 3 ×ˢ closure O)
  have hS_cpt : IsCompact S :=
    (isCompact_Icc.prod hO_cpt).image
      (((continuous_algebraMap ℝ 𝕜).comp continuous_fst).smul continuous_snd)
  have h0S : (0 : X) ∈ S :=
    ⟨(0, u), ⟨left_mem_Icc.mpr (by norm_num), subset_closure ⟨0, rfl⟩⟩, by simp⟩
  obtain ⟨δ, hδ⟩ := (hasTopologicalBoundedShadowing_iff.mp hs)
    (PositiveContinuousMap.const 1 zero_lt_one)
  obtain ⟨xmin, _, hmin⟩ := hS_cpt.exists_isMinOn ⟨0, h0S⟩ δ.continuous.continuousOn
  set δ₀ : ℝ := δ xmin
  have hδ₀_pos : 0 < δ₀ := δ.pos xmin
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / δ₀)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos N)
  let step : ℝ := 3 / (M : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ₀ := (div_lt_iff₀ hM_pos).mpr <| by
    have h1 : 3 / δ₀ < M := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    calc 3 = (3 / δ₀) * δ₀ := (div_mul_cancel₀ 3 hδ₀_pos.ne').symm
      _ < M * δ₀ := mul_lt_mul_of_pos_right h1 hδ₀_pos
      _ = δ₀ * M := mul_comm _ _
  let q : ℕ → X := fun i ↦ ((((min i M : ℕ) : ℝ) * step : ℝ) : 𝕜) • u
  have hq_mem : ∀ i : ℕ, ∀ n : ℤ, (L ^ n) (q i) ∈ S := by
    intro i n
    refine ⟨(((min i M : ℕ) : ℝ) * step, (L ^ n) u), ⟨⟨by positivity, ?_⟩,
      subset_closure ⟨n, rfl⟩⟩, ?_⟩
    · have hle : ((min i M : ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right i M
      calc ((min i M : ℕ) : ℝ) * step ≤ M * (3 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hstep_pos.le
        _ = 3 := mul_div_cancel₀ 3 hM_pos.ne'
    · exact ((L ^ n).map_smul _ u).symm
  let p : ℤ → X := fun i ↦
    if i < 0 then 0 else if i ≤ M then (L ^ i) (q i.toNat) else (L ^ i) (q M)
  have hp_bdd : Bornology.IsBounded (Set.range p) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨3, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [p]
    split_ifs with hi0 hiM
    · simp
    · rw [isometry_norm_zpow hL]
      dsimp [q]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hu, mul_one]
      have hle : ((min i.toNat M : ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right _ M
      calc ((min i.toNat M : ℕ) : ℝ) * step ≤ M * (3 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hstep_pos.le
        _ = 3 := mul_div_cancel₀ 3 hM_pos.ne'
    · rw [isometry_norm_zpow hL]
      dsimp [q]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hu, mul_one]
      have hle : ((min M M : ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right M M
      calc ((min M M : ℕ) : ℝ) * step ≤ M * (3 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hstep_pos.le
        _ = 3 := mul_div_cancel₀ 3 hM_pos.ne'
  have hp_po : IsTopologicalPseudoOrbit L.toEquiv δ p := by
    rw [isTopologicalPseudoOrbit_iff]
    intro i
    change dist (L (p i)) (p (i + 1)) < δ (L (p i))
    by_cases hi0 : i < 0
    · by_cases hi1 : i + 1 < 0
      · simp only [p, hi0, hi1, ite_true, map_zero, dist_self]
        exact δ.pos 0
      · obtain rfl : i = -1 := by omega
        have hp_neg1 : p (-1) = 0 := by simp [p]
        have hp_zero : p (-1 + 1) = 0 := by simp [p, q]
        rw [hp_neg1, hp_zero, map_zero, dist_self]
        exact δ.pos 0
    · have hi_nonneg : 0 ≤ i := by omega
      have hi1_nonneg : ¬ (i + 1 < 0) := by omega
      by_cases hiM : i < M
      · have hi_le : i ≤ M := by omega
        have hi1_le : i + 1 ≤ M := by omega
        have htoNat : (i + 1).toNat = i.toNat + 1 := by omega
        have hLpi : L (p i) = (L ^ (i + 1)) (q i.toNat) := by
          simp only [p, hi0, hi_le, ite_false, ite_true]
          rw [add_comm i 1, zpow_add, zpow_one, cle_mul_apply]
        have hp1 : p (i + 1) = (L ^ (i + 1)) (q (i.toNat + 1)) := by
          simp only [p, hi1_nonneg, hi1_le, ite_false, ite_true, htoNat]
        rw [hLpi, hp1, isometry_dist_zpow hL, dist_eq_norm]
        have hdiff : q i.toNat - q (i.toNat + 1) = ((-step : ℝ) : 𝕜) • u := by
          dsimp [q]
          rw [min_eq_left (by omega), min_eq_left (by omega), ← sub_smul]
          congr 1
          push_cast
          ring
        rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_neg (neg_neg_of_pos hstep_pos), neg_neg,
          hu, mul_one]
        exact hstep_lt.trans_le (hmin (hq_mem i.toNat (i + 1)))
      · have hi_ge : (M : ℤ) ≤ i := by omega
        have hi1_not_le : ¬ (i + 1 ≤ M) := by omega
        have hpi : p i = (L ^ i) (q M) := by
          by_cases heq : i = M
          · subst heq
            simp only [p, show ¬ ((M : ℤ) < 0) by omega, le_rfl, ite_false, ite_true,
              Int.toNat_natCast]
          · have hnot : ¬ (i ≤ M) := by omega
            simp only [p, hi0, hnot, ite_false]
        have hLpi : L (p i) = (L ^ (i + 1)) (q M) := by
          rw [hpi, add_comm i 1, zpow_add, zpow_one, cle_mul_apply]
        have hp1 : p (i + 1) = (L ^ (i + 1)) (q M) := by
          simp only [p, hi1_nonneg, hi1_not_le, ite_false]
        rw [hLpi, hp1, dist_self]
        exact δ.pos _
  obtain ⟨z, hz⟩ := hδ p hp_bdd hp_po
  rw [topologicalShadows_iff] at hz
  have hz0 : ‖z‖ < 1 := by
    have h0 := hz 0
    have hp0 : p 0 = 0 := by simp [p, q]
    simpa [hp0, dist_zero_right] using h0
  have hzM : dist z (q M) < 1 := by
    have hM := hz M
    have hpM : p M = (L ^ (M : ℤ)) (q M) := by
      simp [p, show ¬ ((M : ℤ) < 0) by omega]
    rw [coe_toEquiv_zpow_apply, hpM, isometry_dist_zpow hL] at hM
    simpa using hM
  have hqM_norm : ‖q M‖ = 3 := by
    dsimp [q]
    rw [min_self, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hu, mul_one,
      mul_div_cancel₀ 3 hM_pos.ne']
  have htri : ‖q M‖ ≤ dist (q M) z + ‖z‖ := by
    simpa only [dist_zero_right] using dist_triangle (q M) z 0
  rw [dist_comm] at htri
  linarith

private lemma exists_separated_nat_seq_of_not_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {f : ℕ → X} (htb : ¬ TotallyBounded (Set.range f)) :
    ∃ r : ℝ, 0 < r ∧ ∃ m : ℕ → ℕ, ∀ i j : ℕ, i < j → r ≤ dist (f (m i)) (f (m j)) := by
  classical
  rw [Metric.totallyBounded_iff] at htb
  push Not at htb
  obtain ⟨r, hr, hnot⟩ := htb
  have hstep : ∀ t : Finset X, ∃ n : ℕ, ∀ x ∈ t, r ≤ dist x (f n) := by
    intro t
    have hsub := hnot (t : Set X) t.finite_toSet
    rw [Set.not_subset] at hsub
    obtain ⟨_, ⟨n, rfl⟩, hn_not⟩ := hsub
    refine ⟨n, fun x hx ↦ ?_⟩
    have hnb : f n ∉ Metric.ball x r := fun hb ↦
      hn_not (Set.mem_iUnion₂.mpr ⟨x, hx, hb⟩)
    rw [Metric.mem_ball, not_lt, dist_comm] at hnb
    exact hnb
  let next : List ℕ → ℕ := fun l ↦ Classical.choose (hstep (l.toFinset.image f))
  have hnext : ∀ (l : List ℕ) (a : ℕ), a ∈ l → r ≤ dist (f a) (f (next l)) := by
    intro l a ha
    exact Classical.choose_spec (hstep (l.toFinset.image f)) (f a)
      (Finset.mem_image_of_mem f (List.mem_toFinset.mpr ha))
  obtain ⟨seq, hlen, happ⟩ : ∃ seq : ℕ → List ℕ,
      (∀ k : ℕ, (seq k).length = k) ∧ (∀ k : ℕ, seq (k + 1) = seq k ++ [next (seq k)]) := by
    refine ⟨Nat.rec [] (fun _ l ↦ l ++ [next l]), ?_, fun _ ↦ rfl⟩
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [ih]
  have hpref : ∀ i j : ℕ, i + 1 ≤ j → ∀ (hi : i < (seq j).length),
      (seq j)[i]'hi = (seq (i + 1))[i]'(by rw [hlen]; omega) := by
    intro i j hij
    induction hij with
    | refl => intro _; rfl
    | @step k hk_le ih =>
      intro hk
      have hik : i < k := Nat.lt_of_succ_le hk_le
      have hk' : i < (seq k).length := by rw [hlen]; exact hik
      have hget : (seq (k + 1))[i]'hk = (seq k)[i]'hk' := by
        have happ_k : seq (k + 1) = seq k ++ [next (seq k)] := happ k
        have h1 : ∀ (l : List ℕ) (hl : i < l.length), l = seq k ++ [next (seq k)] →
            l[i]'hl = (seq k)[i]'hk' := by
          rintro _ hl rfl
          exact List.getElem_append_left hk'
        exact h1 (seq (k + 1)) hk happ_k
      exact hget.trans (ih hk')
  let m : ℕ → ℕ := fun k ↦ (seq (k + 1))[k]'(by rw [hlen]; omega)
  have hm_eq : ∀ k : ℕ, m k = next (seq k) := by
    intro k
    have hlenk : (seq k).length = k := hlen k
    have happk : seq (k + 1) = seq k ++ [next (seq k)] := happ k
    have haux : ∀ (l : List ℕ) (n : ℕ) (hn : (seq k).length = n) (hl : n < l.length),
        l = seq k ++ [next (seq k)] → l[n]'hl = next (seq k) := by
      rintro _ _ rfl hl rfl
      simp
    exact haux (seq (k + 1)) k hlenk _ happk
  refine ⟨r, hr, m, fun i j hij ↦ ?_⟩
  have hij' : i + 1 ≤ j := hij
  have hi_len : i < (seq j).length := by rw [hlen]; exact Nat.lt_of_succ_le hij'
  have hmem : m i ∈ seq j := by
    dsimp only [m]
    rw [← hpref i j hij' hi_len]
    exact List.getElem_mem hi_len
  rw [hm_eq j]
  exact hnext (seq j) (m i) hmem

private lemma exists_closedBall_mem {X : Type*} [PseudoMetricSpace X] (v : ℕ → X) (ρ : ℝ)
    (y : ⋃ j : ℕ, Metric.closedBall (v j) ρ) :
    ∃ j : ℕ, (y : X) ∈ Metric.closedBall (v j) ρ :=
  Set.mem_iUnion.mp y.2

private lemma exists_posContinuousMap_closedBall_eq {X : Type*} [PseudoMetricSpace X]
    [NormalSpace X] {v : ℕ → X} {r ρ : ℝ} (hρ : 0 < ρ) (h4ρ : 4 * ρ ≤ r)
    (hsep : ∀ i j : ℕ, i < j → r ≤ dist (v i) (v j)) :
    ∃ ε : PositiveContinuousMap X,
      ∀ j : ℕ, ∀ y ∈ Metric.closedBall (v j) ρ, ε y = 1 / ((j : ℝ) + 3) := by
  have hsep_ne : ∀ i j : ℕ, i ≠ j → 4 * ρ ≤ dist (v i) (v j) := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact h4ρ.trans (hsep i j h)
    · exact False.elim (hij rfl)
    · rw [dist_comm]
      exact h4ρ.trans (hsep j i h)
  have hball_sep : ∀ {i j : ℕ} {y : X}, i ≠ j → y ∈ Metric.closedBall (v j) ρ →
      3 * ρ ≤ dist y (v i) := by
    intro i j y hij hy
    rw [Metric.mem_closedBall] at hy
    have h4 : 4 * ρ ≤ dist (v i) (v j) := hsep_ne i j hij
    have htri : dist (v i) (v j) ≤ dist y (v i) + dist y (v j) :=
      dist_triangle_left (v i) (v j) y
    linarith
  let S : Set X := ⋃ j : ℕ, Metric.closedBall (v j) ρ
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hnear : ∃ j₀ : ℕ, dist x (v j₀) < 2 * ρ
    · obtain ⟨j₀, hj₀⟩ := hnear
      have hx_not_ball : x ∉ Metric.closedBall (v j₀) ρ := fun hmem ↦
        hx (Set.mem_iUnion.mpr ⟨j₀, hmem⟩)
      refine Filter.mem_of_superset
        (Filter.inter_mem (Metric.ball_mem_nhds x hρ)
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx_not_ball)) ?_
      rintro y ⟨hy_ball, hy_not_ball⟩ hyS
      obtain ⟨j, hyj⟩ := exists_closedBall_mem v ρ ⟨y, hyS⟩
      by_cases hij : j = j₀
      · exact hy_not_ball (hij ▸ hyj)
      · have h3 : 3 * ρ ≤ dist y (v j₀) := hball_sep (Ne.symm hij) hyj
        have htri : dist y (v j₀) ≤ dist y x + dist x (v j₀) := dist_triangle y x (v j₀)
        have hyx : dist y x < ρ := Metric.mem_ball.mp hy_ball
        linarith
    · push Not at hnear
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x hρ) ?_
      intro y hy hyS
      obtain ⟨j, hyj⟩ := exists_closedBall_mem v ρ ⟨y, hyS⟩
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_closedBall] at hyj
      have htri : dist x (v j) ≤ dist x y + dist y (v j) := dist_triangle x y (v j)
      rw [dist_comm x y] at htri
      linarith [hnear j]
  let chooseIdx : S → ℕ := fun y ↦ Classical.choose (exists_closedBall_mem v ρ y)
  let hfun : S → ℝ := fun y ↦ 1 / ((chooseIdx y : ℝ) + 3)
  have hh_eq : ∀ (j : ℕ) (y : S), (y : X) ∈ Metric.closedBall (v j) ρ →
      hfun y = 1 / ((j : ℝ) + 3) := by
    intro j y hyj
    dsimp only [hfun]
    set j₀ : ℕ := chooseIdx y
    have hyj₀ : (y : X) ∈ Metric.closedBall (v j₀) ρ :=
      Classical.choose_spec (exists_closedBall_mem v ρ y)
    have heq : j₀ = j := by
      by_contra hne
      have h3 : 3 * ρ ≤ dist (y : X) (v j) := hball_sep (Ne.symm hne) hyj₀
      rw [Metric.mem_closedBall] at hyj
      linarith
    rw [heq]
  have hh_pos : ∀ y : S, 0 < hfun y := fun y ↦ by
    dsimp only [hfun]
    positivity
  have hh_cont : Continuous hfun := by
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨j₀, hy₀⟩ := exists_closedBall_mem v ρ y₀
    let U : Set S := Subtype.val ⁻¹' Metric.ball (v j₀) (2 * ρ)
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
    have hy₀_U : y₀ ∈ U := by
      change dist (y₀ : X) (v j₀) < 2 * ρ
      have hle : dist (y₀ : X) (v j₀) ≤ ρ := Metric.mem_closedBall.mp hy₀
      linarith
    have hev : hfun =ᶠ[nhds y₀] fun _ ↦ 1 / ((j₀ : ℝ) + 3) := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hy₀_U) fun y hy ↦ ?_
      obtain ⟨j, hyj⟩ := exists_closedBall_mem v ρ y
      have heq : j = j₀ := by
        by_contra hne
        have h3 : 3 * ρ ≤ dist (y : X) (v j₀) := hball_sep (Ne.symm hne) hyj
        have hlt : dist (y : X) (v j₀) < 2 * ρ := hy
        linarith
      exact hh_eq j₀ y (heq ▸ hyj)
    exact continuousAt_const.congr hev.symm
  have hh_bdd : Bornology.IsBounded (Set.range hfun) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (hh_pos y)]
    dsimp only [hfun]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (chooseIdx y)]
  obtain ⟨ε, _, hε_ext⟩ :=
    PositiveContinuousMap.exists_bounded_extension_of_isClosed hS_closed ⟨⟨hfun, hh_cont⟩, hh_pos⟩
      hh_bdd
  refine ⟨ε, fun j y hy ↦ ?_⟩
  have hyS : y ∈ S := Set.mem_iUnion.mpr ⟨j, hy⟩
  exact (hε_ext ⟨y, hyS⟩).trans (hh_eq j ⟨y, hyS⟩ hy)

private lemma isometry_iterate {K : Type*} [PseudoEMetricSpace K] {f : K → K} (hf : Isometry f) :
    ∀ n : ℕ, Isometry (f^[n])
  | 0 => isometry_id
  | n + 1 => (isometry_iterate hf n).comp hf

private lemma isCompact_isometry_surjective {K : Type*} [MetricSpace K] [CompactSpace K]
    {f : K → K} (hf : Isometry f) : Function.Surjective f := by
  intro y
  by_contra hy
  have hcl : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds hy)
  obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (f^[n] y))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_tend.cauchySeq r hr
  have hlt_step : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
  let k : ℕ := φ (N + 1) - φ N
  have hk_pos : 1 ≤ k := by omega
  have hadd : φ (N + 1) = φ N + k := by omega
  have hdist : dist y (f^[k] y) < r := by
    rw [← (isometry_iterate hf (φ N)).dist_eq y (f^[k] y), ← Function.iterate_add_apply, ← hadd]
    exact hN N le_rfl (N + 1) (Nat.le_succ N)
  have hmem_range : f^[k] y ∈ Set.range f := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨f^[m] y, by rw [hm, Function.iterate_succ_apply']⟩
  exact hball (Metric.mem_ball_comm.mp hdist) hmem_range

private lemma not_totallyBounded_nat_of_not_totallyBounded_int {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {L : X ≃L[𝕜] X} (hL : Isometry (L : X → X)) {u : X}
    (htb : ¬ TotallyBounded (Set.range fun n : ℤ ↦ (L ^ n) u)) :
    ¬ TotallyBounded (Set.range fun n : ℕ ↦ (L ^ (n : ℤ)) u) := by
  intro htb_pos
  let Opos : Set X := Set.range fun n : ℕ ↦ (L ^ (n : ℤ)) u
  let Oneg : Set X := Set.range fun n : ℕ ↦ (L ^ (- (n : ℤ))) u
  let K : Set X := closure Opos
  have hK_cpt : IsCompact K :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_pos.closure, isClosed_closure.isComplete⟩
  have hL_maps : Set.MapsTo L K K := by
    intro x hx
    have h1 : L x ∈ L '' closure Opos := ⟨x, hx, rfl⟩
    have h2 : L '' closure Opos ⊆ closure (L '' Opos) :=
      image_closure_subset_closure_image L.continuous
    refine closure_mono ?_ (h2 h1)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n + 1, ?_⟩
    dsimp only
    rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, zpow_add, zpow_one, cle_mul_apply]
  let fK : K → K := fun x ↦ ⟨L x.1, hL_maps x.2⟩
  have hfK_isom : Isometry fK := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    change dist (L x.1) (L y.1) = dist x.1 y.1
    exact hL.dist_eq x.1 y.1
  have hfK_surj : Function.Surjective fK := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
    exact isCompact_isometry_surjective hfK_isom
  have hneg_mem : ∀ n : ℕ, (L ^ (- (n : ℤ))) u ∈ K := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, cle_one_apply]
      exact subset_closure ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := hfK_surj ⟨(L ^ (- (n : ℤ))) u, ih⟩
      have hz' : L z.1 = (L ^ (- (n : ℤ))) u := Subtype.ext_iff.mp hz
      have hpow : (L ^ (- ((n + 1 : ℕ) : ℤ))) u = z.1 := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm (- (n : ℤ)) (-1), zpow_add,
          zpow_neg_one, cle_mul_apply, ← hz']
        exact L.symm_apply_apply z.1
      rw [hpow]
      exact z.2
  have htb_neg : TotallyBounded Oneg :=
    hK_cpt.totallyBounded.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hneg_mem n
  have hunion : (Set.range fun n : ℤ ↦ (L ^ n) u) = Opos ∪ Oneg := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Opos, Oneg]
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨(k : ℤ), rfl⟩
      · exact ⟨-(k : ℤ), rfl⟩
  exact htb (hunion ▸ htb_pos.union htb_neg)

private lemma not_hasTopologicalBoundedShadowing_of_not_totallyBounded_orbit {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {L : X ≃L[𝕜] X} (hL : Isometry (L : X → X))
    (hs : HasTopologicalBoundedShadowing L.toEquiv) {u : X} (hu : ‖u‖ = 1)
    (htb : ¬ TotallyBounded (Set.range fun n : ℤ ↦ (L ^ n) u)) : False := by
  have htb_pos : ¬ TotallyBounded (Set.range fun n : ℕ ↦ (L ^ (n : ℤ)) u) :=
    not_totallyBounded_nat_of_not_totallyBounded_int hL htb
  have htb_neg : ¬ TotallyBounded (Set.range fun n : ℕ ↦ (L.symm ^ (n : ℤ)) u) := by
    refine not_totallyBounded_nat_of_not_totallyBounded_int (isometry_symm_cle hL) ?_
    refine fun h ↦ htb (h.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨-n, by dsimp only; rw [zpow_symm_eq_neg, neg_neg]⟩
  have htb_pos1 : ¬ TotallyBounded (Set.range fun n : ℕ ↦ (L ^ ((n + 1 : ℕ) : ℤ)) u) := by
    intro h
    have heq : (Set.range fun n : ℕ ↦ (L ^ (n : ℤ)) u) =
        insert u (Set.range fun n : ℕ ↦ (L ^ ((n + 1 : ℕ) : ℤ)) u) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨n, rfl⟩
        cases n with
        | zero => exact Or.inl rfl
        | succ m => exact Or.inr ⟨m, rfl⟩
      · rintro (rfl | ⟨m, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨m + 1, rfl⟩
    exact htb_pos (heq ▸ h.insert u)
  have htb_neg1 : ¬ TotallyBounded (Set.range fun n : ℕ ↦ (L ^ (- ((n + 1 : ℕ) : ℤ))) u) := by
    intro h
    have heq : (Set.range fun n : ℕ ↦ (L.symm ^ (n : ℤ)) u) =
        insert u (Set.range fun n : ℕ ↦ (L ^ (- ((n + 1 : ℕ) : ℤ))) u) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨n, rfl⟩
        cases n with
        | zero => exact Or.inl rfl
        | succ m => exact Or.inr ⟨m, by rw [zpow_symm_eq_neg]⟩
      · rintro (rfl | ⟨m, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨m + 1, by rw [zpow_symm_eq_neg]⟩
    exact htb_neg (heq ▸ h.insert u)
  obtain ⟨r₁, hr₁, m₁, hm₁⟩ := exists_separated_nat_seq_of_not_totallyBounded htb_pos1
  obtain ⟨r₂, hr₂, m₂, hm₂⟩ := exists_separated_nat_seq_of_not_totallyBounded htb_neg1
  let r : ℝ := Min.min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let ρ : ℝ := Min.min (r / 4) (1 / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have h4ρ : 4 * ρ ≤ r := by
    have hle : ρ ≤ r / 4 := min_le_left _ _
    linarith
  let kpos : ℕ → ℕ := fun j ↦ m₁ j + 1
  let kneg : ℕ → ℕ := fun j ↦ m₂ j + 1
  let vpos : ℕ → X := fun j ↦ (L ^ (kpos j : ℤ)) u
  let vneg : ℕ → X := fun j ↦ (L ^ (- (kneg j : ℤ))) u
  obtain ⟨εpos, hεpos⟩ := exists_posContinuousMap_closedBall_eq hρ h4ρ
    fun i j hij ↦ (min_le_left _ _).trans (hm₁ i j hij)
  obtain ⟨εneg, hεneg⟩ := exists_posContinuousMap_closedBall_eq hρ h4ρ
    fun i j hij ↦ (min_le_right _ _).trans (hm₂ i j hij)
  let ε : PositiveContinuousMap X :=
    (εpos.min εneg).min (PositiveContinuousMap.const (ρ / 2) (half_pos hρ))
  obtain ⟨δ, hδ⟩ := (hasTopologicalBoundedShadowing_iff.mp hs) ε
  let c : ℝ := Min.min (δ (L u) / 2) (ρ / 4)
  have hc_pos : 0 < c := lt_min (half_pos (δ.pos (L u))) (by positivity)
  have hc_lt_δ : c < δ (L u) := (min_le_left _ _).trans_lt (half_lt_self (δ.pos (L u)))
  have hc_le_ρ4 : c ≤ ρ / 4 := min_le_right _ _
  have hc_le_1 : c ≤ 1 := by
    have h1 : ρ ≤ 1 / 4 := min_le_right _ _
    linarith
  let p : ℤ → X := fun n ↦
    if n ≤ 0 then (L ^ n) u else ((1 + c : ℝ) : 𝕜) • (L ^ n) u
  have hp_bdd : Bornology.IsBounded (Set.range p) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [p]
    split_ifs
    · rw [isometry_norm_zpow hL, hu]
      norm_num
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), isometry_norm_zpow hL, hu,
        mul_one]
      linarith
  have hp_po : IsTopologicalPseudoOrbit L.toEquiv δ p := by
    rw [isTopologicalPseudoOrbit_iff]
    intro n
    change dist (L (p n)) (p (n + 1)) < δ (L (p n))
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hn1 : n + 1 ≤ 0 := by omega
      have hLpn : L (p n) = (L ^ (n + 1)) u := by
        simp only [p, hn.le, ite_true]
        rw [add_comm n 1, zpow_add, zpow_one, cle_mul_apply]
      have hpn1 : p (n + 1) = (L ^ (n + 1)) u := by simp only [p, hn1, ite_true]
      rw [hLpn, hpn1, dist_self]
      exact δ.pos _
    · have hp0 : p 0 = u := by simp only [p, le_rfl, ite_true, zpow_zero, cle_one_apply]
      have hp1 : p (0 + 1) = ((1 + c : ℝ) : 𝕜) • L u := by
        have h1 : ¬ ((1 : ℤ) ≤ 0) := by omega
        simp only [p, zero_add, h1, ite_false, zpow_one]
      rw [hp0, hp1, dist_eq_norm]
      have hsub : L u - ((1 + c : ℝ) : 𝕜) • L u = ((-c : ℝ) : 𝕜) • L u := by
        conv_lhs => arg 1; rw [← one_smul 𝕜 (L u)]
        rw [← sub_smul]
        congr 1
        push_cast
        ring
      have hLu_norm : ‖L u‖ = ‖u‖ := (isometry_iff_norm_cle L).mp hL u
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_neg (neg_neg_of_pos hc_pos), neg_neg,
        hLu_norm, hu, mul_one]
      exact hc_lt_δ
    · have hn0 : ¬ (n ≤ 0) := by omega
      have hn1 : ¬ (n + 1 ≤ 0) := by omega
      have hLpn : L (p n) = ((1 + c : ℝ) : 𝕜) • (L ^ (n + 1)) u := by
        simp only [p, hn0, ite_false, map_smul]
        rw [add_comm n 1, zpow_add, zpow_one, cle_mul_apply]
      have hpn1 : p (n + 1) = ((1 + c : ℝ) : 𝕜) • (L ^ (n + 1)) u := by
        simp only [p, hn1, ite_false]
      rw [hLpn, hpn1, dist_self]
      exact δ.pos _
  obtain ⟨z, hz⟩ := hδ p hp_bdd hp_po
  rw [topologicalShadows_iff] at hz
  have hzu_lt : dist z u < ρ / 2 := by
    have h0 := hz 0
    have hp0 : p 0 = u := by simp only [p, le_rfl, ite_true, zpow_zero, cle_one_apply]
    rw [coe_toEquiv_zpow_apply, zpow_zero, cle_one_apply, hp0] at h0
    have hle : ε z ≤ ρ / 2 := by
      dsimp only [ε]
      rw [PositiveContinuousMap.min_apply, PositiveContinuousMap.const_apply]
      exact min_le_right _ _
    exact lt_of_lt_of_le h0 hle
  let w : X := ((1 + c : ℝ) : 𝕜) • u
  by_cases hzw : z = w
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hc_pos
    let n : ℤ := - (kneg j : ℤ)
    have hn_le : n ≤ 0 := by omega
    have hn_shadow := hz n
    rw [coe_toEquiv_zpow_apply] at hn_shadow
    have hpn : p n = vneg j := by simp only [p, hn_le, ite_true, vneg, n]
    have hdist_vneg : dist ((L ^ n) z) (vneg j) = c := by
      dsimp only [vneg, n]
      rw [isometry_dist_zpow hL, hzw]
      dsimp only [w]
      rw [dist_eq_norm]
      conv_lhs => arg 1; arg 2; rw [← one_smul 𝕜 u]
      rw [← sub_smul]
      have hsub : ((1 + c : ℝ) : 𝕜) - 1 = (c : 𝕜) := by push_cast; ring
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos, hu, mul_one]
    have hmem_ball : (L ^ n) z ∈ Metric.closedBall (vneg j) ρ := by
      rw [Metric.mem_closedBall, hdist_vneg]
      linarith
    have hε_le : ε ((L ^ n) z) ≤ 1 / ((j : ℝ) + 3) := by
      have h1 : ε ((L ^ n) z) ≤ (εpos.min εneg) ((L ^ n) z) := by
        dsimp only [ε]
        rw [PositiveContinuousMap.min_apply]
        exact min_le_left _ _
      have h2 : (εpos.min εneg) ((L ^ n) z) ≤ εneg ((L ^ n) z) := by
        rw [PositiveContinuousMap.min_apply]
        exact min_le_right _ _
      exact (h1.trans h2).trans_eq (hεneg j ((L ^ n) z) hmem_ball)
    have hj' : 1 / ((j : ℝ) + 3) < c := by
      have hlt : (j : ℝ) + 1 < (j : ℝ) + 3 := by linarith
      exact (one_div_lt_one_div_of_lt (by positivity) hlt).trans hj
    rw [hpn, hdist_vneg] at hn_shadow
    linarith
  · have hzw_pos : 0 < dist z w := dist_pos.mpr hzw
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hzw_pos
    let n : ℤ := (kpos j : ℤ)
    have hn_not_le : ¬ (n ≤ 0) := by
      dsimp only [n, kpos]
      omega
    have hn_shadow := hz n
    rw [coe_toEquiv_zpow_apply] at hn_shadow
    have hpn : p n = (L ^ n) w := by
      simp only [p, hn_not_le, ite_false, w, map_smul]
    have hdist_vpos : dist ((L ^ n) z) (vpos j) ≤ ρ := by
      dsimp only [vpos, n]
      rw [isometry_dist_zpow hL]
      linarith
    have hmem_ball : (L ^ n) z ∈ Metric.closedBall (vpos j) ρ :=
      Metric.mem_closedBall.mpr hdist_vpos
    have hε_le : ε ((L ^ n) z) ≤ 1 / ((j : ℝ) + 3) := by
      have h1 : ε ((L ^ n) z) ≤ (εpos.min εneg) ((L ^ n) z) := by
        dsimp only [ε]
        rw [PositiveContinuousMap.min_apply]
        exact min_le_left _ _
      have h2 : (εpos.min εneg) ((L ^ n) z) ≤ εpos ((L ^ n) z) := by
        rw [PositiveContinuousMap.min_apply]
        exact min_le_left _ _
      exact (h1.trans h2).trans_eq (hεpos j ((L ^ n) z) hmem_ball)
    have hj' : 1 / ((j : ℝ) + 3) < dist z w := by
      have hlt : (j : ℝ) + 1 < (j : ℝ) + 3 := by linarith
      exact (one_div_lt_one_div_of_lt (by positivity) hlt).trans hj
    rw [hpn, isometry_dist_zpow hL] at hn_shadow
    linarith

/-- No linear isometry `L : X ≃L[𝕜] X` of a nontrivial Banach space over `ℝ` or `ℂ` has the
topological bounded shadowing property. -/
theorem not_hasTopologicalBoundedShadowing_of_isometry {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [Nontrivial X]
    {L : X ≃L[𝕜] X} (hL : Isometry (L : X → X)) :
    ¬ HasTopologicalBoundedShadowing L.toEquiv := fun hs ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let u : X := ((‖v‖ : 𝕜))⁻¹ • v
  have hu : ‖u‖ = 1 := inv_norm_smul_unit hv
  by_cases htb : TotallyBounded (Set.range fun n : ℤ ↦ (L ^ n) u)
  · exact not_hasTopologicalBoundedShadowing_of_totallyBounded_orbit hL hs hu htb
  · exact not_hasTopologicalBoundedShadowing_of_not_totallyBounded_orbit hL hs hu htb

end LinearIsometryObstruction

/-! ### 2. Closed bounded-orbit subspace and expansivity -/

section ClosedBoundedOrbitExpansive

/-- The `𝕜`-linear subspace `E^c` of vectors whose two-sided `L`-orbit is bounded. -/
def boundedOrbitSubmodule {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : X ≃L[𝕜] X) : Submodule 𝕜 X where
  carrier := boundedOrbitSet L.toEquiv
  zero_mem' := by
    rw [mem_boundedOrbitSet_iff, Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply, map_zero, norm_zero]
  add_mem' {x y} hx hy := by
    rw [mem_boundedOrbitSet_iff, Metric.isBounded_iff_subset_closedBall (0 : X)] at hx hy ⊢
    obtain ⟨Cx, hCx⟩ := hx
    obtain ⟨Cy, hCy⟩ := hy
    refine ⟨Cx + Cy, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply, map_add]
    have hx' : ‖(L ^ n) x‖ ≤ Cx := by
      have h := hCx ⟨n, rfl⟩
      dsimp only at h
      rwa [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply] at h
    have hy' : ‖(L ^ n) y‖ ≤ Cy := by
      have h := hCy ⟨n, rfl⟩
      dsimp only at h
      rwa [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply] at h
    exact (norm_add_le _ _).trans (add_le_add hx' hy')
  smul_mem' c {x} hx := by
    rw [mem_boundedOrbitSet_iff, Metric.isBounded_iff_subset_closedBall (0 : X)] at hx ⊢
    obtain ⟨Cx, hCx⟩ := hx
    refine ⟨‖c‖ * Cx, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply, map_smul, norm_smul]
    have hx' : ‖(L ^ n) x‖ ≤ Cx := by
      have h := hCx ⟨n, rfl⟩
      dsimp only at h
      rwa [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply] at h
    exact mul_le_mul_of_nonneg_left hx' (norm_nonneg c)

@[simp, grind =]
theorem mem_boundedOrbitSubmodule_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X ≃L[𝕜] X} {x : X} :
    x ∈ boundedOrbitSubmodule L ↔ x ∈ boundedOrbitSet L.toEquiv := by
  rfl

private lemma orbitNorm_bddAbove {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X ≃L[𝕜] X} (z : boundedOrbitSubmodule L) :
    BddAbove (Set.range fun n : ℤ ↦ ‖(L ^ n) (z : X)‖) := by
  have hz_mem : (z : X) ∈ boundedOrbitSet L.toEquiv := mem_boundedOrbitSubmodule_iff.mp z.2
  obtain ⟨C, hC⟩ :=
    Metric.isBounded_iff_subset_closedBall (0 : X) |>.mp (mem_boundedOrbitSet_iff.mp hz_mem)
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := hC ⟨n, rfl⟩
  dsimp only at h
  rwa [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply] at h

private noncomputable def orbitNormVal {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X ≃L[𝕜] X} (z : boundedOrbitSubmodule L) : ℝ :=
  sSup (Set.range fun n : ℤ ↦ ‖(L ^ n) (z : X)‖)

private lemma coe_norm_le_orbitNormVal {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X ≃L[𝕜] X} (z : boundedOrbitSubmodule L) :
    ‖z‖ ≤ orbitNormVal z := by
  have h0 : ‖(L ^ (0 : ℤ)) (z : X)‖ = ‖z‖ := by
    rw [zpow_zero, cle_one_apply]
    rfl
  rw [← h0]
  exact le_csSup (orbitNorm_bddAbove z) ⟨0, rfl⟩

private lemma orbitNormVal_le_mul_norm {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X ≃L[𝕜] X} {M : ℝ}
    (hM : ∀ n : ℤ, ∀ z : boundedOrbitSubmodule L, ‖(L ^ n) (z : X)‖ ≤ M * ‖z‖)
    (z : boundedOrbitSubmodule L) :
    orbitNormVal z ≤ M * ‖z‖ := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact hM n z

@[ext]
private structure OrbitNormVec {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) where
  val : boundedOrbitSubmodule L

@[instance_reducible]
private instance instZeroOrbitNormVec {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) : Zero (OrbitNormVec L) :=
  ⟨⟨0⟩⟩

@[instance_reducible]
private instance instAddOrbitNormVec {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) : Add (OrbitNormVec L) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

@[instance_reducible]
private instance instNegOrbitNormVec {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) : Neg (OrbitNormVec L) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

@[instance_reducible]
private instance instSubOrbitNormVec {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) : Sub (OrbitNormVec L) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[instance_reducible]
private noncomputable instance instAddCommGroupOrbitNormVec {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) :
    AddCommGroup (OrbitNormVec L) where
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zero_add x := OrbitNormVec.ext (zero_add x.val)
  add_zero x := OrbitNormVec.ext (add_zero x.val)
  nsmul_zero x := OrbitNormVec.ext (zero_nsmul x.val)
  nsmul_succ n x := OrbitNormVec.ext (succ_nsmul x.val n)
  zsmul_zero' x := OrbitNormVec.ext (zero_zsmul x.val)
  zsmul_succ' n x := OrbitNormVec.ext <| by
    change (n.succ : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := OrbitNormVec.ext <| by
    change Int.negSucc n • x.val = -((n.succ : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel x := OrbitNormVec.ext (neg_add_cancel x.val)
  add_comm x y := OrbitNormVec.ext (add_comm x.val y.val)
  add_assoc x y z := OrbitNormVec.ext (add_assoc x.val y.val z.val)
  sub_eq_add_neg x y := OrbitNormVec.ext (sub_eq_add_neg x.val y.val)

private noncomputable def orbitAddGroupNorm {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) : AddGroupNorm (OrbitNormVec L) where
  toFun z := orbitNormVal z.val
  map_zero' := by
    have hr : (Set.range fun n : ℤ ↦ ‖(L ^ n) (0 : X)‖) = {0} := by
      ext r
      simp only [Set.mem_range, map_zero, norm_zero, Set.mem_singleton_iff, exists_const, eq_comm]
    change orbitNormVal (0 : boundedOrbitSubmodule L) = 0
    simp only [orbitNormVal, ZeroMemClass.coe_zero, hr, csSup_singleton]
  add_le' x y := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    change ‖(L ^ n) ((x.val : X) + (y.val : X))‖ ≤ orbitNormVal x.val + orbitNormVal y.val
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (orbitNorm_bddAbove x.val) ⟨n, rfl⟩)
      (le_csSup (orbitNorm_bddAbove y.val) ⟨n, rfl⟩))
  neg' x := by
    change orbitNormVal (-x.val) = orbitNormVal x.val
    dsimp only [orbitNormVal]
    congr 1
    ext r
    change (∃ n : ℤ, ‖(L ^ n) (-(x.val : X))‖ = r) ↔ ∃ n : ℤ, ‖(L ^ n) (x.val : X)‖ = r
    simp only [map_neg, norm_neg]
  eq_zero_of_map_eq_zero' x hx := by
    have hle := coe_norm_le_orbitNormVal x.val
    change orbitNormVal x.val = 0 at hx
    have hx0 : x.val = 0 := norm_le_zero_iff.mp (by linarith)
    exact OrbitNormVec.ext hx0

@[instance_reducible]
private noncomputable instance instNormedAddCommGroupOrbitNormVec {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) :
    NormedAddCommGroup (OrbitNormVec L) :=
  (orbitAddGroupNorm L).toNormedAddCommGroup

private lemma orbitNormVec_norm_eq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X ≃L[𝕜] X} (x : OrbitNormVec L) :
    ‖x‖ = orbitNormVal x.val :=
  rfl

private lemma orbitNormVec_dist_eq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X ≃L[𝕜] X} (x y : OrbitNormVec L) :
    dist x y = orbitNormVal (x.val - y.val) := by
  rw [dist_eq_norm, orbitNormVec_norm_eq]
  rfl

@[instance_reducible]
private noncomputable instance instNormedSpaceOrbitNormVec {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (L : X ≃L[𝕜] X) :
    NormedSpace 𝕜 (OrbitNormVec L) where
  smul c x := ⟨c • x.val⟩
  one_smul x := OrbitNormVec.ext (one_smul 𝕜 x.val)
  mul_smul a b x := OrbitNormVec.ext (mul_smul a b x.val)
  smul_zero a := OrbitNormVec.ext (smul_zero a)
  smul_add a x y := OrbitNormVec.ext (smul_add a x.val y.val)
  add_smul a b x := OrbitNormVec.ext (add_smul a b x.val)
  zero_smul x := OrbitNormVec.ext (zero_smul 𝕜 x.val)
  norm_smul_le c x := by
    rw [orbitNormVec_norm_eq, orbitNormVec_norm_eq]
    change orbitNormVal (c • x.val) ≤ ‖c‖ * orbitNormVal x.val
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    change ‖(L ^ n) (c • (x.val : X))‖ ≤ ‖c‖ * orbitNormVal x.val
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (orbitNorm_bddAbove x.val) ⟨n, rfl⟩) (norm_nonneg c)

private lemma completeSpace_orbitNormVec {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {L : X ≃L[𝕜] X}
    (hcl : IsClosed (boundedOrbitSet L.toEquiv)) {M : ℝ} (hM_pos : 0 < M)
    (hM_bound : ∀ n : ℤ, ∀ z : boundedOrbitSubmodule L, ‖(L ^ n) (z : X)‖ ≤ M * ‖z‖) :
    CompleteSpace (OrbitNormVec L) := by
  have hcl_sub : IsClosed (boundedOrbitSubmodule L : Set X) := by
    have heq : (boundedOrbitSubmodule L : Set X) = boundedOrbitSet L.toEquiv := by
      ext x
      exact mem_boundedOrbitSubmodule_iff
    rwa [heq]
  have hcomp_sub : CompleteSpace (boundedOrbitSubmodule L) := hcl_sub.completeSpace_coe
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hle : dist (u m).val (u n).val ≤ dist (u m) (u n) := by
      rw [dist_eq_norm, orbitNormVec_dist_eq]
      exact coe_norm_le_orbitNormVal ((u m).val - (u n).val)
    exact lt_of_le_of_lt hle (hK m hm n hn)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨z⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz (ε / M) (div_pos hε hM_pos)
  refine ⟨K, fun n hn ↦ ?_⟩
  have hle : dist (u n) ⟨z⟩ ≤ M * dist (u n).val z := by
    rw [orbitNormVec_dist_eq, dist_eq_norm]
    exact orbitNormVal_le_mul_norm hM_bound ((u n).val - z)
  have hlt : M * dist (u n).val z < M * (ε / M) := mul_lt_mul_of_pos_left (hK n hn) hM_pos
  rw [mul_div_cancel₀ _ hM_pos.ne'] at hlt
  exact lt_of_le_of_lt hle hlt

/-- If `L : X ≃L[𝕜] X` is a continuous linear automorphism on a Banach space over `ℝ` or `ℂ` with
the topological shadowing property and its bounded-orbit locus `boundedOrbitSet L.toEquiv` is
closed, then `boundedOrbitSubmodule L = ⊥`. -/
theorem boundedOrbitSubmodule_eq_bot_of_hasTopologicalShadowing {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {L : X ≃L[𝕜] X} (hs : HasTopologicalShadowing L.toEquiv)
    (hcl : IsClosed (boundedOrbitSet L.toEquiv)) :
    boundedOrbitSubmodule L = ⊥ := by
  by_contra hne
  change boundedOrbitSubmodule L ≠ ⊥ at hne
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne
  have hnt_orb : Nontrivial (OrbitNormVec L) :=
    ⟨⟨⟨⟨x₀, hx₀_mem⟩⟩, 0, fun h ↦ hx₀_ne (congrArg Subtype.val (congrArg OrbitNormVec.val h))⟩⟩
  have hcl_sub : IsClosed (boundedOrbitSubmodule L : Set X) := by
    have heq : (boundedOrbitSubmodule L : Set X) = boundedOrbitSet L.toEquiv := by
      ext x
      exact mem_boundedOrbitSubmodule_iff
    rwa [heq]
  have hcomp_sub : CompleteSpace (boundedOrbitSubmodule L) := hcl_sub.completeSpace_coe
  let Tfam : ℤ → (boundedOrbitSubmodule L →L[𝕜] X) := fun n ↦
    ((L ^ n : X ≃L[𝕜] X) : X →L[𝕜] X).comp (boundedOrbitSubmodule L).subtypeL
  have hpt_bdd : ∀ z : boundedOrbitSubmodule L, ∃ C : ℝ, ∀ n : ℤ, ‖Tfam n z‖ ≤ C := by
    intro z
    have hz_mem : (z : X) ∈ boundedOrbitSet L.toEquiv := mem_boundedOrbitSubmodule_iff.mp z.2
    obtain ⟨C, hC⟩ :=
      Metric.isBounded_iff_subset_closedBall (0 : X) |>.mp (mem_boundedOrbitSet_iff.mp hz_mem)
    refine ⟨C, fun n ↦ ?_⟩
    have h := hC ⟨n, rfl⟩
    dsimp only at h
    rwa [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply] at h
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus hpt_bdd
  let M : ℝ := Max.max M₀ 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  have hM_bound : ∀ n : ℤ, ∀ z : boundedOrbitSubmodule L, ‖(L ^ n) (z : X)‖ ≤ M * ‖z‖ := by
    intro n z
    have h1 : ‖Tfam n z‖ ≤ ‖Tfam n‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖Tfam n‖ ≤ M := (hM₀ n).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
  have hcomp_orb : CompleteSpace (OrbitNormVec L) :=
    completeSpace_orbitNormVec hcl hM_pos hM_bound
  have hmaps_fwd : ∀ z : boundedOrbitSubmodule L, L z.1 ∈ boundedOrbitSubmodule L := fun z ↦
    mem_boundedOrbitSubmodule_iff.mpr
      (mapsTo_boundedOrbitSet L.toEquiv (mem_boundedOrbitSubmodule_iff.mp z.2))
  have hmaps_bwd : ∀ z : boundedOrbitSubmodule L, L.symm z.1 ∈ boundedOrbitSubmodule L := fun z ↦
    mem_boundedOrbitSubmodule_iff.mpr
      (mapsTo_symm_boundedOrbitSet L.toEquiv (mem_boundedOrbitSubmodule_iff.mp z.2))
  let Q : OrbitNormVec L ≃L[𝕜] OrbitNormVec L :=
    { toFun := fun z ↦ ⟨⟨L z.val.1, hmaps_fwd z.val⟩⟩
      invFun := fun z ↦ ⟨⟨L.symm z.val.1, hmaps_bwd z.val⟩⟩
      left_inv := fun z ↦ OrbitNormVec.ext (Subtype.ext (L.symm_apply_apply _))
      right_inv := fun z ↦ OrbitNormVec.ext (Subtype.ext (L.apply_symm_apply _))
      map_add' := fun x y ↦ OrbitNormVec.ext (Subtype.ext (L.map_add _ _))
      map_smul' := fun c x ↦ OrbitNormVec.ext (Subtype.ext (L.map_smul _ _))
      continuous_toFun := by
        let fAdd : OrbitNormVec L →+ OrbitNormVec L :=
          { toFun := fun z ↦ ⟨⟨L z.val.1, hmaps_fwd z.val⟩⟩
            map_zero' := OrbitNormVec.ext (Subtype.ext L.map_zero)
            map_add' := fun x y ↦ OrbitNormVec.ext (Subtype.ext (L.map_add _ _)) }
        refine AddMonoidHomClass.continuous_of_bound fAdd 1 fun z ↦ ?_
        rw [one_mul, orbitNormVec_norm_eq, orbitNormVec_norm_eq]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨n, rfl⟩
        have hpow : (L ^ n) (L z.val.1) = (L ^ (n + 1)) (z.val : X) := by
          rw [zpow_add, zpow_one, cle_mul_apply]
        change ‖(L ^ n) (L z.val.1)‖ ≤ orbitNormVal z.val
        rw [hpow]
        exact le_csSup (orbitNorm_bddAbove z.val) ⟨n + 1, rfl⟩
      continuous_invFun := by
        let gAdd : OrbitNormVec L →+ OrbitNormVec L :=
          { toFun := fun z ↦ ⟨⟨L.symm z.val.1, hmaps_bwd z.val⟩⟩
            map_zero' := OrbitNormVec.ext (Subtype.ext L.symm.map_zero)
            map_add' := fun x y ↦ OrbitNormVec.ext (Subtype.ext (L.symm.map_add _ _)) }
        refine AddMonoidHomClass.continuous_of_bound gAdd 1 fun z ↦ ?_
        rw [one_mul, orbitNormVec_norm_eq, orbitNormVec_norm_eq]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨n, rfl⟩
        have hpow : (L ^ n) (L.symm z.val.1) = (L ^ (n - 1)) (z.val : X) := by
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, cle_mul_apply]
          rfl
        change ‖(L ^ n) (L.symm z.val.1)‖ ≤ orbitNormVal z.val
        rw [hpow]
        exact le_csSup (orbitNorm_bddAbove z.val) ⟨n - 1, rfl⟩ }
  have hQ_isom : Isometry (Q : OrbitNormVec L → OrbitNormVec L) := by
    rw [isometry_iff_norm_cle]
    intro z
    rw [orbitNormVec_norm_eq, orbitNormVec_norm_eq]
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      have hpow : (L ^ n) (L z.val.1) = (L ^ (n + 1)) (z.val : X) := by
        rw [zpow_add, zpow_one, cle_mul_apply]
      change ‖(L ^ n) (L z.val.1)‖ ≤ orbitNormVal z.val
      rw [hpow]
      exact le_csSup (orbitNorm_bddAbove z.val) ⟨n + 1, rfl⟩
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      have hpow : (L ^ n) (z.val : X) = (L ^ (n - 1)) (L z.val.1) := by
        have hsub : n - 1 + 1 = n := by omega
        conv_lhs => rw [← hsub, zpow_add, zpow_one, cle_mul_apply]
      change ‖(L ^ n) (z.val : X)‖ ≤ orbitNormVal ⟨L z.val.1, hmaps_fwd z.val⟩
      rw [hpow]
      exact le_csSup (orbitNorm_bddAbove _) ⟨n - 1, rfl⟩
  let H : boundedOrbitSet L.toEquiv ≃ OrbitNormVec L :=
    { toFun := fun z ↦ ⟨⟨z.1, mem_boundedOrbitSubmodule_iff.mpr z.2⟩⟩
      invFun := fun z ↦ ⟨z.val.1, mem_boundedOrbitSubmodule_iff.mp z.val.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hH_lip : IsLipeomorphism H := by
    rw [isLipeomorphism_iff]
    let Mnn : ℝ≥0 := ⟨M, hM_pos.le⟩
    refine ⟨⟨Mnn, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩,
      ⟨1, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩⟩
    · rw [orbitNormVec_dist_eq]
      let dx : boundedOrbitSubmodule L := ⟨x.1, mem_boundedOrbitSubmodule_iff.mpr x.2⟩
      let dy : boundedOrbitSubmodule L := ⟨y.1, mem_boundedOrbitSubmodule_iff.mpr y.2⟩
      have hdist : ‖dx - dy‖ = dist x y := by
        change ‖(x : X) - (y : X)‖ = dist (x : X) (y : X)
        rw [dist_eq_norm]
      change orbitNormVal (dx - dy) ≤ M * dist x y
      rw [← hdist]
      exact orbitNormVal_le_mul_norm hM_bound (dx - dy)
    · rw [NNReal.coe_one, one_mul, orbitNormVec_dist_eq]
      change dist (x.val : X) (y.val : X) ≤ orbitNormVal (x.val - y.val)
      rw [dist_eq_norm]
      exact coe_norm_le_orbitNormVal (x.val - y.val)
  have hP_bs : HasTopologicalBoundedShadowing (boundedOrbitRestrict L.toHomeomorph).toEquiv :=
    (HasTopologicalShadowing.hasTopologicalBoundedShadowing hs).restrict_boundedOrbitSet hcl
  have hQ_bs : HasTopologicalBoundedShadowing Q.toEquiv := by
    have hconj_eq :
        ((H.symm.trans (boundedOrbitRestrict L.toHomeomorph).toEquiv).trans H) = Q.toEquiv := by
      apply Equiv.ext
      intro z
      apply OrbitNormVec.ext
      apply Subtype.ext
      exact coe_boundedOrbitRestrict_apply L.toHomeomorph (H.symm z)
    rw [← hconj_eq]
    exact hP_bs.conj_of_isLipeomorphism hH_lip
  exact not_hasTopologicalBoundedShadowing_of_isometry hQ_isom hQ_bs

/-- If `L : X ≃L[𝕜] X` is a continuous linear automorphism on a Banach space over `ℝ` or `ℂ` with
the topological shadowing property and its bounded-orbit locus `boundedOrbitSet L.toEquiv` is
closed, then `L` is expansive (`Dynamics.IsExpansiveCLM L`). -/
theorem isExpansiveCLM_of_hasTopologicalShadowing {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {L : X ≃L[𝕜] X} (hs : HasTopologicalShadowing L.toEquiv)
    (hcl : IsClosed (boundedOrbitSet L.toEquiv)) :
    IsExpansiveCLM L := by
  rw [isExpansiveCLM_iff_forall_norm_eq_one]
  have hbot : boundedOrbitSubmodule L = ⊥ :=
    boundedOrbitSubmodule_eq_bot_of_hasTopologicalShadowing hs hcl
  intro x hx1
  by_contra! hlt
  have hx_mem : x ∈ boundedOrbitSubmodule L := by
    rw [mem_boundedOrbitSubmodule_iff, mem_boundedOrbitSet_iff,
      Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(L.toEquiv ^ n) x‖ ≤ 2
    rw [coe_toEquiv_zpow_apply]
    exact (hlt n).le
  rw [hbot, Submodule.mem_bot] at hx_mem
  rw [hx_mem, norm_zero] at hx1
  exact zero_ne_one hx1

end ClosedBoundedOrbitExpansive

end Papers.arxiv_2608_12862
