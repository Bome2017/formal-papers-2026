module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08706.Defs

import CslibFrontier.Probability.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08706.BallCarving
import Papers.arxiv_2608_08706.Mazur

/-!
# Capped Probabilistic Decompositions in `ℓ_p` (`arXiv:2608.08706`, Theorem 4.5)

This module proves **Theorem 4.5** (`\label{thm:lp-capped}`, `main.tex:564-568`, citing
`[KPS25, Remark 1.6]`) unconditionally under standard Lean axioms (the Case-1 counterexample
showing that the literal unbounded-`t` statement requires `t = O(log n)` is proved in
`LpReduction.lean`):

* **Finite Geometric MPX Decomposition** (`exists_mpx_decomp`):
  Elementary `PMF`-based truncated geometric exponential start-time clustering on any finite
  metric space.
* **Partition Refinement** (`exists_refine_decomp`):
  Refining a `PMF` over `Finpartition`s by applying a per-cluster decomposition to every part.
* **Repaired Theorem 4.5** (`lp_capped_decomp`):
  For every `2 < p < ∞` and `c > 0`, there exists `C ≥ 1` such that every `n`-point subset
  `X ⊂ ℓ_p^d` (`n ≥ 2`) admits a `(C √t, n^{-1/t})`-capped decomposition for all
  `1 ≤ t ≤ c log n` (constructed unconditionally via MPX initialization + iterative diameter
  halving via the Mazur map `mazur_embedding`, Johnson–Lindenstrauss
  `Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc`, and Euclidean ball carving
  `exists_l2_ball_carving_decomp`).
  The companion Case-1 disproof (`not_lp_capped_decomp_unbounded_t`) and Theorem 4.3
  (`lp_spanner_from_l2_spanner`) live in `LpReduction.lean`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_08706

/-! ### 1. Finite Geometric MPX Decomposition -/

section MPXDecomp

/-- Partition of `Finset.univ : Finset X` into nonempty fibers of a function `f : X → α`. -/
private noncomputable def fiberFinpartition {X α : Type*} [DecidableEq X] [Fintype X]
    (f : X → α) : Finpartition (Finset.univ : Finset X) := by
  classical
  exact
    { parts := (Finset.univ.image f).image fun a ↦ Finset.univ.filter fun x ↦ f x = a
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        rcases Finset.mem_image.mp hA with ⟨a, -, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨b, -, rfl⟩
        have hab : a ≠ b := fun h ↦ hAB (by rw [h])
        refine Finset.disjoint_left.mpr fun x hxA hxB ↦ hab ?_
        exact (Finset.mem_filter.mp hxA).2.symm.trans (Finset.mem_filter.mp hxB).2
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, id_eq, iff_true]
        exact ⟨Finset.univ.filter (fun y ↦ f y = f x),
          ⟨f x, ⟨x, trivial, rfl⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      bot_notMem := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro a ha hEq
        rcases ha with ⟨x, -, rfl⟩
        have hx : x ∈ Finset.univ.filter (fun y ↦ f y = f x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [hEq] at hx
        exact Finset.notMem_empty x hx }

private lemma samePart_fiberFinpartition {X α : Type*} [DecidableEq X] [Fintype X]
    (f : X → α) (x y : X) :
    SamePart (fiberFinpartition f) x y ↔ f x = f y := by
  classical
  rw [samePart_iff]
  simp only [fiberFinpartition, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, -, rfl⟩, hx, hy⟩
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  · intro hEq
    exact ⟨Finset.univ.filter (fun z ↦ f z = f x),
      ⟨f x, ⟨x, Finset.mem_univ x, rfl⟩, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩⟩

/-- Truncated geometric distribution on `Fin (M + 1)`:
`p(j) = (1 - q) q^j` for `j < M`, and `p(M) = q^M`. -/
private noncomputable def truncGeomWeight (M : ℕ) (q : ℝ) (j : Fin (M + 1)) : ℝ :=
  if j.val < M then (1 - q) * q ^ j.val else q ^ M

private lemma truncGeomWeight_nonneg {M : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (j : Fin (M + 1)) : 0 ≤ truncGeomWeight M q j := by
  unfold truncGeomWeight
  split_ifs
  · exact mul_nonneg (by linarith) (pow_nonneg hq0 _)
  · exact pow_nonneg hq0 _

private lemma sum_truncGeomWeight (M : ℕ) (q : ℝ) :
    ∑ j : Fin (M + 1), truncGeomWeight M q j = 1 := by
  induction M with
  | zero =>
    simp [truncGeomWeight]
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : truncGeomWeight (M + 1) q (Fin.last (M + 1)) = q ^ (M + 1) := by
      simp [truncGeomWeight]
    have hinit : ∑ i : Fin (M + 1), truncGeomWeight (M + 1) q i.castSucc =
        ∑ i : Fin (M + 1), (1 - q) * q ^ i.val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [truncGeomWeight, i.isLt]
    have hsplit : ∑ i : Fin (M + 1), truncGeomWeight M q i =
        (∑ i : Fin M, (1 - q) * q ^ i.val) + q ^ M := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [truncGeomWeight, i.isLt]
      · simp [truncGeomWeight]
    rw [hlast, hinit, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hhead : ∑ i : Fin M, (1 - q) * q ^ i.val = 1 - q ^ M := by linarith
    rw [hhead, pow_succ]
    ring

/-- **Finite Geometric MPX Decomposition**:
On any nonempty finite metric space `X` with `r > 0`, `M ≥ 2`, and `0 < q < 1`, there exists a
`PMF` over `Finpartition (Finset.univ : Finset X)` whose clusters all have diameter `≤ 4 r M` and
whose co-clustering probability for every `x, y` with `dist x y ≤ r` is at least
`q² (1 - |X| q^{M - 1})`. -/
theorem exists_mpx_decomp {X : Type*} [MetricSpace X] [DecidableEq X] [Fintype X]
    (hX : Nonempty X) {r q : ℝ} (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ D : PMF (Finpartition (Finset.univ : Finset X)),
      (∀ P ∈ D.support, IsBoundedDiamPartition P (4 * r * (M : ℝ))) ∧
      (∀ x y : X, dist x y ≤ r →
        q ^ 2 * (1 - (Fintype.card X : ℝ) * q ^ (M - 1)) ≤ samePartProb D x y) := by
  classical
  -- Product distribution over shift vectors `k : X → Fin (M + 1)`.
  let w : (X → Fin (M + 1)) → ℝ := fun k ↦ ∏ z : X, truncGeomWeight M q (k z)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦
    Finset.prod_nonneg fun z _ ↦ truncGeomWeight_nonneg hq0.le hq1.le (k z)
  have hw_sum : ∑ k : X → Fin (M + 1), w k = 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum fun _ j ↦ truncGeomWeight M q j]
    simp [sum_truncGeomWeight]
  let p_enn : (X → Fin (M + 1)) → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w k)
  have hp_sum : ∑ k : X → Fin (M + 1), p_enn k = 1 := by
    dsimp only [p_enn]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nn k), hw_sum, ENNReal.ofReal_one]
  let Dk : PMF (X → Fin (M + 1)) := ⟨p_enn, hp_sum ▸ hasSum_fintype p_enn⟩
  -- Deterministic center assignment `center k x` minimizing `dist x z - 2 r k(z)`.
  let score : (X → Fin (M + 1)) → X → X → ℝ := fun k x z ↦ dist x z - 2 * r * ((k z).val : ℝ)
  have hmin_exists : ∀ (k : X → Fin (M + 1)) (x : X),
      ∃ z₀ : X, ∀ z : X, score k x z₀ ≤ score k x z := fun k x ↦ by
    obtain ⟨z₀, -, hz₀⟩ :=
      Finset.exists_min_image (Finset.univ : Finset X) (score k x) Finset.univ_nonempty
    exact ⟨z₀, fun z ↦ hz₀ z (Finset.mem_univ z)⟩
  let center : (X → Fin (M + 1)) → X → X := fun k x ↦ (hmin_exists k x).choose
  have hcenter_min : ∀ k x z, score k x (center k x) ≤ score k x z :=
    fun k x z ↦ (hmin_exists k x).choose_spec z
  let partOf : (X → Fin (M + 1)) → Finpartition (Finset.univ : Finset X) :=
    fun k ↦ fiberFinpartition (center k)
  let D : PMF (Finpartition (Finset.univ : Finset X)) := PMF.map partOf Dk
  refine ⟨D, ?_, ?_⟩
  · -- Diameter bound `≤ 4 * r * M` on every partition `partOf k`.
    intro P hP
    rw [PMF.mem_support_map_iff] at hP
    obtain ⟨k, -, rfl⟩ := hP
    rw [isBoundedDiamPartition_iff]
    intro C hC x hx y hy
    have hsame : SamePart (partOf k) x y := samePart_iff.mpr ⟨C, hC, hx, hy⟩
    have hceq : center k x = center k y := (samePart_fiberFinpartition (center k) x y).mp hsame
    have hdist_c : ∀ u : X, dist u (center k u) ≤ 2 * r * (M : ℝ) := fun u ↦ by
      have h1 := hcenter_min k u u
      dsimp only [score] at h1
      rw [dist_self] at h1
      have hkM : ((k (center k u)).val : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (k (center k u)).isLt
      have hku_nn : (0 : ℝ) ≤ ((k u).val : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h1 := hdist_c x
    have h2 := hdist_c y
    rw [← hceq] at h2
    rw [dist_comm] at h2
    linarith [dist_triangle x (center k x) y]
  · -- Co-clustering lower bound for `dist x y ≤ r`.
    intro x y hxy
    let good : Finset (X → Fin (M + 1)) :=
      Finset.univ.filter fun k ↦ ∀ z : X, (k z).val + 2 ≤ M
    -- Step A: `1 - |X| q^{M - 1} ≤ ∑_{k ∈ good} w k`.
    have hgood_mass : 1 - (Fintype.card X : ℝ) * q ^ (M - 1) ≤ ∑ k ∈ good, w k := by
      let bad : Finset (X → Fin (M + 1)) := Finset.univ \ good
      have hsplit : ∑ k ∈ good, w k + ∑ k ∈ bad, w k = 1 := by
        dsimp only [bad]
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ good), hw_sum]
      have hbad_sub : bad ⊆ Finset.univ.biUnion
          (fun z : X ↦ Finset.univ.filter fun k : X → Fin (M + 1) ↦ M < (k z).val + 2) := by
        intro k hk
        have hnot : ¬ ∀ z : X, (k z).val + 2 ≤ M := by
          simpa [bad, good] using hk
        push Not at hnot
        obtain ⟨z, hz⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hz⟩⟩
      have hsingle_bad : ∀ z : X,
          ∑ k ∈ Finset.univ.filter (fun k : X → Fin (M + 1) ↦ M < (k z).val + 2), w k =
            q ^ (M - 1) := by
        intro z
        let e : (X → Fin (M + 1)) ≃
            (Fin (M + 1) × ({u : X // u ≠ z} → Fin (M + 1))) :=
          { toFun := fun k ↦ (k z, fun u ↦ k u.val)
            invFun := fun ⟨jz, rest⟩ u ↦ if hu : u = z then jz else rest ⟨u, hu⟩
            left_inv := fun k ↦ funext fun u ↦ by by_cases hu : u = z <;> simp [hu]
            right_inv := fun ⟨jz, rest⟩ ↦
              Prod.ext (by simp) (funext fun u ↦ by simp [u.property]) }
        have hfilt_eq :
            ∑ k ∈ Finset.univ.filter (fun k : X → Fin (M + 1) ↦ M < (k z).val + 2), w k =
              ∑ p : Fin (M + 1) × ({u : X // u ≠ z} → Fin (M + 1)),
                if M < p.1.val + 2 then
                  truncGeomWeight M q p.1 * ∏ u : {u : X // u ≠ z}, truncGeomWeight M q (p.2 u)
                else 0 := by
          rw [Finset.sum_filter]
          refine Fintype.sum_equiv e _ _ fun k ↦ ?_
          dsimp only [e, Equiv.coe_fn_mk]
          split_ifs with hcond
          · dsimp only [w]
            rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ truncGeomWeight M q (k u))
              (Finset.mem_univ z)]
            congr 1
            refine Finset.prod_bij (fun u _ ↦ ⟨u, ?_⟩) ?_ ?_ ?_ ?_
            · exact Finset.ne_of_mem_erase ‹_›
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro ⟨u, hu⟩ _; exact ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, rfl⟩
            · intro _ _; rfl
          · rfl
        rw [hfilt_eq, Fintype.sum_prod_type]
        have hinner : ∀ j : Fin (M + 1),
            ∑ rest : {u : X // u ≠ z} → Fin (M + 1),
              (if M < j.val + 2 then
                truncGeomWeight M q j * ∏ u : {u : X // u ≠ z}, truncGeomWeight M q (rest u)
              else 0) =
            if M < j.val + 2 then truncGeomWeight M q j else 0 := by
          intro j
          split_ifs with hj
          · rw [← Finset.mul_sum, ← Fintype.prod_sum fun _ a ↦ truncGeomWeight M q a]
            simp [sum_truncGeomWeight]
          · simp
        simp_rw [hinner]
        -- Only `j.val = M - 1` and `j.val = M` satisfy `M < j.val + 2`.
        let j₁ : Fin (M + 1) := ⟨M - 1, by omega⟩
        let j₂ : Fin (M + 1) := ⟨M, by omega⟩
        have hjne : j₁ ≠ j₂ := by
          intro hEq; have := congrArg Fin.val hEq; dsimp only [j₁, j₂] at this; omega
        have hsum2 : ∑ j : Fin (M + 1), (if M < j.val + 2 then truncGeomWeight M q j else 0) =
            truncGeomWeight M q j₁ + truncGeomWeight M q j₂ := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun j : Fin (M + 1) ↦ M < j.val + 2) = {j₁, j₂} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
            omega
          rw [hfilt, Finset.sum_pair hjne]
        rw [hsum2]
        have h1 : truncGeomWeight M q j₁ = (1 - q) * q ^ (M - 1) := by
          simp [truncGeomWeight, j₁, show M - 1 < M by omega]
        have h2 : truncGeomWeight M q j₂ = q ^ M := by
          simp [truncGeomWeight, j₂]
        have hqM : q ^ M = q ^ (M - 1) * q := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega]
          rw [pow_succ]
        rw [h1, h2, hqM]
        ring
      have hbad_le : ∑ k ∈ bad, w k ≤ (Fintype.card X : ℝ) * q ^ (M - 1) := by
        let B : X → Finset (X → Fin (M + 1)) := fun z ↦
          Finset.univ.filter fun k : X → Fin (M + 1) ↦ M < (k z).val + 2
        have hbiUnion_le : ∀ S : Finset X, ∑ k ∈ S.biUnion B, w k ≤ ∑ z ∈ S, ∑ k ∈ B z, w k := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hunion : ∑ k ∈ B a ∪ s.biUnion B, w k ≤
                (∑ k ∈ B a, w k) + ∑ k ∈ s.biUnion B, w k := by
              rw [← Finset.sum_union_inter]
              have hnn : 0 ≤ ∑ k ∈ B a ∩ s.biUnion B, w k := Finset.sum_nonneg fun _ _ ↦ hw_nn _
              linarith
            linarith
        calc
          ∑ k ∈ bad, w k ≤ ∑ k ∈ Finset.univ.biUnion B, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ ↦ hw_nn _
          _ ≤ ∑ z : X, ∑ k ∈ B z, w k := hbiUnion_le Finset.univ
          _ = ∑ _z : X, q ^ (M - 1) := Finset.sum_congr rfl fun z _ ↦ hsingle_bad z
          _ = (Fintype.card X : ℝ) * q ^ (M - 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    -- Step B: Injective shift `Φ : good → {k | center k x = center k y}` boosting `center k x`.
    let Φ : (X → Fin (M + 1)) → (X → Fin (M + 1)) := fun k ↦
      if hk : k ∈ good then
        Function.update k (center k x)
          ⟨(k (center k x)).val + 2, by
            have := (Finset.mem_filter.mp hk).2 (center k x); omega⟩
      else k
    have hΦ_center : ∀ k ∈ good, center (Φ k) x = center k x ∧ center (Φ k) y = center k x := by
      intro k hk
      let z₀ : X := center k x
      have hz₀_lt : (k z₀).val + 2 < M + 1 := by
        have := (Finset.mem_filter.mp hk).2 z₀; omega
      have hΦ_eq : Φ k = Function.update k z₀ ⟨(k z₀).val + 2, hz₀_lt⟩ := by
        simp [Φ, hk, z₀]
      have huniq_x : ∀ z : X, z ≠ z₀ → score (Φ k) x z₀ < score (Φ k) x z := by
        intro z hzne
        have hmin := hcenter_min k x z
        dsimp only [score] at hmin ⊢
        rw [hΦ_eq, Function.update_self, Function.update_of_ne hzne]
        simp only [Nat.cast_add, Nat.cast_ofNat]
        linarith
      have huniq_y : ∀ z : X, z ≠ z₀ → score (Φ k) y z₀ < score (Φ k) y z := by
        intro z hzne
        have hmin := hcenter_min k x z
        dsimp only [score] at hmin ⊢
        rw [hΦ_eq, Function.update_self, Function.update_of_ne hzne]
        simp only [Nat.cast_add, Nat.cast_ofNat]
        have htri1 : dist y z₀ ≤ dist y x + dist x z₀ := dist_triangle y x z₀
        have htri2 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
        rw [dist_comm y x] at htri1
        linarith
      constructor
      · by_contra hne
        linarith [huniq_x (center (Φ k) x) hne, hcenter_min (Φ k) x z₀]
      · by_contra hne
        linarith [huniq_y (center (Φ k) y) hne, hcenter_min (Φ k) y z₀]
    have hΦ_inj : Set.InjOn Φ (good : Set (X → Fin (M + 1))) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      have hk₁' : k₁ ∈ good := Finset.mem_coe.mp hk₁
      have hk₂' : k₂ ∈ good := Finset.mem_coe.mp hk₂
      have hc_eq : center k₁ x = center k₂ x := by
        rw [← (hΦ_center k₁ hk₁').1, hEq, (hΦ_center k₂ hk₂').1]
      have hval_Φ : ∀ (k : X → Fin (M + 1)) (hk : k ∈ good) (u : X),
          (Φ k u).val = if u = center k x then (k u).val + 2 else (k u).val := fun k hk u ↦ by
        simp only [Φ, hk, ↓reduceDIte]
        by_cases hu : u = center k x
        · subst hu; simp
        · simp [hu]
      funext u
      have hv := congrArg Fin.val (congrFun hEq u)
      rw [hval_Φ k₁ hk₁' u, hval_Φ k₂ hk₂' u, ← hc_eq] at hv
      by_cases huz : u = center k₁ x
      · subst huz
        simp only [↓reduceIte] at hv
        exact Fin.ext (by omega)
      · simp only [huz, ↓reduceIte] at hv
        exact Fin.ext hv
    have hΦ_weight : ∀ k ∈ good, q ^ 2 * w k ≤ w (Φ k) := by
      intro k hk
      let z₀ : X := center k x
      have hz₀_le : (k z₀).val + 2 ≤ M := (Finset.mem_filter.mp hk).2 z₀
      have hz₀_lt : (k z₀).val + 2 < M + 1 := by omega
      have hΦ_eq : Φ k = Function.update k z₀ ⟨(k z₀).val + 2, hz₀_lt⟩ := by
        simp [Φ, hk, z₀]
      dsimp only [w]
      rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ truncGeomWeight M q (k u))
        (Finset.mem_univ z₀),
        ← Finset.mul_prod_erase Finset.univ (fun u ↦ truncGeomWeight M q (Φ k u))
          (Finset.mem_univ z₀)]
      have hrest_eq : ∏ u ∈ Finset.univ.erase z₀, truncGeomWeight M q (Φ k u) =
          ∏ u ∈ Finset.univ.erase z₀, truncGeomWeight M q (k u) :=
        Finset.prod_congr rfl fun u hu ↦ by
          rw [hΦ_eq, Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      rw [hrest_eq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.prod_nonneg fun _ _ ↦ truncGeomWeight_nonneg hq0.le hq1.le _)
      rw [hΦ_eq, Function.update_self]
      have h1 : truncGeomWeight M q (k z₀) = (1 - q) * q ^ (k z₀).val := by
        simp [truncGeomWeight, show (k z₀).val < M by omega]
      rw [h1]
      unfold truncGeomWeight
      split_ifs with hlt
      · exact le_of_eq (by rw [pow_add]; ring)
      · dsimp only at hlt
        have hEqM : (k z₀).val + 2 = M := by omega
        have hqM : q ^ M = q ^ (k z₀).val * q ^ 2 := by
          conv_lhs => rw [← hEqM]
          rw [pow_add]
        rw [hqM]
        have hnn : 0 ≤ q ^ (k z₀).val * q ^ 2 := by positivity
        nlinarith only [hnn, hq0]
    -- Step C: Combine via `samePartProb`.
    have hprob_eq : samePartProb D x y =
        ∑ k : X → Fin (M + 1), if center k x = center k y then w k else 0 := by
      rw [samePartProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
        tsum_fintype,
        ENNReal.toReal_sum (fun k _ ↦ by
          by_cases h : SamePart (partOf k) x y
          · simpa [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, h] using Dk.apply_ne_top k
          · simp [Set.indicator, Set.mem_ofPred_eq, h])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hiff : SamePart (partOf k) x y ↔ center k x = center k y :=
        samePart_fiberFinpartition (center k) x y
      by_cases h : center k x = center k y
      · simp only [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, hiff.mpr h, h, ↓reduceIte]
        exact ENNReal.toReal_ofReal (hw_nn k)
      · simp only [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, mt hiff.mp h, h,
          ↓reduceIte, ENNReal.toReal_zero]
    rw [hprob_eq, ← Finset.sum_filter]
    have himg_sub : good.image Φ ⊆
        Finset.univ.filter fun k : X → Fin (M + 1) ↦ center k x = center k y := by
      intro k' hk'
      rcases Finset.mem_image.mp hk' with ⟨k, hk, rfl⟩
      have ⟨hx', hy'⟩ := hΦ_center k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.trans hy'.symm⟩
    calc
      q ^ 2 * (1 - (Fintype.card X : ℝ) * q ^ (M - 1))
          ≤ q ^ 2 * ∑ k ∈ good, w k := mul_le_mul_of_nonneg_left hgood_mass (sq_nonneg q)
      _ = ∑ k ∈ good, q ^ 2 * w k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ good, w (Φ k) := Finset.sum_le_sum hΦ_weight
      _ = ∑ k' ∈ good.image Φ, w k' := (Finset.sum_image fun a ha b hb h ↦ hΦ_inj ha hb h).symm
      _ ≤ ∑ k' ∈ Finset.univ.filter (fun k ↦ center k x = center k y), w k' :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ hw_nn _

end MPXDecomp

/-! ### 2. Refinement Composition of Partition Distributions -/

section RefineDecomp

private def mapSubtypeFinpartition {X : Type*} [DecidableEq X] (C : Finset X)
    (Q : Finpartition (Finset.univ : Finset C)) : Finpartition C where
  parts := Q.parts.image fun A ↦ A.image Subtype.val
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
    have hne : A' ≠ B' := fun h ↦ hAB (by rw [h])
    refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
    rcases Finset.mem_image.mp hxA with ⟨a, haA, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨b, hbB, hba⟩
    have hab : a = b := Subtype.ext hba.symm
    subst hab
    exact Finset.disjoint_left.mp (Q.disjoint hA' hB' hne) haA hbB
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨A', _, rfl⟩, hx⟩
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.property
    · intro hxC
      have hx_sup : (⟨x, hxC⟩ : C) ∈ Q.parts.sup id := by
        rw [Q.sup_parts]; exact Finset.mem_univ _
      rw [Finset.mem_sup] at hx_sup
      obtain ⟨A', hA', haA⟩ := hx_sup
      exact ⟨A'.image Subtype.val, ⟨A', hA', rfl⟩, Finset.mem_image_of_mem _ haA⟩
  bot_notMem := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro A' hA' hEq
    have hne : A'.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hA')
    obtain ⟨a, ha⟩ := hne
    have : a.val ∈ A'.image Subtype.val := Finset.mem_image_of_mem _ ha
    rw [hEq] at this
    exact Finset.notMem_empty _ this

private def unionFinpartition {X : Type*} [DecidableEq X] {U V : Finset X}
    (hdisj : Disjoint U V) (P : Finpartition U) (Q : Finpartition V) :
    Finpartition (U ∪ V) where
  parts := P.parts ∪ Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hA hB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact P.disjoint hA hB hAB
    · exact hdisj.mono (P.le hA) (Q.le hB)
    · exact hdisj.symm.mono (Q.le hA) (P.le hB)
    · exact Q.disjoint hA hB hAB
  sup_parts := by
    rw [Finset.sup_union, P.sup_parts, Q.sup_parts]
  bot_notMem := by
    simp only [Finset.mem_union, not_or]
    exact ⟨P.bot_notMem, Q.bot_notMem⟩

private noncomputable def refineListPMF {X : Type*} [DecidableEq X]
    (Dsub : ∀ C : Finset X, PMF (Finpartition (Finset.univ : Finset C))) :
    (L : List (Finset X)) → L.Pairwise Disjoint →
      PMF (Finpartition (L.foldr (fun A B : Finset X ↦ A ∪ B) ∅))
  | [], _ => PMF.pure (Finpartition.empty (Finset X))
  | C :: rest, hpw =>
    have hdisj : Disjoint C (rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅) := by
      have h1 := (List.pairwise_cons.mp hpw).1
      clear hpw
      induction rest with
      | nil => simp
      | cons D ds ih =>
        simp only [List.foldr_cons]
        exact Finset.disjoint_union_right.mpr
          ⟨h1 D (by simp), ih fun E hE ↦ h1 E (by simp [hE])⟩
    let Q₁ : PMF (Finpartition C) := PMF.map (mapSubtypeFinpartition C) (Dsub C)
    let Q₂ : PMF (Finpartition (rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅)) :=
      refineListPMF Dsub rest (List.pairwise_cons.mp hpw).2
    Q₁.bind fun P₁ ↦ PMF.map (unionFinpartition hdisj P₁) Q₂

private lemma disjoint_foldr_union {X : Type*} [DecidableEq X]
    {C : Finset X} : ∀ {L : List (Finset X)}, (∀ E ∈ L, Disjoint C E) →
      Disjoint C (L.foldr (fun A B : Finset X ↦ A ∪ B) ∅)
  | [], _ => by simp
  | E :: es, h => by
    simp only [List.foldr_cons]
    exact Finset.disjoint_union_right.mpr
      ⟨h E (by simp), disjoint_foldr_union fun F hF ↦ h F (by simp [hF])⟩

private lemma refineListPMF_support {X : Type*} [DecidableEq X]
    (Dsub : ∀ C : Finset X, PMF (Finpartition (Finset.univ : Finset C))) :
    ∀ (L : List (Finset X)) (hpw : L.Pairwise Disjoint)
      (P : Finpartition (L.foldr (fun A B : Finset X ↦ A ∪ B) ∅)),
      P ∈ (refineListPMF Dsub L hpw).support →
      ∀ A ∈ P.parts, ∃ C ∈ L, ∃ Q ∈ (Dsub C).support,
        ∃ A' ∈ Q.parts, A = A'.image Subtype.val
  | [], _, P, hP, A, hA => by
    dsimp only [refineListPMF] at hP
    have hP' : P = Finpartition.empty (Finset X) :=
      (PMF.mem_support_pure_iff (Finpartition.empty (Finset X)) P).mp hP
    subst hP'
    simp at hA
  | C :: rest, hpw, P, hP, A, hA => by
    dsimp only [refineListPMF] at hP
    rw [PMF.mem_support_bind_iff] at hP
    obtain ⟨P₁, hP₁, hP₂⟩ := hP
    rw [PMF.mem_support_map_iff] at hP₁
    have hdisj : Disjoint C (rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅) :=
      disjoint_foldr_union (List.pairwise_cons.mp hpw).1
    have hP₂' : ∃ P₂ ∈ (refineListPMF Dsub rest (List.pairwise_cons.mp hpw).2).support,
        unionFinpartition hdisj P₁ P₂ = P :=
      (PMF.mem_support_map_iff (unionFinpartition hdisj P₁)
        (refineListPMF Dsub rest (List.pairwise_cons.mp hpw).2) P).mp hP₂
    obtain ⟨Q₁, hQ₁, rfl⟩ := hP₁
    obtain ⟨P₂, hP₂, hPeq⟩ := hP₂'
    rw [← hPeq] at hA
    simp only [unionFinpartition, Finset.mem_union] at hA
    rcases hA with hA₁ | hA₂
    · rcases Finset.mem_image.mp hA₁ with ⟨A', hA', rfl⟩
      exact ⟨C, by simp, Q₁, hQ₁, A', hA', rfl⟩
    · obtain ⟨C', hC', Q', hQ', A', hA', hEq⟩ :=
        refineListPMF_support Dsub rest (List.pairwise_cons.mp hpw).2 P₂ hP₂ A hA₂
      exact ⟨C', by simp [hC'], Q', hQ', A', hA', hEq⟩

private lemma refineListPMF_prob {X : Type*} [DecidableEq X]
    (Dsub : ∀ C : Finset X, PMF (Finpartition (Finset.univ : Finset C))) :
    ∀ (L : List (Finset X)) (hpw : L.Pairwise Disjoint)
      {C : Finset X}, C ∈ L → ∀ {x y : X} (hx : x ∈ C) (hy : y ∈ C),
      ((refineListPMF Dsub L hpw).toOuterMeasure {P | ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A}).toReal =
        samePartProb (Dsub C) ⟨x, hx⟩ ⟨y, hy⟩
  | [], _, _, hC, _, _, _, _ => by simp at hC
  | D :: rest, hpw, C, hC, x, y, hx, hy => by
    have hdisj : Disjoint D (rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅) := by
      have h1 := (List.pairwise_cons.mp hpw).1
      clear hpw hC
      induction rest with
      | nil => simp
      | cons E es ih =>
        simp only [List.foldr_cons]
        exact Finset.disjoint_union_right.mpr
          ⟨h1 E (by simp), ih fun F hF ↦ h1 F (by simp [hF])⟩
    have hmem_fold : ∀ {E : Finset X}, E ∈ rest →
        ∀ z ∈ E, z ∈ rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅ := by
      clear hpw hC hdisj
      induction rest with
      | nil => intro _ h; simp at h
      | cons F fs ih =>
        intro E hE z hz
        simp only [List.mem_cons] at hE
        simp only [List.foldr_cons, Finset.mem_union]
        rcases hE with rfl | hE'
        · exact Or.inl hz
        · exact Or.inr (ih hE' z hz)
    let Q₁ : PMF (Finpartition D) := PMF.map (mapSubtypeFinpartition D) (Dsub D)
    let Q₂ : PMF (Finpartition (rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅)) :=
      refineListPMF Dsub rest (List.pairwise_cons.mp hpw).2
    simp only [List.mem_cons] at hC
    rcases hC with rfl | hCrest
    · -- `C = D`: event depends only on `P₁`, independent of `P₂`.
      have hbind : (refineListPMF Dsub (C :: rest) hpw).toOuterMeasure
            {P | ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} =
          (Dsub C).toOuterMeasure {Q | SamePart Q ⟨x, hx⟩ ⟨y, hy⟩} := by
        dsimp only [refineListPMF]
        change (Q₁.bind fun P₁ ↦ PMF.map (unionFinpartition hdisj P₁) Q₂).toOuterMeasure
          {P : Finpartition (C ∪ rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅) |
            ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} = _
        rw [PMF.toOuterMeasure_bind_apply]
        have hinner : ∀ P₁ : Finpartition C,
            (PMF.map (unionFinpartition hdisj P₁) Q₂).toOuterMeasure
              {P | ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} =
            if ∃ A ∈ P₁.parts, x ∈ A ∧ y ∈ A then 1 else 0 := by
          intro P₁
          rw [PMF.toOuterMeasure_map_apply]
          have hiff : ∀ P₂ : Finpartition (rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅),
              (∃ A ∈ (unionFinpartition hdisj P₁ P₂).parts, x ∈ A ∧ y ∈ A) ↔
                ∃ A ∈ P₁.parts, x ∈ A ∧ y ∈ A := fun P₂ ↦ by
            simp only [unionFinpartition, Finset.mem_union]
            constructor
            · rintro ⟨A, hA₁ | hA₂, hxA, hyA⟩
              · exact ⟨A, hA₁, hxA, hyA⟩
              · exact (Finset.disjoint_left.mp hdisj hx (P₂.le hA₂ hxA)).elim
            · rintro ⟨A, hA₁, hxA, hyA⟩; exact ⟨A, Or.inl hA₁, hxA, hyA⟩
          by_cases h : ∃ A ∈ P₁.parts, x ∈ A ∧ y ∈ A
          · have hset : unionFinpartition hdisj P₁ ⁻¹' {P | ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} =
                Set.univ := by
              ext P₂; simp [hiff, h]
            have huniv : Q₂.toOuterMeasure Set.univ = 1 := by
              rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ]; exact Q₂.tsum_coe
            rw [hset, huniv]; simp only [h, ↓reduceIte]
          · have hset : unionFinpartition hdisj P₁ ⁻¹' {P | ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} = ∅ := by
              ext P₂; simp [hiff, h]
            rw [hset]; simp only [h, ↓reduceIte]
            exact Q₂.toOuterMeasure.empty
        simp_rw [hinner]
        have htsum : ∑' P₁ : Finpartition C,
              Q₁ P₁ * (if ∃ A ∈ P₁.parts, x ∈ A ∧ y ∈ A then (1 : ℝ≥0∞) else 0) =
            Q₁.toOuterMeasure {P₁ | ∃ A ∈ P₁.parts, x ∈ A ∧ y ∈ A} := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun P₁ ↦ ?_
          by_cases h : ∃ A ∈ P₁.parts, x ∈ A ∧ y ∈ A <;> simp [Set.indicator, h]
        rw [htsum, PMF.toOuterMeasure_map_apply]
        congr 1
        ext Q
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, mapSubtypeFinpartition, Finset.mem_image,
          samePart_iff]
        constructor
        · rintro ⟨_, ⟨A', hA', rfl⟩, hx', hy'⟩
          rcases Finset.mem_image.mp hx' with ⟨a, haA, hax⟩
          rcases Finset.mem_image.mp hy' with ⟨b, hbA, hby⟩
          have ha' : a = ⟨x, hx⟩ := Subtype.ext hax
          have hb' : b = ⟨y, hy⟩ := Subtype.ext hby
          exact ⟨A', hA', ha' ▸ haA, hb' ▸ hbA⟩
        · rintro ⟨A', hA', hxA, hyA⟩
          exact ⟨A'.image Subtype.val, ⟨A', hA', rfl⟩,
            Finset.mem_image_of_mem _ hxA, Finset.mem_image_of_mem _ hyA⟩
      rw [hbind, samePartProb_eq_toOuterMeasure]
    · -- `C ∈ rest`: event depends only on `P₂`, independent of `P₁`.
      have hbind : (refineListPMF Dsub (D :: rest) hpw).toOuterMeasure
            {P | ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} =
          Q₂.toOuterMeasure {P₂ | ∃ A ∈ P₂.parts, x ∈ A ∧ y ∈ A} := by
        dsimp only [refineListPMF]
        change (Q₁.bind fun P₁ ↦ PMF.map (unionFinpartition hdisj P₁) Q₂).toOuterMeasure
          {P : Finpartition (D ∪ rest.foldr (fun A B : Finset X ↦ A ∪ B) ∅) |
            ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} = _
        rw [PMF.toOuterMeasure_bind_apply]
        have hinner : ∀ P₁ : Finpartition D,
            (PMF.map (unionFinpartition hdisj P₁) Q₂).toOuterMeasure
              {P | ∃ A ∈ P.parts, x ∈ A ∧ y ∈ A} =
            Q₂.toOuterMeasure {P₂ | ∃ A ∈ P₂.parts, x ∈ A ∧ y ∈ A} := by
          intro P₁
          rw [PMF.toOuterMeasure_map_apply]
          congr 1
          ext P₂
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, unionFinpartition, Finset.mem_union]
          constructor
          · rintro ⟨A, hA₁ | hA₂, hxA, hyA⟩
            · exact (Finset.disjoint_left.mp hdisj (P₁.le hA₁ hxA) (hmem_fold hCrest x hx)).elim
            · exact ⟨A, hA₂, hxA, hyA⟩
          · rintro ⟨A, hA₂, hxA, hyA⟩; exact ⟨A, Or.inr hA₂, hxA, hyA⟩
        simp_rw [hinner, ENNReal.tsum_mul_right, Q₁.tsum_coe, one_mul]
      rw [hbind]
      exact refineListPMF_prob Dsub rest (List.pairwise_cons.mp hpw).2 hCrest hx hy

/-- **Refinement Composition**:
Given a base distribution `D₀` over partitions of `X` and a per-cluster distribution `Dsub C`
for every `C : Finset X`, there is a refined distribution `D'` over partitions of `X` whose
clusters come from `(Dsub C).support` for clusters `C ∈ P.parts` (`P ∈ D₀.support`), and whose
co-clustering probability multiplies: `samePartProb D₀ x y * η₁ ≤ samePartProb D' x y`. -/
theorem exists_refine_decomp {X : Type*} [DecidableEq X] [Fintype X]
    (D₀ : PMF (Finpartition (Finset.univ : Finset X)))
    (Dsub : ∀ C : Finset X, PMF (Finpartition (Finset.univ : Finset C))) :
    ∃ D' : PMF (Finpartition (Finset.univ : Finset X)),
      (∀ P' ∈ D'.support, ∀ A ∈ P'.parts, ∃ P ∈ D₀.support, ∃ C ∈ P.parts,
        ∃ Q ∈ (Dsub C).support, ∃ A' ∈ Q.parts, A = A'.image Subtype.val) ∧
      (∀ x y : X, ∀ η₁ : ℝ, 0 ≤ η₁ →
        (∀ P ∈ D₀.support, ∀ C ∈ P.parts, ∀ (hx : x ∈ C) (hy : y ∈ C),
          η₁ ≤ samePartProb (Dsub C) ⟨x, hx⟩ ⟨y, hy⟩) →
        samePartProb D₀ x y * η₁ ≤ samePartProb D' x y) := by
  classical
  have : Fintype (Finpartition (Finset.univ : Finset X)) := Fintype.ofFinite _
  let castPart : ∀ {S : Finset X}, S = Finset.univ → Finpartition S →
      Finpartition (Finset.univ : Finset X) := fun hEq Q ↦ hEq ▸ Q
  have hcast_same : ∀ {S : Finset X} (hEq : S = Finset.univ) (Q : Finpartition S) (x y : X),
      SamePart (castPart hEq Q) x y ↔ ∃ A ∈ Q.parts, x ∈ A ∧ y ∈ A := by
    rintro S rfl Q x y; exact samePart_iff
  have hcast_parts : ∀ {S : Finset X} (hEq : S = Finset.univ) (Q : Finpartition S),
      (castPart hEq Q).parts = Q.parts := by rintro S rfl Q; rfl
  -- Refine a single partition `P` of `Finset.univ`.
  let refineOne : Finpartition (Finset.univ : Finset X) →
      PMF (Finpartition (Finset.univ : Finset X)) := fun P ↦
    let L : List (Finset X) := P.parts.toList
    have hpw : L.Pairwise Disjoint := by
      have hnd : L.Nodup := Finset.nodup_toList P.parts
      have hsub : ∀ C ∈ L, C ∈ P.parts := fun C hC ↦ Finset.mem_toList.mp hC
      exact hnd.pairwise_of_forall_ne fun A hA B hB hne ↦ P.disjoint (hsub A hA) (hsub B hB) hne
    have hfold : L.foldr (fun A B : Finset X ↦ A ∪ B) ∅ = Finset.univ := by
      ext x
      have hmem_fold : x ∈ L.foldr (fun A B : Finset X ↦ A ∪ B) ∅ ↔ ∃ C ∈ L, x ∈ C := by
        clear hpw
        induction L with
        | nil => simp
        | cons C cs ih =>
          simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
          constructor
          · rintro (hx | ⟨D, hD, hxD⟩)
            · exact ⟨C, Or.inl rfl, hx⟩
            · exact ⟨D, Or.inr hD, hxD⟩
          · rintro ⟨D, rfl | hD, hxD⟩
            · exact Or.inl hxD
            · exact Or.inr ⟨D, hD, hxD⟩
      rw [hmem_fold]
      simp only [L, Finset.mem_toList, Finset.mem_univ, iff_true]
      have hx : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ x
      rw [Finset.mem_sup] at hx
      exact hx
    PMF.map (castPart hfold) (refineListPMF Dsub L hpw)
  let D' : PMF (Finpartition (Finset.univ : Finset X)) := D₀.bind refineOne
  refine ⟨D', ?_, ?_⟩
  · intro P' hP' A hA
    rw [PMF.mem_support_bind_iff] at hP'
    obtain ⟨P, hP₀, hP'one⟩ := hP'
    dsimp only [refineOne] at hP'one
    rw [PMF.mem_support_map_iff] at hP'one
    obtain ⟨Q, hQ, rfl⟩ := hP'one
    have hA' : A ∈ Q.parts := by rwa [hcast_parts] at hA
    obtain ⟨C, hCL, Qc, hQc, A', hA'Q, hEqA⟩ := refineListPMF_support Dsub _ _ Q hQ A hA'
    exact ⟨P, hP₀, C, Finset.mem_toList.mp hCL, Qc, hQc, A', hA'Q, hEqA⟩
  · intro x y η₁ hη₁ hsub_prob
    have hle1 : ∀ (μ : PMF (Finpartition (Finset.univ : Finset X))) (s : Set _),
        μ.toOuterMeasure s ≤ 1 := fun μ s ↦ by
      have huniv : μ.toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ]; exact μ.tsum_coe
      exact (μ.toOuterMeasure.mono (Set.subset_univ s)).trans_eq huniv
    conv_rhs => rw [samePartProb_eq_toOuterMeasure]
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun P _ ↦ ENNReal.mul_ne_top (D₀.apply_ne_top P)
        (ne_of_lt ((hle1 _ _).trans_lt ENNReal.one_lt_top)))]
    rw [samePartProb_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    by_cases hsame : SamePart P x y
    · simp only [hsame, ↓reduceIte]
      by_cases hsupp : P ∈ D₀.support
      · obtain ⟨C, hC, hxC, hyC⟩ := samePart_iff.mp hsame
        rw [ENNReal.toReal_mul]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hprob_one : ((refineOne P).toOuterMeasure {P' | SamePart P' x y}).toReal =
            samePartProb (Dsub C) ⟨x, hxC⟩ ⟨y, hyC⟩ := by
          dsimp only [refineOne]
          rw [PMF.toOuterMeasure_map_apply]
          have hpre : ∀ {S : Finset X} (hEq : S = Finset.univ),
              castPart hEq ⁻¹' {P' | SamePart P' x y} = {Q | ∃ A ∈ Q.parts, x ∈ A ∧ y ∈ A} := by
            intro S hEq; ext Q; exact hcast_same hEq Q x y
          rw [hpre]
          exact refineListPMF_prob Dsub P.parts.toList _ (Finset.mem_toList.mpr hC) hxC hyC
        rw [hprob_one]
        exact hsub_prob P hsupp C hC hxC hyC
      · have h0 : D₀ P = 0 := by by_contra hne; exact hsupp hne
        simp [h0]
    · simp only [hsame, ↓reduceIte, zero_mul]
      exact ENNReal.toReal_nonneg

end RefineDecomp

/-! ### 3. Repaired Theorem 4.5 (`lp_capped_decomp`) -/

section LpCappedDecomp

/-- One diameter-halving step on a cluster `C ⊂ ℓ_p^d` (`2 < p < ∞`) of diameter `≤ D`
via Mazur + JL (`CslibFrontier`) + Euclidean ball carving (`BallCarving`). -/
private lemma exists_lp_halving_step {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ) < p.toReal)
    {d : ℕ} (C : Finset (PiLp p (fun _ : Fin d ↦ ℝ))) {n : ℕ} (hn2 : 2 ≤ n) (hCn : C.card ≤ n)
    {D r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D)
    (hr_small : r / D ≤ (2 : ℝ) ^ (2 - p.toReal) / p.toReal / (16 * Real.sqrt 2)) :
    let pr := p.toReal
    let c_p := (2 : ℝ) ^ (2 - pr) / pr
    let k := max 4 (⌈96 * Real.log (n : ℝ)⌉₊ + 1)
    let a := (4 * Real.sqrt 2 / c_p) * (r / D)
    ∃ Q : PMF (Finpartition (Finset.univ : Finset C)),
      (∀ P ∈ Q.support, IsBoundedDiamPartition P (D / 2)) ∧
      (∀ x y : C, dist x y ≤ r →
        Real.exp (-26 * Real.sqrt (k : ℝ) * a - 2 * (k : ℝ) * a ^ 2) ≤
          samePartProb Q x y) := by
  classical
  intro pr c_p k a
  have hp_pos : 0 < pr := by linarith
  have hcp_pos : 0 < c_p := by positivity
  have hk4 : 4 ≤ k := le_max_left _ _
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- Step 1: Shifted scaled Mazur embedding `M : C → ℝ^d`.
  obtain ⟨M, hM⟩ := mazur_embedding hp2 C hD hdiam
  -- Step 2: Johnson–Lindenstrauss (`ε = 1 / 2`) into `ℝ^k`.
  let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  have hJL_k : 24 / (1 / 2 : ℝ) ^ 2 * Real.log (C.card : ℝ) ≤ (k : ℝ) := by
    have hlog_le : Real.log (C.card : ℝ) ≤ Real.log (n : ℝ) := by
      by_cases hC0 : C.card = 0
      · rw [hC0, Nat.cast_zero, Real.log_zero]
        exact hlog_n_pos.le
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)) (by exact_mod_cast hCn)
    have hceil : 96 * Real.log (n : ℝ) ≤ (k : ℝ) := by
      have h1 : 96 * Real.log (n : ℝ) ≤ (⌈96 * Real.log (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈96 * Real.log (n : ℝ)⌉₊ : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right 4 _)
      linarith
    have h96 : (24 / (1 / 2 : ℝ) ^ 2 : ℝ) = 96 := by norm_num
    rw [h96]
    linarith
  obtain ⟨f, hf⟩ := Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc
    (fun i : Fin C.card ↦ M (eC i)) (k := k) (ε := 1 / 2) (by norm_num) (by norm_num) hJL_k
  have hf_dist : ∀ x y : C,
      dist (M x) (M y) / Real.sqrt 2 ≤ dist (f (M x)) (f (M y)) ∧
      dist (f (M x)) (f (M y)) ≤ 2 * dist (M x) (M y) := fun x y ↦ by
    have hmem := hf (eC.symm x) (eC.symm y)
    simp only [Equiv.apply_symm_apply, Set.mem_Icc] at hmem
    rw [← dist_eq_norm, ← dist_eq_norm] at hmem
    constructor
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : dist (M x) (M y) ^ 2 ≤ (dist (f (M x)) (f (M y)) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      nlinarith [dist_nonneg (x := M x) (y := M y),
        mul_nonneg (dist_nonneg (x := f (M x)) (y := f (M y))) (Real.sqrt_nonneg 2)]
    · have hsq : dist (f (M x)) (f (M y)) ^ 2 ≤ (2 * dist (M x) (M y)) ^ 2 := by
        nlinarith [sq_nonneg (dist (M x) (M y))]
      nlinarith [dist_nonneg (x := f (M x)) (y := f (M y)), dist_nonneg (x := M x) (y := M y)]
  -- Step 3: Ball carving in `ℝ^k` at radius `R = c_p * D / (4 * √2)`.
  let R : ℝ := c_p * D / (4 * Real.sqrt 2)
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hR_pos : 0 < R := by positivity
  obtain ⟨Q, hQ_diam, hQ_prob⟩ := exists_l2_ball_carving_decomp hk4 (fun x : C ↦ f (M x)) hR_pos
  refine ⟨Q, ?_, ?_⟩
  · -- Diameter halving: `dist (f (M x)) (f (M y)) ≤ 2 R` implies `dist x y ≤ D / 2`.
    intro P hP
    rw [isBoundedDiamPartition_iff]
    intro A hA x hx y hy
    have hfk : dist (f (M x)) (f (M y)) ≤ 2 * R := hQ_diam P hP A hA x hx y hy
    have hM_ub : dist (M x) (M y) ≤ c_p * D / 2 := by
      have h1 := (hf_dist x y).1
      rw [div_le_iff₀ hsq2] at h1
      have h2R : 2 * R * Real.sqrt 2 = c_p * D / 2 := by
        dsimp only [R]; field_simp [hsq2.ne']; ring
      have hmul : dist (f (M x)) (f (M y)) * Real.sqrt 2 ≤ 2 * R * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right hfk hsq2.le
      linarith
    have hM_lb := (hM x y).1
    by_contra hgt
    push Not at hgt
    have hrpow_gt : (D / 2) ^ (pr / 2) < dist x y ^ (pr / 2) :=
      Real.rpow_lt_rpow (by positivity) hgt (by positivity)
    have hcp_id : (2 / pr) * (2 * D) ^ (1 - pr / 2) * (D / 2) ^ (pr / 2) = c_p * D := by
      rw [Real.mul_rpow (by norm_num) hD.le, Real.div_rpow hD.le (by norm_num)]
      have hDpow : D ^ (1 - pr / 2) * D ^ (pr / 2) = D := by
        rw [← Real.rpow_add hD]; norm_num
      have h2pow : (2 : ℝ) ^ (1 - pr / 2) / (2 : ℝ) ^ (pr / 2) = (2 : ℝ) ^ (1 - pr) := by
        rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
      have h2pow2 : (2 : ℝ) * (2 : ℝ) ^ (1 - pr) = (2 : ℝ) ^ (2 - pr) := by
        rw [show (2 - pr : ℝ) = 1 + (1 - pr) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      dsimp only [c_p]
      calc
        2 / pr * ((2 : ℝ) ^ (1 - pr / 2) * D ^ (1 - pr / 2)) * (D ^ (pr / 2) / (2 : ℝ) ^ (pr / 2))
            = (2 * ((2 : ℝ) ^ (1 - pr / 2) / (2 : ℝ) ^ (pr / 2)) / pr) *
                (D ^ (1 - pr / 2) * D ^ (pr / 2)) := by ring
        _ = ((2 : ℝ) ^ (2 - pr) / pr) * D := by rw [h2pow, h2pow2, hDpow]
    have hstrict : c_p * D < dist (M x) (M y) := by
      rw [← hcp_id]
      exact (mul_lt_mul_of_pos_left hrpow_gt (by positivity)).trans_le hM_lb
    linarith [mul_pos hcp_pos hD]
  · -- Co-clustering probability bound for `dist x y ≤ r`.
    intro x y hxy
    have hax_le_a : dist (f (M x)) (f (M y)) / (2 * R) ≤ a := by
      have h1 : dist (f (M x)) (f (M y)) ≤ 2 * r :=
        (hf_dist x y).2.trans (mul_le_mul_of_nonneg_left ((hM x y).2.trans hxy) (by norm_num))
      have ha_eq : 2 * r / (2 * R) = a := by
        dsimp only [R, a]; field_simp [hD.ne', hcp_pos.ne', hsq2.ne']
      rw [← ha_eq]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have ha_le_quarter : a ≤ 1 / 4 := by
      dsimp only [a]
      calc
        4 * Real.sqrt 2 / c_p * (r / D)
            ≤ 4 * Real.sqrt 2 / c_p * (c_p / (16 * Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left hr_small (by positivity)
        _ = 1 / 4 := by
          field_simp [hcp_pos.ne', hsq2.ne']
          ring
    have hprob := hQ_prob x y (hax_le_a.trans ha_le_quarter)
    refine le_trans ?_ hprob
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ dist (f (M x)) (f (M y)) / (2 * R) := div_nonneg dist_nonneg (by positivity)
    have hsq : (dist (f (M x)) (f (M y)) / (2 * R)) ^ 2 ≤ a ^ 2 :=
      sq_le_sq' (by linarith) hax_le_a
    nlinarith [Real.sqrt_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]

/-- Push a `Finpartition (Finset.univ : Finset α)` along an equivalence `e : α ≃ β`. -/
private def equivFinpartition {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (e : α ≃ β) (P : Finpartition (Finset.univ : Finset α)) :
    Finpartition (Finset.univ : Finset β) where
  parts := P.parts.image fun A ↦ A.image e
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
    have hne : A' ≠ B' := fun h ↦ hAB (by rw [h])
    refine Finset.disjoint_left.mpr fun b hbA hbB ↦ ?_
    rcases Finset.mem_image.mp hbA with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hbB with ⟨a₂, ha₂, hEq⟩
    have ha : a₂ = a₁ := e.injective hEq
    subst ha
    exact Finset.disjoint_left.mp (P.disjoint hA' hB' hne) ha₁ ha₂
  sup_parts := by
    ext b
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, id_eq, iff_true]
    have ha : e.symm b ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ _
    rw [Finset.mem_sup] at ha
    obtain ⟨A', hA', haA'⟩ := ha
    exact ⟨A'.image e, ⟨A', hA', rfl⟩,
      Finset.mem_image.mpr ⟨e.symm b, haA', e.apply_symm_apply b⟩⟩
  bot_notMem := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro A' hA' hEq
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hA')
    have hb : e a ∈ A'.image e := Finset.mem_image_of_mem e ha
    rw [hEq] at hb
    exact Finset.notMem_empty _ hb

private lemma samePart_equivFinpartition {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β) (P : Finpartition (Finset.univ : Finset α))
    (x y : β) : SamePart (equivFinpartition e P) x y ↔ SamePart P (e.symm x) (e.symm y) := by
  rw [samePart_iff, samePart_iff]
  simp only [equivFinpartition, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨A', hA', rfl⟩, hx, hy⟩
    rcases Finset.mem_image.mp hx with ⟨a₁, ha₁, hx⟩
    rcases Finset.mem_image.mp hy with ⟨a₂, ha₂, hy⟩
    exact ⟨A', hA', by rwa [← hx, e.symm_apply_apply], by rwa [← hy, e.symm_apply_apply]⟩
  · rintro ⟨A', hA', hx, hy⟩
    exact ⟨A'.image e, ⟨A', hA', rfl⟩,
      Finset.mem_image.mpr ⟨e.symm x, hx, e.apply_symm_apply x⟩,
      Finset.mem_image.mpr ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma sum_half_pow_reverse_le_one (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (K - i) ≤ 1 := by
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hrefl : ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (K - i) =
      ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) K]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiK : i < K := Finset.mem_range.mp hi
    congr 1
    omega
  rw [hrefl, hgeom K]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- **Repaired Theorem 4.5** (`main.tex:564-568`, citing
`[KPS25, Remark 1.6]`):
For every `2 < p < ∞` and `c > 0`, there exists `C ≥ 1` (depending only on `p` and `c`) such that
for every `d : ℕ`, every `n`-point subset `X ⊂ ℓ_p^d` (`n ≥ 2`), and every `t` with
`1 ≤ t ≤ c * log n`, `X` admits a `(C * √t, n ^ (-(1 / t)))`-capped decomposition. -/
theorem lp_capped_decomp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ) < p.toReal)
    {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ (1 : ℝ), ∀ (d : ℕ) (X : Finset (PiLp p (fun _ : Fin d ↦ ℝ))),
      2 ≤ X.card → ∀ {t : ℝ}, 1 ≤ t → t ≤ c * Real.log (X.card : ℝ) →
      AdmitsCappedDecomp (X := X) (C * Real.sqrt t) ((X.card : ℝ) ^ (-(1 / t))) := by
  classical
  let pr : ℝ := p.toReal
  have hp_pos : 0 < pr := by linarith
  let c_p : ℝ := (2 : ℝ) ^ (2 - pr) / pr
  have hcp_pos : 0 < c_p := by positivity
  -- Explicit constant `C = C(p, c) ≥ 1`.
  let C : ℝ := max 1 (max (16 * Real.sqrt 2 / c_p)
    (max (4160 * Real.sqrt 2 * Real.sqrt c / c_p) (160 / c_p)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hC_rad : 16 * Real.sqrt 2 / c_p ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC_lin : 4160 * Real.sqrt 2 * Real.sqrt c / c_p ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_quad : 160 / c_p ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, hC1, fun d X hX2 t ht htc ↦ ?_⟩
  rw [admitsCappedDecomp_iff]
  intro Δ hΔ
  let n : ℕ := X.card
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hX2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have ht_pos : 0 < t := by linarith
  let τ : ℝ := C * Real.sqrt t
  have hτ_pos : 0 < τ := mul_pos hC_pos (Real.sqrt_pos.mpr ht_pos)
  have hτ_ge_C : C ≤ τ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt t := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
    nlinarith only [hC_pos, h1]
  let r : ℝ := Δ / τ
  have hr_pos : 0 < r := div_pos hΔ hτ_pos
  -- Step 1: Finite MPX initialization achieving co-clustering prob `≥ exp (-u) = n ^ (-1 / (2 t))`.
  let u : ℝ := Real.log (n : ℝ) / (2 * t)
  have hu_pos : 0 < u := div_pos hlogn_pos (by positivity)
  let q : ℝ := Real.exp (-u / 4)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [Real.exp_lt_one_iff]
    linarith
  have h1sub_pos : 0 < 1 - Real.exp (-u / 2) := by
    have hlt : Real.exp (-u / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hM_ex : ∃ M : ℕ, 2 ≤ M ∧ (n : ℝ) * q ^ (M - 1) ≤ 1 - Real.exp (-u / 2) := by
    have hpow_lim : Filter.Tendsto (fun m : ℕ ↦ q ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have hmul_lim : Filter.Tendsto (fun m : ℕ ↦ (n : ℝ) * q ^ m) Filter.atTop (nhds 0) := by
      simpa using hpow_lim.const_mul (n : ℝ)
    have hev := (tendsto_order.mp hmul_lim).2 (1 - Real.exp (-u / 2)) h1sub_pos
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m₀, hm₀⟩ := hev
    exact ⟨max 2 (m₀ + 1), le_max_left _ _, (hm₀ (max 2 (m₀ + 1) - 1) (by omega)).le⟩
  obtain ⟨M, hM2, hM_tail⟩ := hM_ex
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hXne : Nonempty X := ⟨⟨v₀, hv₀⟩⟩
  obtain ⟨D_mpx, hDmpx_diam, hDmpx_prob⟩ := exists_mpx_decomp (X := X) hXne hr_pos hq0 hq1 hM2
  have hDmpx_eta : ∀ x y : X, dist x y ≤ r → Real.exp (-u) ≤ samePartProb D_mpx x y := by
    intro x y hxy
    have h1 := hDmpx_prob x y hxy
    rw [Fintype.card_coe] at h1
    have hq2 : q ^ 2 = Real.exp (-u / 2) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have htail : Real.exp (-u / 2) ≤ 1 - (n : ℝ) * q ^ (M - 1) := by linarith
    have hprod : Real.exp (-u) ≤ q ^ 2 * (1 - (n : ℝ) * q ^ (M - 1)) := by
      calc
        Real.exp (-u) = Real.exp (-u / 2 + -u / 2) := by congr 1; ring
        _ = Real.exp (-u / 2) * Real.exp (-u / 2) := Real.exp_add _ _
        _ = q ^ 2 * Real.exp (-u / 2) := by rw [hq2]
        _ ≤ q ^ 2 * (1 - (n : ℝ) * q ^ (M - 1)) :=
          mul_le_mul_of_nonneg_left htail (sq_nonneg q)
    exact hprod.trans h1
  -- Step 2: Choose `K` halving scales so `4 r M ≤ 2^K Δ`.
  let K : ℕ := ⌈4 * (M : ℝ) / τ⌉₊
  have h4rM_le : 4 * r * (M : ℝ) ≤ (2 : ℝ) ^ K * Δ := by
    have h1 : 4 * (M : ℝ) / τ ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    have h3 : 4 * (M : ℝ) / τ ≤ (2 : ℝ) ^ K := h1.trans h2
    calc
      4 * r * (M : ℝ) = (4 * (M : ℝ) / τ) * Δ := by dsimp only [r]; ring
      _ ≤ (2 : ℝ) ^ K * Δ := mul_le_mul_of_nonneg_right h3 hΔ.le
  -- Step 3: Iteratively halve diameter `K` times via Mazur + JL + Euclidean ball carving.
  let k : ℕ := max 4 (⌈96 * Real.log (n : ℝ)⌉₊ + 1)
  let a₀ : ℝ := (4 * Real.sqrt 2 / c_p) / τ
  let loss : ℕ → ℝ := fun i ↦
    26 * Real.sqrt (k : ℝ) * (a₀ * (1 / 2 : ℝ) ^ (K - i)) +
      2 * (k : ℝ) * (a₀ * (1 / 2 : ℝ) ^ (K - i)) ^ 2
  have hiter : ∀ m : ℕ, m ≤ K →
      ∃ Dm : PMF (Finpartition (Finset.univ : Finset X)),
        (∀ P ∈ Dm.support, IsBoundedDiamPartition P ((2 : ℝ) ^ (K - m) * Δ)) ∧
        (∀ x y : X, dist x y ≤ r →
          Real.exp (-u - ∑ i ∈ Finset.range m, loss i) ≤ samePartProb Dm x y) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨D_mpx, fun P hP ↦ ?_, fun x y hxy ↦ by simpa using hDmpx_eta x y hxy⟩
      rw [isBoundedDiamPartition_iff]
      intro C hC x hx y hy
      exact (isBoundedDiamPartition_iff.mp (hDmpx_diam P hP) C hC x hx y hy).trans h4rM_le
    | succ m ih =>
      intro hmK
      obtain ⟨Dm, hDm_diam, hDm_prob⟩ := ih (by omega)
      let Dcur : ℝ := (2 : ℝ) ^ (K - m) * Δ
      have hDcur_pos : 0 < Dcur := by positivity
      have hr_small : r / Dcur ≤ (2 : ℝ) ^ (2 - pr) / pr / (16 * Real.sqrt 2) := by
        have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K - m) := one_le_pow₀ (by norm_num)
        have hDcur_ge : Δ ≤ Dcur := by dsimp only [Dcur]; nlinarith only [hΔ, hpow_ge1]
        have hr_le : r / Dcur ≤ 1 / C := by
          calc
            r / Dcur ≤ r / Δ := div_le_div_of_nonneg_left hr_pos.le hΔ hDcur_ge
            _ = 1 / τ := by dsimp only [r]; field_simp [hΔ.ne', hτ_pos.ne']
            _ ≤ 1 / C := one_div_le_one_div_of_le hC_pos hτ_ge_C
        have hinv : 1 / C ≤ c_p / (16 * Real.sqrt 2) := by
          rw [div_le_div_iff₀ hC_pos (by positivity), one_mul]
          linarith only [(div_le_iff₀ hcp_pos).mp hC_rad]
        exact hr_le.trans hinv
      -- Build per-cluster refinement `Dsub C` for every `C : Finset X`.
      have hcluster_step : ∀ (C : Finset X), (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Dcur) →
          ∃ Q : PMF (Finpartition (Finset.univ : Finset C)),
            (∀ P ∈ Q.support, IsBoundedDiamPartition P (Dcur / 2)) ∧
            (∀ x y : C, dist x y ≤ r → Real.exp (-loss m) ≤ samePartProb Q x y) := by
        intro C hdiamC
        let Cimg : Finset (PiLp p (fun _ : Fin d ↦ ℝ)) := C.image Subtype.val
        have hCimg_card : Cimg.card ≤ n := by
          calc
            Cimg.card = C.card := Finset.card_image_of_injective C Subtype.val_injective
            _ ≤ Fintype.card X := Finset.card_le_univ C
            _ = n := Fintype.card_coe X
        have hCimg_diam : ∀ u ∈ Cimg, ∀ v ∈ Cimg, dist u v ≤ Dcur := by
          intro u hu v hv
          rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          exact hdiamC x hx y hy
        let eC : Cimg ≃ C :=
          { toFun := fun u ↦ ⟨(Finset.mem_image.mp u.property).choose,
              (Finset.mem_image.mp u.property).choose_spec.1⟩
            invFun := fun x ↦ ⟨x.val.val, Finset.mem_image_of_mem _ x.property⟩
            left_inv := fun u ↦ Subtype.ext (Finset.mem_image.mp u.property).choose_spec.2
            right_inv := fun x ↦ Subtype.ext (Subtype.ext
              (Finset.mem_image.mp
                (Finset.mem_image_of_mem Subtype.val x.property)).choose_spec.2) }
        obtain ⟨Qimg, hQdiam, hQprob⟩ :=
          exists_lp_halving_step hp2 Cimg hX2 hCimg_card hDcur_pos hr_pos hCimg_diam hr_small
        refine ⟨PMF.map (equivFinpartition eC) Qimg, ?_, ?_⟩
        · intro P hP
          rw [PMF.mem_support_map_iff] at hP
          obtain ⟨Q, hQ, rfl⟩ := hP
          rw [isBoundedDiamPartition_iff]
          intro A hA a ha b hb
          rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
          have hda : (eC a').val.val = a'.val := (Finset.mem_image.mp a'.property).choose_spec.2
          have hdb : (eC b').val.val = b'.val := (Finset.mem_image.mp b'.property).choose_spec.2
          have hdist_eq : dist (eC a') (eC b') = dist a' b' := by
            change dist (eC a').val.val (eC b').val.val = dist a'.val b'.val
            rw [hda, hdb]
          rw [hdist_eq]
          exact isBoundedDiamPartition_iff.mp (hQdiam Q hQ) B hB a' ha' b' hb'
        · intro x y hxy
          rw [samePartProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
          have hset : equivFinpartition eC ⁻¹' {P | SamePart P x y} =
              {Q | SamePart Q (eC.symm x) (eC.symm y)} := by
            ext Q; exact samePart_equivFinpartition eC Q x y
          rw [hset, ← samePartProb_eq_toOuterMeasure]
          have hspec := hQprob (eC.symm x) (eC.symm y) hxy
          have ha_eq : (4 * Real.sqrt 2 / c_p) * (r / Dcur) = a₀ * (1 / 2 : ℝ) ^ (K - m) := by
            dsimp only [a₀, r, Dcur]
            rw [one_div_pow]
            field_simp [hΔ.ne', hτ_pos.ne', hcp_pos.ne',
              (pow_pos (by norm_num : (0 : ℝ) < 2) (K - m)).ne']
          refine le_trans ?_ hspec
          apply Real.exp_le_exp.mpr
          dsimp only [loss]
          rw [← ha_eq]
          dsimp only [k, c_p, pr, n]
          linarith
      let Dsub : ∀ C : Finset X, PMF (Finpartition (Finset.univ : Finset C)) := fun C ↦
        if hdiamC : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Dcur then (hcluster_step C hdiamC).choose
        else PMF.pure (fiberFinpartition (id : C → C))
      obtain ⟨Dnext, hDnext_supp, hDnext_prob⟩ := exists_refine_decomp Dm Dsub
      refine ⟨Dnext, ?_, ?_⟩
      · intro P' hP'
        rw [isBoundedDiamPartition_iff]
        intro A hA x hx y hy
        obtain ⟨P, hP, C, hC, Q, hQ, A', hA', rfl⟩ := hDnext_supp P' hP' A hA
        have hdiamC : ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ Dcur :=
          isBoundedDiamPartition_iff.mp (hDm_diam P hP) C hC
        have hDsub_eq : Dsub C = (hcluster_step C hdiamC).choose := by
          dsimp only [Dsub]; rw [dite_eq_left_of_eq_true (eq_true hdiamC)]
        rw [hDsub_eq] at hQ
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        have hdist_sub : dist a b ≤ Dcur / 2 :=
          isBoundedDiamPartition_iff.mp ((hcluster_step C hdiamC).choose_spec.1 Q hQ)
            A' hA' a ha b hb
        have hhalf : Dcur / 2 = (2 : ℝ) ^ (K - (m + 1)) * Δ := by
          dsimp only [Dcur]
          have hpow : (2 : ℝ) ^ (K - m) = 2 * (2 : ℝ) ^ (K - (m + 1)) := by
            rw [show K - m = (K - (m + 1)) + 1 by omega, pow_succ]; ring
          rw [hpow]; ring
        rwa [← hhalf]
      · intro x y hxy
        have hη_step : ∀ P ∈ Dm.support, ∀ C ∈ P.parts, ∀ (hx : x ∈ C) (hy : y ∈ C),
            Real.exp (-loss m) ≤ samePartProb (Dsub C) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro P hP C hC hx hy
          have hdiamC : ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ Dcur :=
            isBoundedDiamPartition_iff.mp (hDm_diam P hP) C hC
          have hDsub_eq : Dsub C = (hcluster_step C hdiamC).choose := by
            dsimp only [Dsub]; rw [dite_eq_left_of_eq_true (eq_true hdiamC)]
          rw [hDsub_eq]
          exact (hcluster_step C hdiamC).choose_spec.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have hstep := hDnext_prob x y (Real.exp (-loss m)) (Real.exp_pos _).le hη_step
        have hprev := hDm_prob x y hxy
        calc
          Real.exp (-u - ∑ i ∈ Finset.range (m + 1), loss i)
              = Real.exp ((-u - ∑ i ∈ Finset.range m, loss i) + -loss m) := by
            congr 1; rw [Finset.sum_range_succ]; ring
          _ = Real.exp (-u - ∑ i ∈ Finset.range m, loss i) * Real.exp (-loss m) :=
            Real.exp_add _ _
          _ ≤ samePartProb Dm x y * Real.exp (-loss m) :=
            mul_le_mul_of_nonneg_right hprev (Real.exp_pos _).le
          _ ≤ samePartProb Dnext x y := hstep
  obtain ⟨DK, hDK_diam, hDK_prob⟩ := hiter K le_rfl
  refine ⟨DK, isCappedDecomp_iff.mpr ⟨?_, ?_⟩⟩
  · intro P hP
    simpa using hDK_diam P hP
  · intro x y hxy
    have hsum_le_u : ∑ i ∈ Finset.range K, loss i ≤ u := by
      have hk_le : (k : ℝ) ≤ 100 * Real.log (n : ℝ) := by
        have h4 : (4 : ℝ) ≤ 100 * Real.log (n : ℝ) := by linarith only [hlogn_ge, hlog2_gt]
        have hceil : (⌈96 * Real.log (n : ℝ)⌉₊ : ℝ) + 1 ≤ 100 * Real.log (n : ℝ) := by
          have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 96 * Real.log (n : ℝ) by positivity)
          linarith only [hlt, hlogn_ge, hlog2_gt]
        have hmax : (k : ℝ) = max (4 : ℝ) ((⌈96 * Real.log (n : ℝ)⌉₊ : ℝ) + 1) := by
          dsimp only [k]; push_cast; rfl
        rw [hmax]
        exact max_le h4 hceil
      have hsqrt_k : Real.sqrt (k : ℝ) ≤ 10 * Real.sqrt (Real.log (n : ℝ)) := by
        calc
          Real.sqrt (k : ℝ) ≤ Real.sqrt (100 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hk_le
          _ = Real.sqrt 100 * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
          _ = 10 * Real.sqrt (Real.log (n : ℝ)) := by
            rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hgeom1 : ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (K - i) ≤ 1 :=
        sum_half_pow_reverse_le_one K
      have hgeom2 : ∑ i ∈ Finset.range K, ((1 / 2 : ℝ) ^ (K - i)) ^ 2 ≤ 1 := by
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hgeom1
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K - i) := by positivity
        have hle1 : (1 / 2 : ℝ) ^ (K - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith only [hnn, hle1]
      have hsum_split : ∑ i ∈ Finset.range K, loss i ≤
          26 * Real.sqrt (k : ℝ) * a₀ + 2 * (k : ℝ) * a₀ ^ 2 := by
        dsimp only [loss]
        rw [Finset.sum_add_distrib]
        have hlin : ∑ i ∈ Finset.range K, 26 * Real.sqrt (k : ℝ) * (a₀ * (1 / 2 : ℝ) ^ (K - i)) ≤
            26 * Real.sqrt (k : ℝ) * a₀ := by
          have h1 : ∑ i ∈ Finset.range K,
                26 * Real.sqrt (k : ℝ) * (a₀ * (1 / 2 : ℝ) ^ (K - i)) =
              (26 * Real.sqrt (k : ℝ) * a₀) * ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (K - i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1]
          have hnn : 0 ≤ 26 * Real.sqrt (k : ℝ) * a₀ := by positivity
          nlinarith only [hnn, hgeom1]
        have hquad : ∑ i ∈ Finset.range K,
              2 * (k : ℝ) * (a₀ * (1 / 2 : ℝ) ^ (K - i)) ^ 2 ≤
            2 * (k : ℝ) * a₀ ^ 2 := by
          have h1 : ∑ i ∈ Finset.range K, 2 * (k : ℝ) * (a₀ * (1 / 2 : ℝ) ^ (K - i)) ^ 2 =
              (2 * (k : ℝ) * a₀ ^ 2) * ∑ i ∈ Finset.range K, ((1 / 2 : ℝ) ^ (K - i)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1]
          have hnn : 0 ≤ 2 * (k : ℝ) * a₀ ^ 2 := by positivity
          nlinarith only [hnn, hgeom2]
        linarith only [hlin, hquad]
      have hterm1 : 26 * Real.sqrt (k : ℝ) * a₀ ≤ u / 2 := by
        have ha₀_nn : 0 ≤ a₀ := by positivity
        have hstep1 : 26 * Real.sqrt (k : ℝ) * a₀ ≤
            (1040 * Real.sqrt 2 / (c_p * C)) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt t) := by
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_k (by norm_num : (0 : ℝ) ≤ 26)) ha₀_nn
          refine hmul.trans_eq ?_
          dsimp only [a₀, τ]
          field_simp [hcp_pos.ne', hC_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
          ring
        have hratio : Real.sqrt (Real.log (n : ℝ)) / Real.sqrt t ≤ 2 * Real.sqrt c * u := by
          have hsq_le : (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt t) ^ 2 ≤
              (2 * Real.sqrt c * u) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hlogn_pos.le, Real.sq_sqrt ht_pos.le,
              mul_pow, mul_pow, Real.sq_sqrt hc.le]
            dsimp only [u]
            have h1 : 1 ≤ c * (Real.log (n : ℝ) / t) := by
              rw [mul_div_assoc', one_le_div ht_pos]; exact htc
            have h2 : Real.log (n : ℝ) / t ≤ c * (Real.log (n : ℝ) / t) ^ 2 := by
              have hnn : 0 ≤ Real.log (n : ℝ) / t := by positivity
              nlinarith only [h1, hnn]
            calc
              Real.log (n : ℝ) / t ≤ c * (Real.log (n : ℝ) / t) ^ 2 := h2
              _ = 2 ^ 2 * c * (Real.log (n : ℝ) / (2 * t)) ^ 2 := by ring
          have hnn1 : 0 ≤ Real.sqrt (Real.log (n : ℝ)) / Real.sqrt t := by positivity
          have hnn2 : 0 ≤ 2 * Real.sqrt c * u := by positivity
          nlinarith only [hsq_le, hnn1, hnn2]
        have hcoef : 1040 * Real.sqrt 2 / (c_p * C) * (2 * Real.sqrt c) ≤ 1 / 2 := by
          have h1 : 4160 * Real.sqrt 2 * Real.sqrt c ≤ c_p * C := by
            have := (div_le_iff₀ hcp_pos).mp hC_lin
            linarith only [this]
          rw [mul_comm (1040 * Real.sqrt 2 / (c_p * C)), mul_div_assoc',
            div_le_div_iff₀ (mul_pos hcp_pos hC_pos) (by norm_num)]
          linarith only [h1]
        calc
          26 * Real.sqrt (k : ℝ) * a₀
              ≤ (1040 * Real.sqrt 2 / (c_p * C)) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt t) :=
            hstep1
          _ ≤ (1040 * Real.sqrt 2 / (c_p * C)) * (2 * Real.sqrt c * u) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (1040 * Real.sqrt 2 / (c_p * C) * (2 * Real.sqrt c)) * u := by ring
          _ ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right hcoef hu_pos.le
          _ = u / 2 := by ring
      have hterm2 : 2 * (k : ℝ) * a₀ ^ 2 ≤ u / 2 := by
        have ha₀_sq : a₀ ^ 2 = 32 / ((c_p * C) ^ 2 * t) := by
          dsimp only [a₀, τ]
          rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt ht_pos.le]
          field_simp [hcp_pos.ne', hC_pos.ne', ht_pos.ne']
          ring
        have hstep1 : 2 * (k : ℝ) * a₀ ^ 2 ≤ (12800 / (c_p * C) ^ 2) * u := by
          have h1 : 2 * (k : ℝ) * a₀ ^ 2 ≤ 2 * (100 * Real.log (n : ℝ)) * a₀ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_le (by norm_num)) (sq_nonneg a₀)
          refine h1.trans_eq ?_
          rw [ha₀_sq]
          dsimp only [u]
          field_simp [hcp_pos.ne', hC_pos.ne', ht_pos.ne']
          ring
        have hcoef : 12800 / (c_p * C) ^ 2 ≤ 1 / 2 := by
          have h1 : (160 : ℝ) ≤ c_p * C := by
            have := (div_le_iff₀ hcp_pos).mp hC_quad
            linarith only [this]
          have hsq : (160 : ℝ) ^ 2 ≤ (c_p * C) ^ 2 := by
            nlinarith only [h1]
          rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos hcp_pos hC_pos)) (by norm_num)]
          linarith only [hsq]
        calc
          2 * (k : ℝ) * a₀ ^ 2 ≤ (12800 / (c_p * C) ^ 2) * u := hstep1
          _ ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right hcoef hu_pos.le
          _ = u / 2 := by ring
      linarith only [hsum_split, hterm1, hterm2]
    have hexp_eq : (n : ℝ) ^ (-(1 / t)) = Real.exp (-2 * u) := by
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1
      dsimp only [u]
      field_simp [ht_pos.ne']
    rw [hexp_eq]
    have hmono : Real.exp (-2 * u) ≤ Real.exp (-u - ∑ i ∈ Finset.range K, loss i) :=
      Real.exp_le_exp.mpr (by linarith only [hsum_le_u])
    exact hmono.trans (hDK_prob x y hxy)

end LpCappedDecomp

end Papers.arxiv_2608_08706
