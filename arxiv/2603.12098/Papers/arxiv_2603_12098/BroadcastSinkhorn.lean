module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.KLProjection
public import Mathlib.Logic.Relation
public import TauCeti.Data.Matrix.BirkhoffContraction
public import TauCeti.Data.Matrix.Sinkhorn.Basic
public import TauCeti.Data.Matrix.Sinkhorn.Rate
import Papers.arxiv_2603_12098.UniformBroadcastCounterexamples
import TauCeti.Data.Matrix.Scaling.Support
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Broadcasting Sinkhorn-Schrodinger Scaling, Gauge Uniqueness, and `K = 2` Convergence

Formalizes Algorithm 1 and Proposition 3 for the repaired broadcasting Sinkhorn-Schrodinger
iteration `dampedSinkhornBroadcastStep` (`main.tex:395-477`,
`alg:sinkhorn-broadcast-nonuniform`), covering specialization to `k = 2` / `K = 2`, projective
gauge symmetry, positivity and one-step row normalization, fixed-point characterization and
Slater existence, projective gauge uniqueness under bipartite or receiver-swap connectedness,
exact reduction to `TauCeti` Sinkhorn scaling with Birkhoff-contraction linear convergence at
`K = 2`, and the non-degenerate `2`-vertex witness `broadcastSinkhorn_positive_witness_fin2`.
General `K ≥ 2` linear convergence and mixed-arity witnesses live in
`BroadcastSinkhornConvergence.lean`. All results use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix TauCeti

private lemma broadcastScale_two_prior {n : ℕ} (p u v : Fin n → ℝ) (A : CubicalTensor 2 n)
    (a r : Fin n) :
    broadcastScale (broadcastPrior p A) u v ![a, r] = p a * A ![a, r] * u a * v r := by
  rw [broadcastScale_two_apply, broadcastPrior_apply_of_pos Nat.zero_lt_two]; rfl

private lemma broadcastArityScale_nonneg_at {k n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {A : CubicalTensor k n} (hA : IsNonnegTensor A) {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) (j : Fin k → Fin n) :
    0 ≤ broadcastArityScale k n (broadcastPrior p A) u v j :=
  isNonnegTensor_iff.mp (isNonnegTensor_broadcastArityScale
    (isNonnegTensor_broadcastPrior (fun i ↦ (hp i).le) hA) (fun i ↦ (hu i).le) hv) j

private lemma broadcastArityScale_pos_at {k n : ℕ} (hk : 0 < k) {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) {A : CubicalTensor k n} {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) {j : Fin k → Fin n} (hAj : 0 < A j) :
    0 < broadcastArityScale k n (broadcastPrior p A) u v j := by
  rw [broadcastArityScale_apply, broadcastScale_apply_of_pos hk, broadcastPrior_apply_of_pos hk]
  exact mul_pos (mul_pos (mul_pos (hp _) hAj) (hu _))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hv (j i)) _)

/-! ### Specialization at `k = 2` and Projective Gauge Symmetry -/

/-- At arity `k = 2`, `broadcastArityScale` coincides with unexponentiated `broadcastScale`. -/
theorem broadcastArityScale_two (n : ℕ) (K : CubicalTensor 2 n) (u v : Fin n → ℝ) :
    broadcastArityScale 2 n K u v = broadcastScale K u v := by
  rw [broadcastArityScale_def]; congr 1; funext r; norm_num

/-- At `K = 2`, `dampedSinkhornBroadcastStep` coincides with `sinkhornBroadcastStep`. -/
theorem dampedSinkhornBroadcastStep_two (n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    dampedSinkhornBroadcastStep 2 n lam p A uv = sinkhornBroadcastStep 2 n lam p A uv := by
  rw [dampedSinkhornBroadcastStep_def, sinkhornBroadcastStep_def]
  simp only [broadcastPhi_apply, broadcastEta_apply, Finset.Icc_self, Finset.sum_singleton,
    broadcastArityScale_two]

/-- Projective gauge symmetry of `broadcastArityScale` under `(u, v) ↦ (c • u, c⁻¹ • v)`. -/
theorem broadcastArityScale_gauge {k n : ℕ} (hk : 2 ≤ k) (K : CubicalTensor k n)
    {c : ℝ} (hc : 0 < c) (u v : Fin n → ℝ) (hv : ∀ r, 0 ≤ v r) :
    broadcastArityScale k n K (c • u) (c⁻¹ • v) = broadcastArityScale k n K u v := by
  have hk0 : 0 < k := by omega
  have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ 0 < i.val
  have hcard : #S = k - 1 := by
    rw [show S = Finset.univ.erase ⟨0, hk0⟩ from by ext ⟨i, hi⟩; simp [S, Fin.ext_iff]; omega,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  let α : ℝ := (1 : ℝ) / ((k - 1 : ℕ) : ℝ)
  ext j
  simp only [broadcastArityScale_apply, broadcastScale_apply_of_pos hk0, Pi.smul_apply,
    smul_eq_mul]
  have hprod : (∏ i ∈ S, (c⁻¹ * v (j i)) ^ α) = c⁻¹ * ∏ i ∈ S, (v (j i)) ^ α := by
    rw [Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow (inv_pos.mpr hc).le (hv (j i)),
      Finset.prod_mul_distrib, Finset.prod_const, hcard, ← Real.rpow_natCast,
      ← Real.rpow_mul (inv_pos.mpr hc).le,
      show α * ((k - 1 : ℕ) : ℝ) = 1 by dsimp [α]; field_simp [hk1], Real.rpow_one]
  change K j * (c * u (j ⟨0, hk0⟩)) * (∏ i ∈ S, (c⁻¹ * v (j i)) ^ α) =
    K j * u (j ⟨0, hk0⟩) * ∏ i ∈ S, (v (j i)) ^ α
  rw [hprod]; field_simp [hc.ne']

/-- Projective gauge equivariance of `dampedSinkhornBroadcastStep`. -/
theorem dampedSinkhornBroadcastStep_gauge {K n : ℕ} (_hK : 2 ≤ K) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) {c : ℝ} (hc : 0 < c) (u v : Fin n → ℝ) (hv : ∀ r, 0 ≤ v r) :
    dampedSinkhornBroadcastStep K n lam p A (c • u, c⁻¹ • v) =
      (c • (dampedSinkhornBroadcastStep K n lam p A (u, v)).1,
       c⁻¹ • (dampedSinkhornBroadcastStep K n lam p A (u, v)).2) := by
  rw [dampedSinkhornBroadcastStep_def, dampedSinkhornBroadcastStep_def]; dsimp only
  let phi (u' v' : Fin n → ℝ) (a : Fin n) := ∑ k ∈ Finset.Icc 2 K,
    lam k * broadcastRowSum (broadcastArityScale k n (broadcastPrior p (A k)) u' v') a
  have hphi (a : Fin n) : phi (c • u) (c⁻¹ • v) a = phi u v a := Finset.sum_congr rfl fun k hk ↦
    by rw [broadcastArityScale_gauge (Finset.mem_Icc.mp hk).1 _ hc u v hv]
  have hu' : (fun a ↦ (c • u) a / phi (c • u) (c⁻¹ • v) a) = c • fun a ↦ u a / phi u v a :=
    funext fun a ↦ by simp only [hphi a, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  refine Prod.ext hu' (funext fun r ↦ ?_); dsimp only
  change _ * (_ / ∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep (broadcastArityScale k n
    (broadcastPrior p (A k)) (fun a ↦ (c • u) a / phi (c • u) (c⁻¹ • v) a) (c⁻¹ • v)) p r) = _
  rw [hu', Finset.sum_congr rfl fun k hk ↦ by
    rw [broadcastArityScale_gauge (Finset.mem_Icc.mp hk).1 _ hc _ v hv]]
  dsimp only [phi]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### Positivity and One-Step Row Normalization -/

/-- One step of `dampedSinkhornBroadcastStep` preserves strict positivity of `(u, v)` and
normalizes the mixture row marginal `φ(u⁺, v) = 1`. -/
theorem dampedSinkhornBroadcastStep_pos_and_phi {K n : ℕ} (_hK : 2 ≤ K) {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {A : LayeredTensor n} (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hPiv : ∀ a : Fin n, ∃ k, ∃ hk : k ∈ Finset.Icc 2 K, ∃ j : Fin k → Fin n,
      j ⟨0, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = a ∧ 0 < lam k ∧ 0 < A k j)
    (hRec : ∀ r : Fin n, ∃ k, ∃ hk : k ∈ Finset.Icc 2 K, ∃ j : Fin k → Fin n,
      j ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = r ∧ 0 < lam k ∧ 0 < A k j)
    {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    let uv' := dampedSinkhornBroadcastStep K n lam p A (u, v)
    (∀ i, 0 < uv'.1 i) ∧ (∀ i, 0 < uv'.2 i) ∧
      ∀ a : Fin n, ∑ k ∈ Finset.Icc 2 K, lam k *
        broadcastRowSum (broadcastArityScale k n (broadcastPrior p (A k)) uv'.1 v) a = 1 := by
  intro uv'
  let phi : Fin n → ℝ := fun a ↦ ∑ k ∈ Finset.Icc 2 K,
    lam k * broadcastRowSum (broadcastArityScale k n (broadcastPrior p (A k)) u v) a
  have hphi_pos (a : Fin n) : 0 < phi a := by
    obtain ⟨k₀, hk₀, j₀, hj₀, hlam₀, hA₀⟩ := hPiv a
    have hk2 : 2 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
    have h1 : broadcastArityScale k₀ n (broadcastPrior p (A k₀)) u v j₀ ≤
        broadcastRowSum (broadcastArityScale k₀ n (broadcastPrior p (A k₀)) u v) a := by
      rw [broadcastRowSum_of_pos (by omega)]
      exact Finset.single_le_sum (fun j _ ↦ broadcastArityScale_nonneg_at hp (hA k₀ hk₀) hu hv j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)
    refine lt_of_lt_of_le (mul_pos hlam₀ (lt_of_lt_of_le
      (broadcastArityScale_pos_at (by omega) hp hu hv hA₀) h1)) ?_
    dsimp only [phi]; apply Finset.single_le_sum _ hk₀
    intro k hk; rw [broadcastRowSum_of_pos (by have := (Finset.mem_Icc.mp hk).1; omega)]
    exact mul_nonneg (hlam k hk)
      (Finset.sum_nonneg fun j _ ↦ broadcastArityScale_nonneg_at hp (hA k hk) hu hv j)
  have hu'_eq : uv'.1 = fun a ↦ u a / phi a := by
    dsimp [uv']; rw [dampedSinkhornBroadcastStep_def]
  have hu'_pos (a : Fin n) : 0 < uv'.1 a := by rw [hu'_eq]; exact div_pos (hu a) (hphi_pos a)
  have hrow_one (a : Fin n) : ∑ k ∈ Finset.Icc 2 K, lam k * broadcastRowSum
      (broadcastArityScale k n (broadcastPrior p (A k)) uv'.1 v) a = 1 := by
    have hscale (k : ℕ) (hk : k ∈ Finset.Icc 2 K) : broadcastRowSum
        (broadcastArityScale k n (broadcastPrior p (A k)) uv'.1 v) a = (phi a)⁻¹ *
          broadcastRowSum (broadcastArityScale k n (broadcastPrior p (A k)) u v) a := by
      have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [broadcastRowSum_of_pos hk0, broadcastRowSum_of_pos hk0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [broadcastArityScale_apply, broadcastScale_apply_of_pos hk0,
        broadcastPrior_apply_of_pos hk0, (Finset.mem_filter.mp hj).2, hu'_eq, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hscale k hk, ← mul_assoc, mul_comm (lam k),
        mul_assoc], ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hphi_pos a).ne'
  let eta : Fin n → ℝ := fun r ↦ ∑ k ∈ Finset.Icc 2 K,
    lam k * broadcastStep (broadcastArityScale k n (broadcastPrior p (A k)) uv'.1 v) p r
  have heta_pos (r : Fin n) : 0 < eta r := by
    obtain ⟨k₀, hk₀, j₀, hj₀, hlam₀, hA₀⟩ := hRec r
    have hk2 : 2 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
    have h1 : p (j₀ ⟨0, by omega⟩) *
        broadcastArityScale k₀ n (broadcastPrior p (A k₀)) uv'.1 v j₀ ≤
        broadcastStep (broadcastArityScale k₀ n (broadcastPrior p (A k₀)) uv'.1 v) p r := by
      rw [broadcastStep_of_two_le hk2]
      apply Finset.single_le_sum _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)
      exact fun j _ ↦ mul_nonneg (hp _).le
        (broadcastArityScale_nonneg_at hp (hA k₀ hk₀) hu'_pos hv j)
    refine lt_of_lt_of_le (mul_pos hlam₀ (lt_of_lt_of_le
      (mul_pos (hp _) (broadcastArityScale_pos_at (by omega) hp hu'_pos hv hA₀)) h1)) ?_
    dsimp only [eta]; apply Finset.single_le_sum _ hk₀
    intro k hk; rw [broadcastStep_of_two_le (Finset.mem_Icc.mp hk).1]
    exact mul_nonneg (hlam k hk) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hp _).le (broadcastArityScale_nonneg_at hp (hA k hk) hu'_pos hv j))
  refine ⟨hu'_pos, fun r ↦ ?_, hrow_one⟩
  dsimp [uv']; rw [dampedSinkhornBroadcastStep_def]; dsimp only
  change 0 < v r * (p r / ∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep
    (broadcastArityScale k n (broadcastPrior p (A k)) (fun a ↦ u a / phi a) v) p r)
  rw [← hu'_eq]; exact mul_pos (hv r) (div_pos (hp r) (heta_pos r))

/-- At `K = 2`, one step gives exact stationarity `η(u⁺, v⁺) = p`. -/
theorem dampedSinkhornBroadcastStep_two_eta {n : ℕ} {lam : ℕ → ℝ} (hlam : 0 < lam 2)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {A : LayeredTensor n} (hA : IsNonnegTensor (A 2))
    (hPiv : ∀ a : Fin n, ∃ r : Fin n, 0 < A 2 ![a, r])
    (hRec : ∀ r : Fin n, ∃ a : Fin n, 0 < A 2 ![a, r])
    {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    let uv' := dampedSinkhornBroadcastStep 2 n lam p A (u, v)
    broadcastEta 2 n lam p A uv'.1 uv'.2 = p := by
  intro uv'; have hIcc : (Finset.Icc 2 2 : Finset ℕ) = {2} := by decide
  have hu'_pos : ∀ a, 0 < uv'.1 a := (dampedSinkhornBroadcastStep_pos_and_phi (K := 2) le_rfl
    (fun k hk ↦ by rw [hIcc, Finset.mem_singleton] at hk; subst hk; exact hlam.le) hp
    (fun k hk ↦ by rw [hIcc, Finset.mem_singleton] at hk; subst hk; exact hA)
    (fun a ↦ let ⟨r, hr⟩ := hPiv a; ⟨2, by simp, ![a, r], rfl, hlam, hr⟩)
    (fun r ↦ let ⟨a, ha⟩ := hRec r; ⟨2, by simp, ![a, r], rfl, hlam, ha⟩) hu hv).1
  let eta : Fin n → ℝ := fun r ↦
    lam 2 * broadcastStep (broadcastScale (broadcastPrior p (A 2)) uv'.1 v) p r
  have heta_pos (r : Fin n) : 0 < eta r := by
    obtain ⟨a, ha⟩ := hRec r; dsimp [eta]; rw [broadcastStep_two, ← broadcastArityScale_two]
    refine mul_pos hlam (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a' _ ↦
      mul_nonneg (hp a').le (broadcastArityScale_nonneg_at hp hA hu'_pos hv ![a', r]))
      (Finset.mem_univ a)))
    rw [broadcastArityScale_two, broadcastScale_two_prior]
    exact mul_pos (hp a) (mul_pos (mul_pos (mul_pos (hp a) ha) (hu'_pos a)) (hv r))
  have hv'_eq (r : Fin n) : uv'.2 r = v r * (p r / eta r) := by
    have hu1 : (fun a ↦ u a / ∑ k ∈ Finset.Icc 2 2, lam k * broadcastRowSum
        (broadcastArityScale k n (broadcastPrior p (A k)) u v) a) = uv'.1 := by
      dsimp [uv']; rw [dampedSinkhornBroadcastStep_def]
    dsimp [uv']; rw [dampedSinkhornBroadcastStep_def]; dsimp only
    rw [hu1, hIcc, Finset.sum_singleton, broadcastArityScale_two]
  ext r; rw [broadcastEta_apply, hIcc, Finset.sum_singleton, broadcastStep_two]
  simp_rw [fun a ↦ show p a * broadcastScale (broadcastPrior p (A 2)) uv'.1 uv'.2 ![a, r] =
      (p r / eta r) * (p a * broadcastScale (broadcastPrior p (A 2)) uv'.1 v ![a, r]) by
    rw [broadcastScale_two_prior, broadcastScale_two_prior, hv'_eq r]; ring, ← Finset.mul_sum]
  rw [show lam 2 * ((p r / eta r) * ∑ a : Fin n,
      p a * broadcastScale (broadcastPrior p (A 2)) uv'.1 v ![a, r]) =
    (p r / eta r) * eta r from by dsimp [eta]; rw [broadcastStep_two]; ring]
  exact div_mul_cancel₀ _ (heta_pos r).ne'

/-! ### Fixed-Point Characterization, Optimality, and Slater Existence -/

/-- A positive pair `(u, v)` is a fixed point of `dampedSinkhornBroadcastStep` if and only if the
induced scaled tensor family is feasible in `NonuniformBroadcastFeasible`. -/
theorem dampedSinkhornBroadcastStep_fixedPoint_iff {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    (hp : ∀ i, 0 < p i) {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    let BStar : LayeredTensor n := fun k ↦
      if k ∈ Finset.Icc 2 K then broadcastArityScale k n (broadcastPrior p (A k)) u v else 0
    dampedSinkhornBroadcastStep K n lam p A (u, v) = (u, v) ↔
      BStar ∈ NonuniformBroadcastFeasible K n lam p A := by
  intro BStar
  let phi : Fin n → ℝ := fun a ↦ ∑ k ∈ Finset.Icc 2 K,
    lam k * broadcastRowSum (broadcastArityScale k n (broadcastPrior p (A k)) u v) a
  have hB {k : ℕ} (hk : k ∈ Finset.Icc 2 K) :
      BStar k = broadcastArityScale k n (broadcastPrior p (A k)) u v :=
    ite_eq_left_iff.mpr fun h ↦ absurd hk h
  have hphi_eq (a : Fin n) : ∑ k ∈ Finset.Icc 2 K, lam k * broadcastRowSum (BStar k) a = phi a :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hB hk]
  have hstep_eq : nonuniformBroadcastStep K n lam BStar p = fun r ↦ ∑ k ∈ Finset.Icc 2 K,
      lam k * broadcastStep (broadcastArityScale k n (broadcastPrior p (A k)) u v) p r := by
    ext r; rw [nonuniformBroadcastStep_apply]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hB hk]
  constructor
  · intro hfix; rw [dampedSinkhornBroadcastStep_def] at hfix
    have hu_eq : (fun a ↦ u a / phi a) = u := congrArg Prod.fst hfix
    have hphi_one (a : Fin n) : phi a = 1 := by
      have hdiv := congr_fun hu_eq a
      rw [div_eq_iff (fun h0 ↦ by rw [h0, div_zero] at hdiv; exact (hu a).ne' hdiv.symm)] at hdiv
      exact mul_left_cancel₀ (hu a).ne' (by linarith)
    have hv_eq := congrArg Prod.snd hfix; dsimp only at hv_eq; rw [hu_eq] at hv_eq
    have heta_eq (r : Fin n) : (∑ k ∈ Finset.Icc 2 K, lam k *
        broadcastStep (broadcastArityScale k n (broadcastPrior p (A k)) u v) p r) = p r := by
      have h1 : p r / (∑ k ∈ Finset.Icc 2 K, lam k *
          broadcastStep (broadcastArityScale k n (broadcastPrior p (A k)) u v) p r) = 1 :=
        mul_left_cancel₀ (hv r).ne' (by simpa using congr_fun hv_eq r)
      exact ((div_eq_one_iff_eq (fun h0 ↦ by rw [h0, div_zero] at h1; norm_num at h1)).mp h1).symm
    rw [mem_nonuniformBroadcastFeasible_iff, mem_nonuniformBroadcastAdmissible_iff]
    refine ⟨⟨fun k hk ↦ hB hk ▸ ⟨isNonnegTensor_broadcastArityScale (isNonnegTensor_broadcastPrior
        (fun i ↦ (hp i).le) (hA k hk).1) (fun i ↦ (hu i).le) hv,
        isFrontSymmetric_broadcastArityScale (isFrontSymmetric_broadcastPrior p (hA k hk).2) u v⟩,
      fun a ↦ (hphi_eq a).trans (hphi_one a), by rw [hstep_eq]; exact funext heta_eq⟩,
      fun k hk ↦ by
        have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [hB hk]; exact supportSubset_iff.mpr fun j h0 ↦
          ((hasSameSupport_iff.mp (hasSameSupport_broadcastArityScale hk0 _ hu hv) j).trans
            (hasSameSupport_iff.mp (hasSameSupport_broadcastPrior hk0 hp (A k)) j)).mpr h0,
      fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk⟩
  · intro hFeas
    rcases mem_nonuniformBroadcastAdmissible_iff.mp
      (mem_nonuniformBroadcastFeasible_iff.mp hFeas).1 with ⟨_, hRow, hStep⟩
    have hu' : (fun a ↦ u a / phi a) = u := funext fun a ↦ by rw [← hphi_eq a, hRow a, div_one]
    rw [dampedSinkhornBroadcastStep_def]; dsimp only
    change (fun a ↦ u a / phi a, _) = (u, v); rw [hu']; congr 1; funext r
    have hsr := congr_fun hStep r; rw [hstep_eq] at hsr; dsimp only at hsr
    rw [hsr, div_self (hp r).ne', mul_one]

/-- Every positive fixed point of `dampedSinkhornBroadcastStep` induces the unique global
minimizer of `nonuniformPivotBroadcastKL K n lam p · A`. -/
theorem dampedSinkhornBroadcastStep_fixedPoint_min {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hfix : dampedSinkhornBroadcastStep K n lam p A (u, v) = (u, v)) :
    let BStar : LayeredTensor n := fun k ↦
      if k ∈ Finset.Icc 2 K then broadcastArityScale k n (broadcastPrior p (A k)) u v else 0
    BStar ∈ NonuniformBroadcastFeasible K n lam p A ∧
      (∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
        nonuniformPivotBroadcastKL K n lam p BStar A ≤
          nonuniformPivotBroadcastKL K n lam p B A) ∧
      ∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
        nonuniformPivotBroadcastKL K n lam p B A ≤
          nonuniformPivotBroadcastKL K n lam p BStar A → B = BStar := by
  intro BStar
  exact nonuniformPivotBroadcastKL_min_of_broadcastArityScale hlam hp (fun k hk ↦ (hA k hk).1)
    hu hv (mem_nonuniformBroadcastFeasible_iff.mp ((dampedSinkhornBroadcastStep_fixedPoint_iff hA
      (mem_posProbSimplex_iff.mp hp).2 hu hv).mp hfix)).1
    (fun k hk ↦ by dsimp [BStar]; simp only [hk, ↓reduceIte])
    (fun k hk ↦ by dsimp [BStar]; simp only [hk, ↓reduceIte])

/-- Any two positive fixed points of `dampedSinkhornBroadcastStep` induce the exact same optimal
transition tensor family. -/
theorem dampedSinkhornBroadcastStep_fixedPoint_unique_tensor {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    {u₁ v₁ u₂ v₂ : Fin n → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hv₁ : ∀ i, 0 < v₁ i)
    (hu₂ : ∀ i, 0 < u₂ i) (hv₂ : ∀ i, 0 < v₂ i)
    (hfix₁ : dampedSinkhornBroadcastStep K n lam p A (u₁, v₁) = (u₁, v₁))
    (hfix₂ : dampedSinkhornBroadcastStep K n lam p A (u₂, v₂) = (u₂, v₂)) :
    (fun k ↦ if k ∈ Finset.Icc 2 K then
        broadcastArityScale k n (broadcastPrior p (A k)) u₁ v₁ else 0) =
      fun k ↦ if k ∈ Finset.Icc 2 K then
        broadcastArityScale k n (broadcastPrior p (A k)) u₂ v₂ else 0 :=
  ((dampedSinkhornBroadcastStep_fixedPoint_min hlam hp hA hu₁ hv₁ hfix₁).2.2 _
    (dampedSinkhornBroadcastStep_fixedPoint_min hlam hp hA hu₂ hv₂ hfix₂).1
    ((dampedSinkhornBroadcastStep_fixedPoint_min hlam hp hA hu₂ hv₂ hfix₂).2.1 _
      (dampedSinkhornBroadcastStep_fixedPoint_min hlam hp hA hu₁ hv₁ hfix₁).1)).symm

/-- Existence of a strictly positive fixed point of `dampedSinkhornBroadcastStep` under a Slater
relative-interior assumption on `NonuniformBroadcastFeasible`. -/
theorem exists_dampedSinkhornBroadcastStep_fixedPoint {K n : ℕ} (hK : 2 ≤ K) {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    (hSlater : ∃ B₀ ∈ NonuniformBroadcastFeasible K n lam p A,
      ∀ k ∈ Finset.Icc 2 K, HasSameSupport (B₀ k) (A k)) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      dampedSinkhornBroadcastStep K n lam p A (u, v) = (u, v) := by
  rcases hSlater with ⟨B₀, hB₀, hSupp₀⟩
  obtain ⟨BStar, ⟨hBStar, hMin⟩, _⟩ :=
    existsUnique_nonuniformPivotBroadcast_merw_min hK hlam hp ⟨B₀, hB₀⟩
  obtain ⟨u, v, hu, hv, hForm⟩ := exists_broadcastArityScale_of_nonuniformPivotBroadcast_min
    hK hlam hp hA ⟨B₀, hB₀, hSupp₀⟩ hBStar hMin
  have hZero := (mem_nonuniformBroadcastFeasible_iff.mp hBStar).2.2
  have hEq : (fun k ↦ if k ∈ Finset.Icc 2 K then
      broadcastArityScale k n (broadcastPrior p (A k)) u v else 0) = BStar := by
    funext k; split_ifs with hk <;> [exact (hForm k hk).symm; exact (hZero k hk).symm]
  exact ⟨u, v, hu, hv, (dampedSinkhornBroadcastStep_fixedPoint_iff hA
    (mem_posProbSimplex_iff.mp hp).2 hu hv).mpr (hEq ▸ hBStar)⟩

/-! ### Projective Gauge Uniqueness of Fixed Points -/

/-- Projective gauge uniqueness `(u₂, v₂) = (c • u₁, c⁻¹ • v₁)` when the support of layer `2`
is connected as a bipartite graph on `Fin n ⊕ Fin n`. -/
theorem dampedSinkhornBroadcastStep_fixedPoint_gauge_bipartite2 {K n : ℕ} (hK : 2 ≤ K)
    (hn : 0 < n) {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ}
    (hp : p ∈ PosProbSimplex n) {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    (hConn : ∀ x y : Fin n ⊕ Fin n, Relation.EqvGen (fun x y : Fin n ⊕ Fin n ↦
      ∃ a r : Fin n, (x = Sum.inl a ∧ y = Sum.inr r ∨ x = Sum.inr r ∧ y = Sum.inl a) ∧
        0 < A 2 ![a, r]) x y)
    {u₁ v₁ u₂ v₂ : Fin n → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hv₁ : ∀ i, 0 < v₁ i)
    (hu₂ : ∀ i, 0 < u₂ i) (hv₂ : ∀ i, 0 < v₂ i)
    (hfix₁ : dampedSinkhornBroadcastStep K n lam p A (u₁, v₁) = (u₁, v₁))
    (hfix₂ : dampedSinkhornBroadcastStep K n lam p A (u₂, v₂) = (u₂, v₂)) :
    ∃ c : ℝ, 0 < c ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hT := congrFun (dampedSinkhornBroadcastStep_fixedPoint_unique_tensor hlam hp hA hu₁ hv₁
    hu₂ hv₂ hfix₁ hfix₂) 2
  simp only [Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, ↓reduceIte, broadcastArityScale_two] at hT
  have hEdge {a r : Fin n} (hAr : 0 < A 2 ![a, r]) : u₂ a / u₁ a = v₁ r / v₂ r := by
    have hpt := congrFun hT ![a, r]
    rw [broadcastScale_two_prior, broadcastScale_two_prior] at hpt
    have huv := mul_left_cancel₀ (mul_pos (hp_pos a) hAr).ne' (by linear_combination hpt :
      (p a * A 2 ![a, r]) * (u₁ a * v₁ r) = (p a * A 2 ![a, r]) * (u₂ a * v₂ r))
    rw [div_eq_div_iff (hu₁ a).ne' (hv₂ r).ne']; linarith
  let f : Fin n ⊕ Fin n → ℝ := Sum.elim (fun a ↦ u₂ a / u₁ a) (fun r ↦ v₁ r / v₂ r)
  have hEq (x y : Fin n ⊕ Fin n) : f x = f y := by
    refine (hConn x y).rec (fun _ _ h ↦ ?_) (fun _ ↦ rfl) (fun _ _ _ h ↦ h.symm)
      (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    rcases h with ⟨a, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hAr⟩
    · exact hEdge hAr
    · exact (hEdge hAr).symm
  let a₀ : Fin n := ⟨0, hn⟩; let c : ℝ := u₂ a₀ / u₁ a₀
  refine ⟨c, div_pos (hu₂ a₀) (hu₁ a₀), funext fun a ↦ ?_, funext fun r ↦ ?_⟩
  · have ha : u₂ a / u₁ a = c := hEq (Sum.inl a) (Sum.inl a₀)
    rw [Pi.smul_apply, smul_eq_mul, ← ha, div_mul_cancel₀ _ (hu₁ a).ne']
  · have hr : v₁ r / v₂ r = c := hEq (Sum.inr r) (Sum.inl a₀)
    rw [Pi.smul_apply, smul_eq_mul, ← hr, inv_div, div_mul_cancel₀ _ (hv₁ r).ne']

/-- Projective gauge uniqueness `(u₂, v₂) = (c • u₁, c⁻¹ • v₁)` for any `K ≥ 2` when the
receiver-swap relation across positive-weight hyperedges connects `Fin n`. -/
theorem dampedSinkhornBroadcastStep_fixedPoint_gauge_receiverSwap {K n : ℕ} (_hK : 2 ≤ K)
    (hn : 0 < n) {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ}
    (hp : p ∈ PosProbSimplex n) {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    (hConn : ∀ r₁ r₂ : Fin n, Relation.EqvGen (fun x y : Fin n ↦
      ∃ k, ∃ hk : k ∈ Finset.Icc 2 K, ∃ j₁ j₂ : Fin k → Fin n,
        0 < A k j₁ ∧ 0 < A k j₂ ∧
        j₁ ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = x ∧
        j₂ ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = y ∧
        ∀ i : Fin k, i ≠ ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ → j₁ i = j₂ i) r₁ r₂)
    {u₁ v₁ u₂ v₂ : Fin n → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hv₁ : ∀ i, 0 < v₁ i)
    (hu₂ : ∀ i, 0 < u₂ i) (hv₂ : ∀ i, 0 < v₂ i)
    (hfix₁ : dampedSinkhornBroadcastStep K n lam p A (u₁, v₁) = (u₁, v₁))
    (hfix₂ : dampedSinkhornBroadcastStep K n lam p A (u₂, v₂) = (u₂, v₂)) :
    ∃ c : ℝ, 0 < c ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hT := dampedSinkhornBroadcastStep_fixedPoint_unique_tensor hlam hp hA hu₁ hv₁ hu₂ hv₂
    hfix₁ hfix₂
  have hStep {x y : Fin n} (k : ℕ) (hk : k ∈ Finset.Icc 2 K) (j₁ j₂ : Fin k → Fin n)
      (hA₁ : 0 < A k j₁) (hA₂ : 0 < A k j₂)
      (hj₁ : j₁ ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = x)
      (hj₂ : j₂ ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = y)
      (heq : ∀ i : Fin k, i ≠ ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ → j₁ i = j₂ i) :
      v₂ x / v₁ x = v₂ y / v₁ y := by
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1; have hk0 : 0 < k := by omega
    let m₀ : Fin k := ⟨0, hk0⟩; let m₁ : Fin k := ⟨1, by omega⟩
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ 0 < i.val
    let α : ℝ := (1 : ℝ) / ((k - 1 : ℕ) : ℝ)
    have ha_eq : j₁ m₀ = j₂ m₀ := heq m₀ (fun h ↦ by simpa [m₀, m₁] using congrArg Fin.val h)
    have hm₁S : m₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, by norm_num [m₁]⟩
    set a := j₁ m₀; have hTk := congrFun hT k; simp only [hk, ↓reduceIte] at hTk
    have hEq_at (z : Fin n) (j : Fin k → Fin n) (hAz : 0 < A k j) (hja : j m₀ = a)
        (hjz : j m₁ = z) (hrest : ∀ v : Fin n → ℝ, (∏ i ∈ S.erase m₁, (v (j i)) ^ α) =
          ∏ i ∈ S.erase m₁, (v (j₁ i)) ^ α) :
        (v₂ z) ^ α / (v₁ z) ^ α = (u₁ a * ∏ i ∈ S.erase m₁, (v₁ (j₁ i)) ^ α) /
          (u₂ a * ∏ i ∈ S.erase m₁, (v₂ (j₁ i)) ^ α) := by
      have hpt := congrFun hTk j
      simp only [broadcastArityScale_apply, broadcastScale_apply_of_pos hk0,
        broadcastPrior_apply_of_pos hk0] at hpt
      have hs (v : Fin n → ℝ) : (∏ i ∈ S, (v (j i)) ^ α) =
          (v z) ^ α * ∏ i ∈ S.erase m₁, (v (j₁ i)) ^ α := by
        rw [← hjz, ← Finset.mul_prod_erase S _ hm₁S, hrest v]
      change p (j m₀) * A k j * u₁ (j m₀) * (∏ i ∈ S, (v₁ (j i)) ^ α) =
        p (j m₀) * A k j * u₂ (j m₀) * (∏ i ∈ S, (v₂ (j i)) ^ α) at hpt
      rw [hja, hs v₁, hs v₂] at hpt
      have hc := mul_left_cancel₀ (mul_pos (hp_pos a) hAz).ne' (by linear_combination hpt :
        (p a * A k j) * (u₁ a * (v₁ z ^ α * ∏ i ∈ S.erase m₁, (v₁ (j₁ i)) ^ α)) =
        (p a * A k j) * (u₂ a * (v₂ z ^ α * ∏ i ∈ S.erase m₁, (v₂ (j₁ i)) ^ α)))
      rw [div_eq_div_iff (Real.rpow_pos_of_pos (hv₁ z) _).ne' (mul_pos (hu₂ a)
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hv₂ _) _)).ne']; linarith
    have hrpow : (v₂ x / v₁ x) ^ α = (v₂ y / v₁ y) ^ α := by
      rw [Real.div_rpow (hv₂ x).le (hv₁ x).le, Real.div_rpow (hv₂ y).le (hv₁ y).le,
        hEq_at x j₁ hA₁ rfl hj₁ (fun _ ↦ rfl),
        ← hEq_at y j₂ hA₂ ha_eq.symm hj₂
          (fun v ↦ Finset.prod_congr rfl fun i hi ↦ by rw [heq i (Finset.mem_erase.mp hi).1])]
    have hpow := congrArg (· ^ (k - 1)) hrpow
    rwa [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos (hv₂ x) (hv₁ x)).le,
      ← Real.rpow_mul (div_pos (hv₂ y) (hv₁ y)).le,
      show α * ((k - 1 : ℕ) : ℝ) = 1 from one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_one] at hpow
  have hv_const (r₁ r₂ : Fin n) : v₂ r₁ / v₁ r₁ = v₂ r₂ / v₁ r₂ := by
    refine (hConn r₁ r₂).rec ?_ (fun _ ↦ rfl) (fun _ _ _ h ↦ h.symm) (fun _ _ _ _ _ ↦ Eq.trans)
    rintro _ _ ⟨k, hk, j₁, j₂, hA₁, hA₂, hj₁, hj₂, heq⟩
    exact hStep k hk j₁ j₂ hA₁ hA₂ hj₁ hj₂ heq
  let r₀ : Fin n := ⟨0, hn⟩; let c : ℝ := v₁ r₀ / v₂ r₀
  have hc : 0 < c := div_pos (hv₁ r₀) (hv₂ r₀)
  have hv₂_eq : v₂ = c⁻¹ • v₁ := funext fun r ↦ by
    rw [Pi.smul_apply, smul_eq_mul, inv_div, ← hv_const r r₀, div_mul_cancel₀ _ (hv₁ r).ne']
  have hRow₁ := (mem_nonuniformBroadcastAdmissible_iff.mp (mem_nonuniformBroadcastFeasible_iff.mp
    ((dampedSinkhornBroadcastStep_fixedPoint_iff hA hp_pos hu₁ hv₁).mp hfix₁)).1).2.1
  refine ⟨c, hc, funext fun a ↦ ?_, hv₂_eq⟩
  obtain ⟨k, hk, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hRow₁ a]; exact one_ne_zero)
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1; have hk0 : 0 < k := by omega
  have hrow_nz := right_ne_zero_of_mul (by simp only [hk, ↓reduceIte] at hknz; exact hknz)
  rw [broadcastRowSum_of_pos hk0] at hrow_nz
  obtain ⟨j, hj, hjnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrow_nz
  have hj0 : j ⟨0, hk0⟩ = a := (Finset.mem_filter.mp hj).2
  have hAj : 0 < A k j := lt_of_le_of_ne (isNonnegTensor_iff.mp (hA k hk).1 j) fun h0 ↦
    hjnz (by simp [broadcastArityScale_apply, broadcastScale_apply_of_pos hk0,
      broadcastPrior_apply_of_pos hk0, ← h0])
  have hTk := congrFun hT k; simp only [hk, ↓reduceIte] at hTk
  rw [← broadcastArityScale_gauge hk2 (broadcastPrior p (A k)) hc u₁ v₁
    (fun r ↦ (hv₁ r).le), ← hv₂_eq] at hTk
  have hpt := congrFun hTk j
  simp only [broadcastArityScale_apply, broadcastScale_apply_of_pos hk0,
    broadcastPrior_apply_of_pos hk0, Pi.smul_apply, smul_eq_mul, hj0] at hpt
  exact (mul_left_cancel₀ (mul_pos (hp_pos a) hAj).ne' (mul_right_cancel₀
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hv₂ _) _).ne' hpt)).symm

/-! ### Exact `K = 2` Sinkhorn Reduction and Linear Convergence -/

/-- The `n × n` Sinkhorn matrix `K₂(a, r) = λ₂ p_a² A^{(2)}_{a,r}` for arity `K = 2`. -/
def broadcastMatrix2 {n : ℕ} (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a r ↦ lam 2 * p a * p a * A 2 ![a, r]

/-- Defining formula of `broadcastMatrix2`. -/
theorem broadcastMatrix2_def {n : ℕ} (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n) :
    broadcastMatrix2 lam p A = Matrix.of fun a r ↦ lam 2 * p a * p a * A 2 ![a, r] := by rfl

/-- Entrywise evaluation of `broadcastMatrix2`. -/
@[simp]
theorem broadcastMatrix2_apply {n : ℕ} (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (a r : Fin n) :
    broadcastMatrix2 lam p A a r = lam 2 * p a * p a * A 2 ![a, r] := by rfl

private lemma broadcastMatrix2_pos {n : ℕ} {lam : ℕ → ℝ} (hlam : 0 < lam 2) {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) {A : LayeredTensor n} (hA : ∀ a r : Fin n, 0 < A 2 ![a, r])
    (a r : Fin n) : 0 < broadcastMatrix2 lam p A a r := by
  rw [broadcastMatrix2_apply]; exact mul_pos (mul_pos (mul_pos hlam (hp a)) (hp a)) (hA a r)

/-- Exact identification of `dampedSinkhornBroadcastStep 2` with `TauCeti` Sinkhorn updates on
`K₂ = broadcastMatrix2 lam p A`. -/
theorem dampedSinkhornBroadcastStep_two_eq_sinkhorn {n : ℕ} (hn : 0 < n) {lam : ℕ → ℝ}
    (hlam : 0 < lam 2) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {A : LayeredTensor n}
    (hA : ∀ a r : Fin n, 0 < A 2 ![a, r]) {u v : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    let K₂ := broadcastMatrix2 lam p A
    dampedSinkhornBroadcastStep 2 n lam p A (u, v) =
      (K₂.sinkhornUpdate p v, K₂ᵀ.sinkhornStep p p v) := by
  intro K₂; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK₂ : ∀ a r, 0 < K₂ a r := broadcastMatrix2_pos hlam hp hA
  rw [dampedSinkhornBroadcastStep_two, sinkhornBroadcastStep_def]; dsimp only
  have hu' : (fun a ↦ u a / broadcastPhi 2 n lam p A u v a) = K₂.sinkhornUpdate p v := by
    ext a; rw [broadcastPhi_apply, Finset.Icc_self, Finset.sum_singleton, broadcastRowSum_two,
      Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum]
    have hden : (∑ r : Fin n, K₂ a r * v r) ≠ 0 :=
      (Finset.sum_pos (fun r _ ↦ mul_pos (hK₂ a r) (hv r)) Finset.univ_nonempty).ne'
    have h12 : p a * (lam 2 * ∑ b, broadcastScale (broadcastPrior p (A 2)) u v ![a, b]) =
        u a * ∑ r : Fin n, K₂ a r * v r := by
      dsimp [K₂]; simp_rw [Finset.mul_sum, broadcastScale_two_prior, broadcastMatrix2_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [div_eq_div_iff (fun h0 ↦ hden ((mul_eq_zero.mp (h12.symm.trans
        (by rw [h0, mul_zero]))).resolve_left (hu a).ne')) hden, h12]
  rw [hu']; have hu'_pos := Matrix.sinkhornUpdate_pos hK₂ hp hv
  congr 1; funext r
  rw [broadcastEta_apply, Finset.Icc_self, Finset.sum_singleton, broadcastStep_two,
    Matrix.sinkhornStep_def, Matrix.transpose_transpose, Matrix.sinkhornUpdate_apply,
    Matrix.mulVec_apply_eq_sum]
  have hKtu'_pos : (∑ a : Fin n, K₂ᵀ r a * K₂.sinkhornUpdate p v a) ≠ 0 :=
    (Finset.sum_pos (fun a _ ↦ mul_pos (hK₂ a r) (hu'_pos a)) Finset.univ_nonempty).ne'
  have h3 : lam 2 * ∑ a : Fin n,
      p a * broadcastScale (broadcastPrior p (A 2)) (K₂.sinkhornUpdate p v) v ![a, r] =
      v r * ∑ a : Fin n, K₂ᵀ r a * K₂.sinkhornUpdate p v a := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      dsimp [K₂]; rw [broadcastScale_two_prior, broadcastMatrix2_apply]; ring
  rw [h3]; field_simp [(hv r).ne', hKtu'_pos]

/-- Exact iterate identification for `dampedSinkhornBroadcastStep 2` and `K₂ᵀ.sinkhornPlan`. -/
theorem dampedSinkhornBroadcastStep_two_iterate {n : ℕ} (hn : 0 < n) {lam : ℕ → ℝ}
    (hlam : 0 < lam 2) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {A : LayeredTensor n}
    (hA : ∀ a r : Fin n, 0 < A 2 ![a, r]) {u₀ v₀ : Fin n → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) (hv₀ : ∀ i, 0 < v₀ i) (t : ℕ) :
    let K₂ := broadcastMatrix2 lam p A
    let step := dampedSinkhornBroadcastStep 2 n lam p A
    let uv := step^[t] (u₀, v₀)
    let uv' := step^[t + 1] (u₀, v₀)
    uv.2 = (K₂ᵀ.sinkhornStep p p)^[t] v₀ ∧
      uv'.1 = K₂.sinkhornUpdate p ((K₂ᵀ.sinkhornStep p p)^[t] v₀) ∧
      (∀ i, 0 < uv'.1 i) ∧ (∀ i, 0 < uv'.2 i) ∧
      ∀ a r : Fin n,
        lam 2 * p a * broadcastArityScale 2 n (broadcastPrior p (A 2)) uv'.1 uv'.2 ![a, r] =
          K₂ᵀ.sinkhornPlan p p ((K₂ᵀ.sinkhornStep p p)^[t] v₀) r a := by
  intro K₂ step; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK₂ : ∀ a r, 0 < K₂ a r := broadcastMatrix2_pos hlam hp hA
  have hKt : ∀ r a, 0 < K₂ᵀ r a := fun r a ↦ hK₂ a r
  have hind (m : ℕ) : (∀ i, 0 < (step^[m] (u₀, v₀)).1 i) ∧ (∀ i, 0 < (step^[m] (u₀, v₀)).2 i) ∧
      (step^[m] (u₀, v₀)).2 = (K₂ᵀ.sinkhornStep p p)^[m] v₀ := by
    induction m with
    | zero => exact ⟨hu₀, hv₀, rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have heq := dampedSinkhornBroadcastStep_two_eq_sinkhorn hn hlam hp hA ih.1 ih.2.1
      rw [congrArg Prod.fst heq, congrArg Prod.snd heq, ih.2.2]
      exact ⟨Matrix.sinkhornUpdate_pos hK₂ hp (ih.2.2 ▸ ih.2.1),
        Matrix.sinkhornStep_pos hKt hp hp (ih.2.2 ▸ ih.2.1),
        (Function.iterate_succ_apply' (K₂ᵀ.sinkhornStep p p) m v₀).symm⟩
  have hm := hind t; have hm1 := hind (t + 1)
  have hsucc : step^[t + 1] (u₀, v₀) = (K₂.sinkhornUpdate p ((K₂ᵀ.sinkhornStep p p)^[t] v₀),
      K₂ᵀ.sinkhornStep p p ((K₂ᵀ.sinkhornStep p p)^[t] v₀)) := by
    rw [Function.iterate_succ_apply']
    exact (dampedSinkhornBroadcastStep_two_eq_sinkhorn hn hlam hp hA hm.1 hm.2.1).trans
      (by rw [hm.2.2])
  refine ⟨hm.2.2, congrArg Prod.fst hsucc, hm1.1, hm1.2.1, fun a r ↦ ?_⟩
  rw [broadcastArityScale_two, broadcastScale_two_prior, congrArg Prod.fst hsucc,
    congrArg Prod.snd hsucc, Matrix.sinkhornPlan_apply, Matrix.transpose_transpose,
    Matrix.transpose_apply]
  dsimp [K₂]; rw [broadcastMatrix2_apply]; ring

/-- Existence of a positive fixed point, Sinkhorn matrix scaling `P₂`, and unique KL-optimal
tensor family `BStar` at `K = 2` via `Matrix.exists_sinkhorn_scaling_iff`. -/
theorem broadcastSinkhorn_two_exists_fixedPoint {n : ℕ} (hn : 0 < n) {lam : ℕ → ℝ}
    (hlam : 0 < lam 2) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A : LayeredTensor n}
    (hA : ∀ a r : Fin n, 0 < A 2 ![a, r]) :
    let K₂ := broadcastMatrix2 lam p A
    ∃ uStar vStar : Fin n → ℝ, (∀ i, 0 < uStar i) ∧ (∀ i, 0 < vStar i) ∧
        let P₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r a ↦ vStar r * K₂ᵀ r a * uStar a
        let BStar : LayeredTensor n := fun k ↦
          if k = 2 then broadcastArityScale k n (broadcastPrior p (A k)) uStar vStar else 0
        IsDiagonalScaling P₂ K₂ᵀ vStar uStar ∧ HasMarginals P₂ p p ∧
          dampedSinkhornBroadcastStep 2 n lam p A (uStar, vStar) = (uStar, vStar) ∧
          BStar ∈ NonuniformBroadcastFeasible 2 n lam p A ∧
          (∀ B ∈ NonuniformBroadcastFeasible 2 n lam p A,
            nonuniformPivotBroadcastKL 2 n lam p BStar A ≤
              nonuniformPivotBroadcastKL 2 n lam p B A) ∧
          ∀ B ∈ NonuniformBroadcastFeasible 2 n lam p A,
            nonuniformPivotBroadcastKL 2 n lam p B A ≤
              nonuniformPivotBroadcastKL 2 n lam p BStar A → B = BStar := by
  intro K₂; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp_sum := (mem_posProbSimplex_iff.mp hp).1.2
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hK₂ : ∀ a r, 0 < K₂ a r := broadcastMatrix2_pos hlam hp_pos hA
  have hKt : ∀ r a, 0 < K₂ᵀ r a := fun r a ↦ hK₂ a r
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r a ↦ p a * p r
  have hQ_pos (r a : Fin n) : 0 < Q r a := mul_pos (hp_pos a) (hp_pos r)
  rcases (Matrix.exists_sinkhorn_scaling_iff (fun r a ↦ (hKt r a).le)).mpr ⟨Q,
      fun r a ↦ (hQ_pos r a).le,
      fun r a ↦ ⟨fun h ↦ absurd h (hQ_pos r a).ne', fun h ↦ absurd h (hKt r a).ne'⟩,
      (Matrix.hasMarginals_def Q p p).mpr
        ⟨fun r ↦ by simp only [Q, Matrix.of_apply, ← Finset.sum_mul, hp_sum, one_mul],
         fun a ↦ by simp only [Q, Matrix.of_apply, ← Finset.mul_sum, hp_sum, mul_one]⟩⟩ with
    ⟨vStar, uStar, hvStar, huStar, hrow, hcol⟩
  let P₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r a ↦ vStar r * K₂ᵀ r a * uStar a
  have hP₂ : IsDiagonalScaling P₂ K₂ᵀ vStar uStar :=
    (Matrix.isDiagonalScaling_def P₂ K₂ᵀ vStar uStar).mpr fun _ _ ↦ rfl
  have hPm₂ : HasMarginals P₂ p p := (Matrix.hasMarginals_def P₂ p p).mpr ⟨hrow, hcol⟩
  have hu_step : K₂.sinkhornUpdate p vStar = uStar := by
    simpa only [Matrix.transpose_transpose] using hP₂.sinkhornUpdate_transpose_eq hcol hKt hvStar
  have hfix : dampedSinkhornBroadcastStep 2 n lam p A (uStar, vStar) = (uStar, vStar) := by
    rw [dampedSinkhornBroadcastStep_two_eq_sinkhorn hn hlam hp_pos hA huStar hvStar,
      hu_step, hP₂.sinkhornStep_eq hPm₂ hKt hvStar huStar]
  refine ⟨uStar, vStar, huStar, hvStar, hP₂, hPm₂, hfix, ?_⟩
  simpa only [Finset.mem_Icc, show ∀ k, (2 ≤ k ∧ k ≤ 2) ↔ k = 2 from fun k ↦ by omega] using
    dampedSinkhornBroadcastStep_fixedPoint_min
      (fun k hk ↦ (show k = 2 by rw [Finset.mem_Icc] at hk; omega) ▸ hlam) hp
      (fun k hk ↦ (show k = 2 by rw [Finset.mem_Icc] at hk; omega) ▸
        ⟨isNonnegTensor_iff.mpr fun j ↦ fin2_eta j ▸ (hA (j 0) (j 1)).le,
          isFrontSymmetric_two (A 2)⟩) huStar hvStar hfix

/-- Linear convergence of `dampedSinkhornBroadcastStep 2` in Hilbert's projective metric,
entrywise tensor ratios, row-sum residuals, exact stationarity, and full tensor convergence. -/
theorem broadcastSinkhorn_two_linear_convergence {n : ℕ} (hn : 0 < n) {lam : ℕ → ℝ}
    (hlam : 0 < lam 2) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {A : LayeredTensor n}
    (hA : ∀ a r : Fin n, 0 < A 2 ![a, r]) {u₀ v₀ uStar vStar : Fin n → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) (hv₀ : ∀ i, 0 < v₀ i) (huStar : ∀ i, 0 < uStar i)
    (hvStar : ∀ i, 0 < vStar i)
    (hfix : dampedSinkhornBroadcastStep 2 n lam p A (uStar, vStar) = (uStar, vStar)) :
    let K₂ := broadcastMatrix2 lam p A
    let ρ := Real.tanh (K₂.projectiveDiameter / 4)
    let step := dampedSinkhornBroadcastStep 2 n lam p A
    let B_t : ℕ → LayeredTensor n := fun t k ↦
      if k = 2 then broadcastArityScale k n (broadcastPrior p (A k))
        ((step^[t] (u₀, v₀)).1) ((step^[t] (u₀, v₀)).2) else 0
    let BStar : LayeredTensor n := fun k ↦
      if k = 2 then broadcastArityScale k n (broadcastPrior p (A k)) uStar vStar else 0
    (0 ≤ ρ ∧ ρ < 1) ∧
      (∀ t : ℕ, hilbertProjectiveDist ((step^[t + 1] (u₀, v₀)).2) vStar ≤
        ρ ^ (2 * t + 1) * K₂.projectiveDiameter) ∧
      (∀ t : ℕ, hilbertProjectiveDist ((step^[t + 1] (u₀, v₀)).1) uStar ≤
        ρ ^ (2 * t) * K₂.projectiveDiameter) ∧
      (∀ t : ℕ, ∀ a r : Fin n,
        B_t (t + 1) 2 ![a, r] ≤
          Real.exp (ρ ^ (2 * t) * K₂.projectiveDiameter) * BStar 2 ![a, r] ∧
        BStar 2 ![a, r] ≤
          Real.exp (ρ ^ (2 * t) * K₂.projectiveDiameter) * B_t (t + 1) 2 ![a, r]) ∧
      (∀ t : ℕ, broadcastEta 2 n lam p A
        ((step^[t + 1] (u₀, v₀)).1) ((step^[t + 1] (u₀, v₀)).2) = p) ∧
      (∀ t : ℕ, ∀ a : Fin n, |lam 2 * broadcastRowSum (B_t (t + 1) 2) a - 1| ≤
        Real.exp (ρ ^ (2 * t) * K₂.projectiveDiameter) - 1) ∧
      Filter.Tendsto (fun t ↦ B_t (t + 1)) Filter.atTop (nhds BStar) := by
  intro K₂ ρ step B_t BStar; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK₂ : ∀ a r, 0 < K₂ a r := broadcastMatrix2_pos hlam hp hA
  have hKt : ∀ r a, 0 < K₂ᵀ r a := fun r a ↦ hK₂ a r
  have hfix_sink := hfix ▸ dampedSinkhornBroadcastStep_two_eq_sinkhorn hn hlam hp hA huStar hvStar
  have huStar_eq : K₂.sinkhornUpdate p vStar = uStar := (congrArg Prod.fst hfix_sink).symm
  have hvStar_upd : K₂ᵀ.sinkhornUpdate p uStar = vStar := by
    have hv := (congrArg Prod.snd hfix_sink).symm
    rwa [Matrix.sinkhornStep_def, Matrix.transpose_transpose, huStar_eq] at hv
  let P₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r a ↦ vStar r * K₂ᵀ r a * uStar a
  have hP₂ : IsDiagonalScaling P₂ K₂ᵀ vStar uStar :=
    (Matrix.isDiagonalScaling_def P₂ K₂ᵀ vStar uStar).mpr fun _ _ ↦ rfl
  have hPm₂ : HasMarginals P₂ p p := (Matrix.hasMarginals_def P₂ p p).mpr ⟨fun r ↦ by
      simp only [P₂, Matrix.of_apply, ← hvStar_upd]
      refine Matrix.sum_sinkhornUpdate_mul_mul K₂ᵀ p uStar (Matrix.mulVec_apply_eq_sum K₂ᵀ
        uStar r ▸ (sum_pos (fun a _ ↦ mul_pos (hKt r a) (huStar a)) univ_nonempty).ne'),
    fun a ↦ by
      simp only [P₂, Matrix.of_apply, Matrix.transpose_apply]
      rw [Finset.sum_congr rfl fun r _ ↦ show vStar r * K₂ a r * uStar a =
          uStar a * K₂ a r * vStar r by ring, ← huStar_eq]
      refine Matrix.sum_sinkhornUpdate_mul_mul K₂ p vStar (Matrix.mulVec_apply_eq_sum K₂
        vStar a ▸ (sum_pos (fun r _ ↦ mul_pos (hK₂ a r) (hvStar r)) univ_nonempty).ne')⟩
  have hit := dampedSinkhornBroadcastStep_two_iterate hn hlam hp hA hu₀ hv₀
  have hP₂_entry (a r : Fin n) : lam 2 * p a * BStar 2 ![a, r] = P₂ r a := by
    dsimp [BStar, P₂, K₂]
    rw [broadcastArityScale_two, broadcastScale_two_prior, broadcastMatrix2_apply]; ring
  have hBt_entry (t : ℕ) (a r : Fin n) : lam 2 * p a * B_t (t + 1) 2 ![a, r] =
      K₂ᵀ.sinkhornPlan p p ((K₂ᵀ.sinkhornStep p p)^[t] v₀) r a := (hit t).2.2.2.2 a r
  have hdiam := Matrix.projectiveDiameter_transpose K₂
  refine ⟨⟨Matrix.tanh_projectiveDiameter_div_four_nonneg K₂, Real.tanh_lt_one _⟩,
    fun t ↦ ?_, fun t ↦ ?_, fun t a r ↦ ?_, fun t ↦ ?_, fun t a ↦ ?_, ?_⟩
  · dsimp only [step, ρ]; rw [(hit (t + 1)).1, ← hdiam]
    exact hP₂.hilbertProjectiveDist_sinkhornStep_iterate_succ_le_mul_projectiveDiameter
      hPm₂ hKt hp huStar hv₀ t
  · dsimp only [step, ρ]; rw [(hit t).2.1, ← hdiam]; simpa only [Matrix.transpose_transpose] using
      hP₂.hilbertProjectiveDist_sinkhornUpdate_iterate_le_mul_projectiveDiameter
        hPm₂ hKt hp huStar hv₀ t
  · have h1 := Matrix.sinkhornPlan_iterate_apply_le_exp_mul_projectiveDiameter_mul
      hKt hp hP₂ hPm₂ huStar hv₀ t r a
    have h2 := Matrix.le_exp_mul_projectiveDiameter_mul_sinkhornPlan_iterate_apply
      hKt hp hP₂ hPm₂ huStar hv₀ t r a
    rw [hdiam, ← hBt_entry t a r, ← hP₂_entry a r] at h1 h2
    exact ⟨le_of_mul_le_mul_left (h1.trans_eq (by ring)) (mul_pos hlam (hp a)),
      le_of_mul_le_mul_left (h2.trans_eq (by ring)) (mul_pos hlam (hp a))⟩
  · rw [Function.iterate_succ_apply']
    exact dampedSinkhornBroadcastStep_two_eta hlam hp
      (isNonnegTensor_iff.mpr fun j ↦ fin2_eta j ▸ (hA (j 0) (j 1)).le)
      (fun a ↦ ⟨⟨0, hn⟩, hA a ⟨0, hn⟩⟩) (fun r ↦ ⟨⟨0, hn⟩, hA ⟨0, hn⟩ r⟩)
      (by cases t with | zero => exact hu₀ | succ k => exact (hit k).2.2.1)
      (by cases t with | zero => exact hv₀ | succ k => exact (hit k).2.2.2.1)
  · have hres := Matrix.abs_sum_sinkhornPlan_iterate_apply_sub_le
      hKt hp hP₂ hPm₂ huStar hv₀ t a
    rw [hdiam, show (∑ r : Fin n, K₂ᵀ.sinkhornPlan p p ((K₂ᵀ.sinkhornStep p p)^[t] v₀) r a) - p a
        = p a * (lam 2 * broadcastRowSum (B_t (t + 1) 2) a - 1) by
        simp_rw [← hBt_entry t a]; dsimp [B_t]; rw [broadcastRowSum_two, ← Finset.mul_sum]; ring,
      abs_mul, abs_of_pos (hp a), mul_comm _ (p a)] at hres
    exact le_of_mul_le_mul_left hres (hp a)
  · have hplan := Matrix.tendsto_sinkhornPlan_iterate hKt hp hP₂ hPm₂ huStar hv₀
    refine tendsto_pi_nhds.mpr fun k ↦ ?_; by_cases hk : k = 2
    · subst hk; refine tendsto_pi_nhds.mpr fun j ↦ ?_; rw [← fin2_eta j]
      have hc := (mul_pos hlam (hp (j 0))).ne'
      have h1 (t) : B_t (t + 1) 2 ![j 0, j 1] = (lam 2 * p (j 0))⁻¹ *
          K₂ᵀ.sinkhornPlan p p ((K₂ᵀ.sinkhornStep p p)^[t] v₀) (j 1) (j 0) := by
        rw [← hBt_entry, inv_mul_cancel_left₀ hc]
      simp_rw [h1, show BStar 2 ![j 0, j 1] = (lam 2 * p (j 0))⁻¹ * P₂ (j 1) (j 0) by
        rw [← hP₂_entry, inv_mul_cancel_left₀ hc]]
      exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hplan (j 1))) (j 0)).const_mul _
    · simp only [B_t, BStar, hk, ↓reduceIte, tendsto_const_nhds]

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate `n = 2, K = 2` intended-domain witness with non-uniform `p = (1/3, 2/3)`,
strictly positive non-constant `A` (inducing asymmetric `K₂`), nontrivial contraction factor
`0 < ρ < 1`, fixed point, and linear convergence of the Sinkhorn iterates. -/
theorem broadcastSinkhorn_positive_witness_fin2 :
    let lam : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let A : LayeredTensor 2 := fun k j ↦
      if hk : k = 2 then (if j ⟨0, by omega⟩ = j ⟨1, by omega⟩ then 1 / 3 else 2 / 3) else 0
    let K₂ := broadcastMatrix2 lam p A
    let ρ := Real.tanh (K₂.projectiveDiameter / 4)
    p ∈ PosProbSimplex 2 ∧
      (∀ a r : Fin 2, 0 < A 2 ![a, r]) ∧
      0 < ρ ∧ ρ < 1 ∧
      ∃ uStar vStar : Fin 2 → ℝ,
        (∀ i, 0 < uStar i) ∧ (∀ i, 0 < vStar i) ∧
          let BStar : LayeredTensor 2 :=
            fun k ↦ if k = 2 then broadcastArityScale k 2 (broadcastPrior p (A k)) uStar vStar
              else 0
          dampedSinkhornBroadcastStep 2 2 lam p A (uStar, vStar) = (uStar, vStar) ∧
          BStar ∈ NonuniformBroadcastFeasible 2 2 lam p A ∧
          (∀ B ∈ NonuniformBroadcastFeasible 2 2 lam p A,
            nonuniformPivotBroadcastKL 2 2 lam p BStar A ≤
              nonuniformPivotBroadcastKL 2 2 lam p B A) ∧
          ∀ u₀ v₀ : Fin 2 → ℝ, (∀ i, 0 < u₀ i) → (∀ i, 0 < v₀ i) →
            Filter.Tendsto
              (fun t k ↦ if k = 2 then
                broadcastArityScale k 2 (broadcastPrior p (A k))
                  (((dampedSinkhornBroadcastStep 2 2 lam p A)^[t + 1] (u₀, v₀)).1)
                  (((dampedSinkhornBroadcastStep 2 2 lam p A)^[t + 1] (u₀, v₀)).2)
                else 0)
              Filter.atTop (nhds BStar) := by
  intro lam p A K₂ ρ
  have hp_mem : p ∈ PosProbSimplex 2 := posProb2_mem (by norm_num) (by norm_num) (by norm_num)
  have hp_pos := (mem_posProbSimplex_iff.mp hp_mem).2
  have hlam : 0 < lam 2 := by norm_num [lam]
  have hA_val (a r : Fin 2) : A 2 ![a, r] = if a = r then 1 / 3 else 2 / 3 := rfl
  have hA : ∀ a r : Fin 2, 0 < A 2 ![a, r] := fun a r ↦ by rw [hA_val]; split_ifs <;> norm_num
  have hdiam_pos : 0 < K₂.projectiveDiameter := by
    rw [Matrix.projectiveDiameter_fin_two K₂,
      show K₂ 0 0 * K₂ 1 1 / (K₂ 0 1 * K₂ 1 0) = 1 / 4 from by
        simp only [K₂, broadcastMatrix2_apply, hA_val]; norm_num [lam, p], abs_pos]
    exact (Real.log_neg (by norm_num) (by norm_num)).ne
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have := Real.exp_lt_exp.mpr
      (show -(K₂.projectiveDiameter / 4) < K₂.projectiveDiameter / 4 by linarith)
    exact div_pos (by linarith) (Real.cosh_pos _)
  obtain ⟨uStar, vStar, huStar, hvStar, _, _, hfix, hFeas, hMin, _⟩ :=
    broadcastSinkhorn_two_exists_fixedPoint (by omega) hlam hp_mem hA
  refine ⟨hp_mem, hA, hρ_pos, Real.tanh_lt_one _, uStar, vStar, huStar, hvStar,
    hfix, hFeas, hMin, fun u₀ v₀ hu₀ hv₀ ↦
      (broadcastSinkhorn_two_linear_convergence (by omega) hlam hp_pos hA
        hu₀ hv₀ huStar hvStar hfix).2.2.2.2.2.2⟩

end Papers.arxiv_2603_12098
