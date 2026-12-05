module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Cristina Stamate,
   "Dually cone-boundedness of a set and applications", arXiv:2601.07517,
   https://arxiv.org/abs/2601.07517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2601_07517.ConeBoundedness
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Counterexamples and Openness Results for Dually Cone-Bounded Sets

Formalizes the five Section 2 counterexamples and dual-compact openness results of Durea and
Stamate (*"Dually cone-boundedness of a set and applications"*, `arXiv:2601.07517v1`):

- `Durea_Stamate_db_arxiv.tex:316-357`: `example_b_b` on `(c₀)₊ ⊆ C₀(ℕ, ℝ)`.
- `Durea_Stamate_db_arxiv.tex:415-432, 498-510`: `ex_Gos` on the `ℝ³` ice-cream cone and
  strict separation from weak cone-boundedness.
- `Durea_Stamate_db_arxiv.tex:735-775`: discontinuity of `mFun` on `(c₀)₊⁺`.
- `Durea_Stamate_db_arxiv.tex:781-816`: continuous non-Lipschitz `mFun` on `ℝ₊²`.
- `Durea_Stamate_db_arxiv.tex:819-873`: weak-star compact openness on Banach spaces and the `c₀₀`
  counterexample.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology
open scoped ENNReal ZeroAtInfty

section C0Example

/-- The nonnegative cone `(c₀)₊ = {f ∈ C₀(ℕ, ℝ) | ∀ n, 0 ≤ f n}` in `C₀(ℕ, ℝ)`. -/
def c0NonnegCone : ProperCone ℝ C₀(ℕ, ℝ) where
  carrier := {f : C₀(ℕ, ℝ) | ∀ n : ℕ, 0 ≤ f n}
  add_mem' {f g} hf hg n := add_nonneg (hf n) (hg n)
  zero_mem' _ := le_rfl
  smul_mem' c {f} hf n := mul_nonneg c.2 (hf n)
  isClosed' := by
    rw [show {f : C₀(ℕ, ℝ) | ∀ n : ℕ, 0 ≤ f n} =
      ⋂ n : ℕ, (ZeroAtInftyContinuousMap.evalCLM ℝ n) ⁻¹' Set.Ici 0 by ext; simp]
    exact isClosed_iInter fun n ↦
      isClosed_Ici.preimage (ZeroAtInftyContinuousMap.evalCLM ℝ n).continuous

/-- Definitional carrier equality for `c0NonnegCone`. -/
lemma c0NonnegCone_def :
    (c0NonnegCone : Set C₀(ℕ, ℝ)) = {f : C₀(ℕ, ℝ) | ∀ n : ℕ, 0 ≤ f n} := rfl

/-- Membership characterization for `c0NonnegCone`. -/
@[simp, grind =] lemma mem_c0NonnegCone {f : C₀(ℕ, ℝ)} :
    f ∈ c0NonnegCone ↔ ∀ n : ℕ, 0 ≤ f n := .rfl

/-- Characterization of `c0NonnegCone.strongDual`: `x* ∈ (c₀)₊⁺` iff `0 ≤ x*(eₙ)` for all `n`. -/
theorem mem_strongDual_c0NonnegCone_iff {xStar : StrongDual ℝ C₀(ℕ, ℝ)} :
    xStar ∈ c0NonnegCone.strongDual ↔
      ∀ n : ℕ, 0 ≤ xStar (ZeroAtInftyContinuousMap.single n 1) := by
  rw [ProperCone.mem_strongDual]
  refine ⟨fun hx n ↦ hx (mem_c0NonnegCone.mpr fun j ↦ ?_), fun hx f hf ↦ ?_⟩
  · rw [ZeroAtInftyContinuousMap.single_apply]; split_ifs <;> norm_num
  · exact (ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul xStar f).nonneg
      fun n ↦ mul_nonneg (hx n) (mem_c0NonnegCone.mp hf n)

/-- Identification of `c0NonnegCone.strongDual` with `ℓ¹₊` via `dualEquiv`. -/
theorem mem_strongDual_c0NonnegCone_iff_dualEquiv {xStar : StrongDual ℝ C₀(ℕ, ℝ)} :
    xStar ∈ c0NonnegCone.strongDual ↔
      ∀ n : ℕ, 0 ≤ (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm xStar n := by
  rw [mem_strongDual_c0NonnegCone_iff]; simp_rw [ZeroAtInftyContinuousMap.dualEquiv_symm_apply]

/-- The coordinate sequence of any functional in `c0NonnegCone.strongDual` is summable. -/
theorem summable_apply_single_one_of_mem_c0NonnegCone_strongDual
    {xStar : StrongDual ℝ C₀(ℕ, ℝ)} (hx : xStar ∈ c0NonnegCone.strongDual) :
    Summable fun n : ℕ ↦ xStar (ZeroAtInftyContinuousMap.single n 1) :=
  (ZeroAtInftyContinuousMap.summable_norm_apply_single_one xStar).congr
    fun n ↦ Real.norm_of_nonneg (mem_strongDual_c0NonnegCone_iff.mp hx n)

/-- The counterexample sequence `a^{(k)}` in `C₀(ℕ, ℝ)` with `k²` on `1 ≤ n ≤ k`, `-k` at
`n = k + 1`, and `0` elsewhere. -/
def example_b_b_seq (k : ℕ) : C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun n ↦ if 1 ≤ n ∧ n ≤ k then (k : ℝ) ^ 2 else if n = k + 1 then -(k : ℝ) else 0)
    (by
      rw [Nat.cofinite_eq_atTop]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 2, fun n hn ↦ ?_⟩)
      simp [show ¬ (1 ≤ n ∧ n ≤ k) by omega, show n ≠ k + 1 by omega])

/-- Evaluation formula for `example_b_b_seq`. -/
@[simp] lemma example_b_b_seq_apply (k n : ℕ) :
    example_b_b_seq k n =
      if 1 ≤ n ∧ n ≤ k then (k : ℝ) ^ 2 else if n = k + 1 then -(k : ℝ) else 0 :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n

private lemma example_b_b_seq_eq_sum (k : ℕ) :
    example_b_b_seq k =
      (∑ n ∈ Finset.Icc 1 k, ((k : ℝ) ^ 2) • ZeroAtInftyContinuousMap.single n 1) -
        (k : ℝ) • ZeroAtInftyContinuousMap.single (k + 1) 1 := by
  ext m
  simp only [example_b_b_seq_apply, sub_apply, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
    smul_apply, ZeroAtInftyContinuousMap.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm1 : 1 ≤ m ∧ m ≤ k
  · have hsum : (∑ x ∈ Finset.Icc 1 k, if m = x then (k : ℝ) ^ 2 else 0) = (k : ℝ) ^ 2 := by
      rw [Finset.sum_ite_eq]; simp [hm1]
    simp [hm1, show m ≠ k + 1 by omega, hsum]
  · have hsum : (∑ x ∈ Finset.Icc 1 k, if m = x then (k : ℝ) ^ 2 else 0) = 0 := by
      rw [Finset.sum_ite_eq]; simp [hm1]
    by_cases hm2 : m = k + 1 <;> simp [hm1, hm2, hsum]

/-- The set `A = {a^{(k)} | k ≥ 1}` in `C₀(ℕ, ℝ)`. -/
def example_b_b_set : Set C₀(ℕ, ℝ) :=
  Set.range fun k : {k : ℕ // 1 ≤ k} ↦ example_b_b_seq k.1

/-- Membership characterization for `example_b_b_set`. -/
@[simp, grind =] lemma mem_example_b_b_set_iff {a : C₀(ℕ, ℝ)} :
    a ∈ example_b_b_set ↔ ∃ k : ℕ, 1 ≤ k ∧ example_b_b_seq k = a := by simp [example_b_b_set]

/-- `example_b_b_set` is nonempty. -/
theorem example_b_b_set_nonempty : example_b_b_set.Nonempty :=
  ⟨example_b_b_seq 1, mem_example_b_b_set_iff.mpr ⟨1, le_rfl, rfl⟩⟩

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 k, f n = ∑ n ∈ Finset.range k, f (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k)
      by ext n; simp; omega, Finset.sum_insert (by simp), add_comm]

/-- `example_b_b_set` is dually cone-bounded with respect to `c0NonnegCone`. -/
theorem example_b_b_isDuallyConeBounded :
    IsDuallyConeBounded c0NonnegCone example_b_b_set := by
  rw [isDuallyConeBounded_iff]
  intro xStar hxStar
  set c : ℕ → ℝ := fun n ↦ xStar (ZeroAtInftyContinuousMap.single n 1)
  have hc_nonneg : ∀ n, 0 ≤ c n := mem_strongDual_c0NonnegCone_iff.mp hxStar
  have hc_shift : Summable (fun n : ℕ ↦ c (n + 1)) :=
    (summable_apply_single_one_of_mem_c0NonnegCone_strongDual hxStar).comp_injective
      Nat.succ_injective
  have heval : ∀ k : ℕ, xStar (example_b_b_seq k) =
      (k : ℝ) ^ 2 * (∑ n ∈ Finset.Icc 1 k, c n) - (k : ℝ) * c (k + 1) := fun k ↦ by
    rw [example_b_b_seq_eq_sum k, map_sub, map_sum, map_smul, smul_eq_mul]
    simp_rw [map_smul, smul_eq_mul, ← Finset.mul_sum]; rfl
  set S : ℝ := ∑' n : ℕ, c (n + 1)
  rcases eq_or_lt_of_le (tsum_nonneg fun n ↦ hc_nonneg (n + 1)) with hS0 | hSpos
  · have hzero : ∀ n : ℕ, c (n + 1) = 0 := fun n ↦
      le_antisymm (by rw [hS0]; exact hc_shift.le_tsum n fun m _ ↦ hc_nonneg (m + 1))
        (hc_nonneg (n + 1))
    refine ⟨0, ?_⟩; rintro _ ⟨_, hk, rfl⟩; obtain ⟨k, _, rfl⟩ := mem_example_b_b_set_iff.mp hk
    have hsum0 : ∑ n ∈ Finset.Icc 1 k, c n = 0 := by
      rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_eq_zero fun n _ ↦ hzero n
    rw [heval k, hsum0, hzero k]; norm_num
  · obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((hc_shift.hasSum.tendsto_sum_nat.eventually (Ici_mem_nhds (half_lt_self hSpos))).and
        (hc_shift.tendsto_atTop_zero.eventually (Iic_mem_nhds (half_pos hSpos))))
    let K : ℕ := max K₀ 1
    let m : ℝ := min 0 ((Finset.range (K + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ fun k ↦ xStar (example_b_b_seq k))
    refine ⟨m, ?_⟩; rintro _ ⟨_, hk, rfl⟩; obtain ⟨k, hk1, rfl⟩ := mem_example_b_b_set_iff.mp hk
    rcases le_or_gt K k with hKk | hkK
    · obtain ⟨hlow, hup⟩ := hK₀ k ((le_max_left K₀ 1).trans hKk)
      rw [← sum_Icc_one_eq_sum_range] at hlow
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hmul1 := mul_le_mul_of_nonneg_left hlow (sq_nonneg (k : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg k)
      exact (min_le_left _ _).trans (by rw [heval k]; nlinarith [sq_nonneg ((k : ℝ) - 1)])
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkK)))

/-- The exact distance from `example_b_b_seq k` to `c0NonnegCone` equals `k`. -/
theorem example_b_b_infDist {k : ℕ} :
    Metric.infDist (example_b_b_seq k) (c0NonnegCone : Set C₀(ℕ, ℝ)) = (k : ℝ) := by
  apply le_antisymm
  · let y : C₀(ℕ, ℝ) := example_b_b_seq k + (k : ℝ) • ZeroAtInftyContinuousMap.single (k + 1) 1
    have hy : y ∈ (c0NonnegCone : Set C₀(ℕ, ℝ)) := by
      rw [SetLike.mem_coe, mem_c0NonnegCone]; intro n
      simp only [y, add_apply, smul_apply, ZeroAtInftyContinuousMap.single_apply, smul_eq_mul,
        example_b_b_seq_apply]
      by_cases h1 : 1 ≤ n ∧ n ≤ k
      · simp [h1, show n ≠ k + 1 by omega]
      · by_cases h2 : n = k + 1 <;> simp [h1, h2]
    exact (Metric.infDist_le_dist_of_mem hy).trans_eq (by
      rw [dist_eq_norm, show example_b_b_seq k - y =
        -((k : ℝ) • ZeroAtInftyContinuousMap.single (k + 1) 1) by simp [y],
        norm_neg, norm_smul, Real.norm_natCast, ZeroAtInftyContinuousMap.norm_single,
        norm_one, mul_one])
  · refine (Metric.le_infDist c0NonnegCone.nonempty).mpr fun y hy ↦ ?_
    rw [SetLike.mem_coe, mem_c0NonnegCone] at hy
    have hcoord := ZeroAtInftyContinuousMap.norm_coe_le_norm (example_b_b_seq k - y) (k + 1)
    have hsub : (example_b_b_seq k - y) (k + 1) = -(k : ℝ) - y (k + 1) := by simp [sub_apply]
    have hyk : 0 ≤ y (k + 1) := hy (k + 1)
    have hle : (k : ℝ) ≤ ‖(example_b_b_seq k - y) (k + 1)‖ := by
      rw [hsub, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    exact hle.trans (hcoord.trans_eq (dist_eq_norm _ _).symm)

/-- `example_b_b_set` is not cone-bounded with respect to `c0NonnegCone`. -/
theorem example_b_b_not_isConeBounded :
    ¬ IsConeBounded c0NonnegCone example_b_b_set := by
  rw [isConeBounded_iff]; rintro ⟨ℓ, _, hsub⟩
  let k : ℕ := ⌊ℓ⌋₊ + 1
  have hklt : ℓ < (k : ℝ) := by simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ℓ
  obtain ⟨u, hu, y, hy, heq⟩ := hsub (mem_example_b_b_set_iff.mpr ⟨k, Nat.succ_pos _, rfl⟩)
  have hu_norm : ‖u‖ ≤ ℓ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hinf := (Metric.infDist_le_dist_of_mem hy).trans_eq
    (show dist (example_b_b_seq k) y = ‖u‖ by rw [dist_eq_norm, ← heq, add_sub_cancel_right])
  rw [example_b_b_infDist] at hinf; linarith

end C0Example

section IceCreamExample

/-- Canonical linear isometry equivalence between `EuclideanSpace ℝ (Fin 3)` and
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, sending `(x, y, z)` to `(z, (x, y))`. -/
noncomputable def iceCreamEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun v := WithLp.toLp 2 (v.ofLp 2, !₂[v.ofLp 0, v.ofLp 1])
  invFun w := !₂[w.snd.ofLp 0, w.snd.ofLp 1, w.fst]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv w := by
    apply (WithLp.equiv 2 _).injective; refine Prod.ext rfl ?_; ext i; fin_cases i <;> rfl
  map_add' u v := by
    apply (WithLp.equiv 2 _).injective; refine Prod.ext rfl ?_; ext i; fin_cases i <;> rfl
  map_smul' c v := by
    apply (WithLp.equiv 2 _).injective; refine Prod.ext rfl ?_; ext i; fin_cases i <;> rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    dsimp only; simp only [Real.norm_eq_abs, sq_abs]
    change (v.ofLp 2) ^ 2 + ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) =
      v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2; ring

/-- Forward formula for `iceCreamEquiv`. -/
@[simp] lemma iceCreamEquiv_apply (v : EuclideanSpace ℝ (Fin 3)) :
    iceCreamEquiv v = WithLp.toLp 2 (v.ofLp 2, !₂[v.ofLp 0, v.ofLp 1]) := rfl

/-- Inverse formula for `iceCreamEquiv`. -/
@[simp] lemma iceCreamEquiv_symm_apply (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    iceCreamEquiv.symm w = !₂[w.snd.ofLp 0, w.snd.ofLp 1, w.fst] := rfl

/-- The Lorentz ice-cream cone `K = {(x, y, z) ∈ ℝ³ | √(x² + y²) ≤ z}` as a `ProperCone` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def iceCreamCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).comap
    iceCreamEquiv.toContinuousLinearEquiv.toContinuousLinearMap

/-- Membership in `iceCreamCone`: `v ∈ iceCreamCone ↔ √(v₀² + v₁²) ≤ v₂`. -/
@[simp, grind =] lemma mem_iceCreamCone_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ iceCreamCone ↔ Real.sqrt (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) ≤ v.ofLp 2 := by
  change iceCreamEquiv v ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔ _
  rw [ProperCone.mem_secondOrderCone_iff, iceCreamEquiv_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two]

/-- `iceCreamCone` is self-dual in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isSelfDual_iceCreamCone : iceCreamCone.IsSelfDual := by
  rw [ProperCone.isSelfDual_iff]; ext u; rw [ProperCone.mem_innerDual]
  constructor
  · intro hu
    have hdual : iceCreamEquiv u ∈ ProperCone.innerDual
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
      rw [ProperCone.mem_innerDual]; intro w hw
      obtain ⟨x, rfl⟩ := iceCreamEquiv.surjective w
      rw [iceCreamEquiv.inner_map_map]
      exact hu (SetLike.mem_coe.mpr (ProperCone.mem_comap.mpr (SetLike.mem_coe.mp hw)))
    rw [ProperCone.innerDual_secondOrderCone] at hdual
    exact SetLike.mem_coe.mpr (ProperCone.mem_comap.mpr (SetLike.mem_coe.mp hdual))
  · intro hu x hx
    have hdual : iceCreamEquiv u ∈ ProperCone.innerDual
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
      rw [ProperCone.innerDual_secondOrderCone]
      exact SetLike.mem_coe.mpr (ProperCone.mem_comap.mp (SetLike.mem_coe.mp hu))
    rw [ProperCone.mem_innerDual] at hdual; rw [← iceCreamEquiv.inner_map_map]
    exact hdual (SetLike.mem_coe.mpr (ProperCone.mem_comap.mp (SetLike.mem_coe.mp hx)))

/-- Characterization of `iceCreamCone.strongDual` via `InnerProductSpace.toDual`. -/
theorem mem_strongDual_iceCreamCone_iff {f : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))} :
    f ∈ iceCreamCone.strongDual ↔
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f ∈ iceCreamCone := by
  rw [ProperCone.mem_strongDual]
  set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 3), f x = inner ℝ x u :=
    fun x ↦ by rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  constructor
  · intro hf
    rw [← SetLike.mem_coe, ← isSelfDual_iceCreamCone.innerDual_eq, SetLike.mem_coe,
      ProperCone.mem_innerDual]
    intro x hx; rw [← hinner x]; exact hf hx
  · intro hu x hx
    rw [← SetLike.mem_coe, ← isSelfDual_iceCreamCone.innerDual_eq, SetLike.mem_coe,
      ProperCone.mem_innerDual] at hu
    rw [hinner x]; exact hu hx

/-- `iceCreamCone` is not finitely generated. -/
theorem not_fg_iceCreamCone : ¬ (iceCreamCone.toPointedCone).FG := by
  rintro ⟨s, hs⟩
  have hs_cone : ∀ g ∈ s, g ∈ iceCreamCone := fun g hg ↦ by
    change g ∈ iceCreamCone.toPointedCone; rw [← hs]; exact Submodule.subset_span hg
  have hmap : ∀ k : ℕ, ∃ g ∈ s, g ≠ 0 ∧
      g.ofLp 0 = g.ofLp 2 * Real.cos (1 / ((k : ℝ) + 2)) ∧
      g.ofLp 1 = g.ofLp 2 * Real.sin (1 / ((k : ℝ) + 2)) := by
    intro k
    set θ : ℝ := 1 / ((k : ℝ) + 2)
    let p : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos θ, Real.sin θ, 1]
    let q : EuclideanSpace ℝ (Fin 3) := !₂[-Real.cos θ, -Real.sin θ, 1]
    have hp : p ∈ iceCreamCone.toPointedCone := by
      rw [ProperCone.mem_toPointedCone, mem_iceCreamCone_iff]; simp [p, Real.cos_sq_add_sin_sq]
    have hq : q ∈ iceCreamCone := by rw [mem_iceCreamCone_iff]; simp [q, Real.cos_sq_add_sin_sq]
    rw [← hs, Submodule.mem_span_finset] at hp
    obtain ⟨c, -, hcsum⟩ := hp
    have hpq : inner ℝ q p = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [p, q]; linarith [Real.cos_sq_add_sin_sq θ]
    have hnonneg : ∀ g ∈ s, 0 ≤ (c g : ℝ) * inner ℝ q g := fun g hg ↦ mul_nonneg (c g).2 <| by
      have hmem := hs_cone g hg
      rw [← isSelfDual_iceCreamCone.innerDual_eq, ProperCone.mem_innerDual] at hmem
      exact hmem hq
    have hsum0 : ∑ g ∈ s, (c g : ℝ) * inner ℝ q g = 0 := by
      have h1 : ∑ g ∈ s, inner ℝ q ((c g : ℝ) • g) = inner ℝ q p := by
        rw [← inner_sum, show ∑ g ∈ s, (c g : ℝ) • g = p from hcsum]
      simpa only [real_inner_smul_right] using h1.trans hpq
    have hpos_ex : ∃ g ∈ s, (c g : ℝ) ≠ 0 ∧ g ≠ 0 := by
      by_contra hall; push Not at hall
      have hp0 : p = 0 := by
        rw [← hcsum]; refine Finset.sum_eq_zero fun g hg ↦ ?_
        by_cases hcg : (c g : ℝ) = 0
        · change (c g : ℝ) • g = 0; rw [hcg, zero_smul]
        · change (c g : ℝ) • g = 0; rw [hall g hg hcg, smul_zero]
      have hp2 : p.ofLp 2 = 0 := by rw [hp0]; rfl
      simp [p] at hp2
    obtain ⟨g, hgs, hcg, hg0⟩ := hpos_ex
    have hinner_g : inner ℝ q g = 0 :=
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 g hgs)).resolve_left hcg
    have hg_cone : g.ofLp 0 ^ 2 + g.ofLp 1 ^ 2 ≤ g.ofLp 2 ^ 2 :=
      (Real.sqrt_le_iff.mp (mem_iceCreamCone_iff.mp (hs_cone g hgs))).2
    have hdot : g.ofLp 2 = g.ofLp 0 * Real.cos θ + g.ofLp 1 * Real.sin θ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hinner_g; simp [q] at hinner_g; linarith
    have hsq_eq :
        (g.ofLp 0 - g.ofLp 2 * Real.cos θ) ^ 2 + (g.ofLp 1 - g.ofLp 2 * Real.sin θ) ^ 2 =
        (g.ofLp 0 ^ 2 + g.ofLp 1 ^ 2 - g.ofLp 2 ^ 2) +
          g.ofLp 2 ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1) -
          2 * g.ofLp 2 * (g.ofLp 0 * Real.cos θ + g.ofLp 1 * Real.sin θ - g.ofLp 2) := by ring
    rw [Real.cos_sq_add_sin_sq, ← hdot] at hsq_eq
    have hs1 : g.ofLp 0 - g.ofLp 2 * Real.cos θ = 0 := sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (g.ofLp 0 - g.ofLp 2 * Real.cos θ),
        sq_nonneg (g.ofLp 1 - g.ofLp 2 * Real.sin θ)]
    have hs2 : g.ofLp 1 - g.ofLp 2 * Real.sin θ = 0 := sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (g.ofLp 0 - g.ofLp 2 * Real.cos θ),
        sq_nonneg (g.ofLp 1 - g.ofLp 2 * Real.sin θ)]
    exact ⟨g, hgs, hg0, sub_eq_zero.mp hs1, sub_eq_zero.mp hs2⟩
  choose f hfs hf0 _ hfsin using hmap
  have hsin_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hg2_ne : (f k₁).ofLp 2 ≠ 0 := fun h0 ↦ by
      have hcone := (Real.sqrt_le_iff.mp ((mem_iceCreamCone_iff.mp (hs_cone _ (hfs k₁))).trans_eq
        h0)).2
      have h00 : (f k₁).ofLp 0 = 0 := by nlinarith [sq_nonneg ((f k₁).ofLp 1)]
      have h01 : (f k₁).ofLp 1 = 0 := by nlinarith [sq_nonneg ((f k₁).ofLp 0)]
      exact hf0 k₁ (by ext i; fin_cases i <;> simp [h00, h01, h0])
    have hsin_eq : Real.sin (1 / ((k₁ : ℝ) + 2)) = Real.sin (1 / ((k₂ : ℝ) + 2)) := by
      have h2 := hfsin k₂; rw [← heq] at h2
      exact mul_left_cancel₀ hg2_ne ((hfsin k₁).symm.trans h2)
    have hmem : ∀ k : ℕ, 1 / ((k : ℝ) + 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun k ↦
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) by positivity],
        (show 1 / ((k : ℝ) + 2) ≤ 1 / 2 by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]).trans
          (by linarith [Real.two_le_pi])⟩
    have hnat : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
      simpa using congrArg Inv.inv (Real.strictMonoOn_sin.injOn (hmem k₁) (hmem k₂) hsin_eq)
    exact Nat.cast_injective (show (k₁ : ℝ) = k₂ by linarith)
  exact (Set.infinite_range_of_injective hsin_inj)
    (s.finite_toSet.subset (Set.range_subset_iff.mpr hfs))

/-- Goossens's point `x_n = (n / (1 - cos(1/n))) (cos(1/n), sin(1/n), cos(1/n))` in `ℝ³`. -/
noncomputable def goossensPt (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  ((n : ℝ) / (1 - Real.cos (1 / (n : ℝ)))) •
    !₂[Real.cos (1 / (n : ℝ)), Real.sin (1 / (n : ℝ)), Real.cos (1 / (n : ℝ))]

/-- The Goossens counterexample set `{goossensPt n | n ≥ 1}` in `ℝ³`. -/
noncomputable def goossensSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range fun n : {n : ℕ // 1 ≤ n} ↦ goossensPt n.1

/-- Membership characterization for `goossensSet`. -/
@[simp, grind =] lemma mem_goossensSet_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ goossensSet ↔ ∃ n : ℕ, 1 ≤ n ∧ goossensPt n = v := by simp [goossensSet]

private lemma one_sub_cos_inv_nat_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - Real.cos (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle1 : (1 / (n : ℝ)) ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hn)
  have hpi : |1 / (n : ℝ)| ≤ Real.pi := by
    rw [abs_of_pos (by positivity)]; exact hle1.trans (by linarith [Real.two_le_pi])
  have hcos := Real.cos_le_one_sub_mul_cos_sq hpi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq_pos : 0 < 2 / Real.pi ^ 2 * (1 / (n : ℝ)) ^ 2 := by positivity
  linarith

private lemma cos_inv_nat_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.cos (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle1 : (1 / (n : ℝ)) ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hn)
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) < 1 / (n : ℝ) by positivity],
      hle1.trans_lt (by linarith [Real.pi_gt_three])⟩

private lemma infDist_eq_norm_sub_proj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : ProperCone ℝ E) (z : E) :
    Metric.infDist z (K : Set E) = ‖z - K.proj z‖ := by
  apply le_antisymm ((Metric.infDist_le_dist_of_mem (K.proj_mem z)).trans_eq (dist_eq_norm _ _))
  refine (Metric.le_infDist K.nonempty).mpr fun y hy ↦ ?_
  rw [K.norm_sub_proj_eq_iInf z, dist_eq_norm]
  have hbdd : BddBelow (Set.range fun y : ↑(K : Set E) ↦ ‖z - y.1‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  exact ciInf_le hbdd ⟨y, hy⟩

/-- Exact distance from `goossensPt n` to `iceCreamCone`: `d(x_n, K) = √(2⁻¹) * n`. -/
theorem ex_Gos_infDist {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist (goossensPt n) (iceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) =
      Real.sqrt (2⁻¹) * (n : ℝ) := by
  set t : ℝ := 1 / (n : ℝ)
  set denom : ℝ := 1 - Real.cos t
  have hdenom : 0 < denom := one_sub_cos_inv_nat_pos hn
  have hcos_pos : 0 < Real.cos t := cos_inv_nat_pos hn
  have hcos_lt : Real.cos t < 1 := sub_pos.mp hdenom
  set α : ℝ := (n : ℝ) / denom
  have hα : 0 < α := div_pos (by exact_mod_cast hn) hdenom
  have hα_denom : α * denom = (n : ℝ) := div_mul_cancel₀ _ hdenom.ne'
  set w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := iceCreamEquiv (goossensPt n)
  have himg :
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
        iceCreamEquiv '' (iceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext z; obtain ⟨v, rfl⟩ := iceCreamEquiv.surjective z
    exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ iceCreamEquiv.injective heq ▸ hu⟩
  rw [show Metric.infDist (goossensPt n) (iceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) =
    Metric.infDist w (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) by
      rw [himg, Metric.infDist_image iceCreamEquiv.isometry],
    infDist_eq_norm_sub_proj]
  have hw_fst : w.fst = α * Real.cos t := by simp [w, goossensPt, α, denom, t]
  have hw_snd : w.snd = α • (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp [w, goossensPt, α, denom, t]
  have hunit_norm : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hw_norm : ‖w.snd‖ = α := by
    rw [hw_snd, norm_smul, Real.norm_of_nonneg hα.le, hunit_norm, mul_one]
  rw [ProperCone.secondOrderCone_proj_of_abs_lt_norm
    (by rw [hw_norm, hw_fst]; nlinarith) (by rw [hw_norm, hw_fst]; nlinarith)]
  set p := ((w.fst + ‖w.snd‖) / 2) • WithLp.toLp 2 ((1 : ℝ), ‖w.snd‖⁻¹ • w.snd)
  have hp_fst : p.fst = α * (Real.cos t + 1) / 2 := by
    simp only [p, WithLp.smul_fst, WithLp.toLp_fst, hw_fst, hw_norm, smul_eq_mul, mul_one]; ring
  have hp_snd : p.snd = (α * (Real.cos t + 1) / 2) •
      (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) := by
    simp only [p, WithLp.smul_snd, WithLp.toLp_snd]; rw [hw_fst, hw_norm, hw_snd, smul_smul,
      smul_smul]; congr 1; field_simp [hα.ne']
  have hdiff_fst : (w - p).fst = -((n : ℝ) / 2) := by
    rw [WithLp.sub_fst, hw_fst, hp_fst,
      show α * Real.cos t - α * (Real.cos t + 1) / 2 = -(α * denom / 2) by dsimp [denom]; ring,
      hα_denom]
  have hdiff_snd :
      (w - p).snd = ((n : ℝ) / 2) • (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) := by
    rw [WithLp.sub_snd, hw_snd, hp_snd, ← sub_smul]; congr 1
    rw [show α - α * (Real.cos t + 1) / 2 = α * denom / 2 by dsimp [denom]; ring, hα_denom]
  have hnorm_sq : ‖w - p‖ ^ 2 = (Real.sqrt (2⁻¹) * (n : ℝ)) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, hdiff_fst, hdiff_snd, norm_smul, hunit_norm, mul_one,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

/-- For every `u ∈ iceCreamCone`, `0 ≤ ⟪u, goossensPt n⟫` for all sufficiently large `n`. -/
theorem ex_Gos_eventually_nonneg_inner {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ iceCreamCone) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n → 0 ≤ inner ℝ u (goossensPt n) := by
  have hu_mem := mem_iceCreamCone_iff.mp hu
  have hu2 : 0 ≤ u.ofLp 2 := (Real.sqrt_nonneg _).trans hu_mem
  have hcone : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 ≤ u.ofLp 2 ^ 2 := (Real.sqrt_le_iff.mp hu_mem).2
  have hsum_nonneg : 0 ≤ u.ofLp 2 + u.ofLp 0 := by nlinarith [sq_nonneg (u.ofLp 1)]
  have hinner : ∀ n : ℕ, 1 ≤ n →
      inner ℝ u (goossensPt n) =
        ((n : ℝ) / (1 - Real.cos (1 / (n : ℝ)))) *
          ((u.ofLp 2 + u.ofLp 0) * Real.cos (1 / (n : ℝ)) +
            u.ofLp 1 * Real.sin (1 / (n : ℝ))) := fun n _ ↦ by
    rw [goossensPt, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    change ((n : ℝ) / (1 - Real.cos (1 / (n : ℝ)))) *
        (Real.cos (1 / (n : ℝ)) * u.ofLp 0 + Real.sin (1 / (n : ℝ)) * u.ofLp 1 +
          Real.cos (1 / (n : ℝ)) * u.ofLp 2) = _
    ring
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · have hu1 : u.ofLp 1 = 0 := by
      have h0 : u.ofLp 0 = -u.ofLp 2 := by linarith
      nlinarith [h0, hcone]
    refine ⟨1, fun n hn _ ↦ ?_⟩; rw [hinner n hn, ← hzero, hu1]; simp
  · have htend : Tendsto (fun n : ℕ ↦ (u.ofLp 2 + u.ofLp 0) * Real.cos (1 / (n : ℝ)) +
        u.ofLp 1 * Real.sin (1 / (n : ℝ))) atTop (𝓝 (u.ofLp 2 + u.ofLp 0)) := by
      simpa using (tendsto_const_nhds.mul ((Real.continuous_cos.tendsto 0).comp
        tendsto_one_div_atTop_nhds_zero_nat)).add
        (tendsto_const_nhds.mul ((Real.continuous_sin.tendsto 0).comp
          tendsto_one_div_atTop_nhds_zero_nat))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hpos))
    refine ⟨N, fun n hnN hn1 ↦ ?_⟩
    rw [hinner n hn1]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (one_sub_cos_inv_nat_pos hn1).le)
      (hN n hnN).le

/-- `goossensSet` is dually cone-bounded with respect to `iceCreamCone`. -/
theorem ex_Gos_isDuallyConeBounded :
    IsDuallyConeBounded iceCreamCone goossensSet := by
  rw [isDuallyConeBounded_iff]; intro f hf
  set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f
  have hfu : ∀ v : EuclideanSpace ℝ (Fin 3), f v = inner ℝ u v :=
    fun _ ↦ (InnerProductSpace.toDual_symm_apply).symm
  obtain ⟨N, hN⟩ := ex_Gos_eventually_nonneg_inner (mem_strongDual_iceCreamCone_iff.mp hf)
  let m : ℝ := min 0 ((Finset.range (N + 1)).inf'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ f (goossensPt n))
  refine ⟨m, ?_⟩; rintro _ ⟨_, hv, rfl⟩; obtain ⟨n, hn1, rfl⟩ := mem_goossensSet_iff.mp hv
  rcases le_or_gt N n with hNn | hnN
  · rw [hfu (goossensPt n)]; exact (min_le_left _ _).trans (hN n hNn hn1)
  · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hnN)))

/-- `goossensSet` is not cone-bounded with respect to `iceCreamCone`. -/
theorem ex_Gos_not_isConeBounded : ¬ IsConeBounded iceCreamCone goossensSet := by
  rw [isConeBounded_iff]; rintro ⟨ℓ, _, hsub⟩
  have hrt : 0 < Real.sqrt (2⁻¹) := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (ℓ / Real.sqrt (2⁻¹))
  have hlt : ℓ < Real.sqrt (2⁻¹) * ((n + 1 : ℕ) : ℝ) := by
    have h1 : ℓ < Real.sqrt (2⁻¹) * (n : ℝ) := (div_lt_iff₀' hrt).mp hn
    nlinarith [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  obtain ⟨u, hu, y, hy, heq⟩ := hsub (mem_goossensSet_iff.mpr ⟨n + 1, Nat.succ_pos n, rfl⟩)
  have hu_norm : ‖u‖ ≤ ℓ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hinf := (Metric.infDist_le_dist_of_mem hy).trans_eq
    (show dist (goossensPt (n + 1)) y = ‖u‖ by rw [dist_eq_norm, ← heq, add_sub_cancel_right])
  rw [ex_Gos_infDist (Nat.succ_pos n)] at hinf; linarith

/-- `goossensSet` is not weakly cone-bounded with respect to `iceCreamCone`, showing that dually
cone-boundedness is strictly weaker than weak cone-boundedness. -/
theorem ex_Gos_not_isWeaklyConeBounded :
    ¬ IsWeaklyConeBounded iceCreamCone goossensSet :=
  fun hw ↦ ex_Gos_not_isConeBounded (isConeBounded_of_isWeaklyConeBounded iceCreamCone hw)

end IceCreamExample

section MFunDiscontinuityExample

/-- The cone-bounded subset `A = {2^n • e_n | n ≥ 1}` of `C₀(ℕ, ℝ)`. -/
def exMFunSet : Set C₀(ℕ, ℝ) :=
  Set.range fun n : {n : ℕ // 1 ≤ n} ↦ (2 : ℝ) ^ n.1 • ZeroAtInftyContinuousMap.single n.1 1

/-- Membership characterization for `exMFunSet`. -/
@[simp, grind =] lemma mem_exMFunSet_iff {a : C₀(ℕ, ℝ)} :
    a ∈ exMFunSet ↔
      ∃ n : ℕ, 1 ≤ n ∧ (2 : ℝ) ^ n • ZeroAtInftyContinuousMap.single n 1 = a := by
  simp [exMFunSet]

/-- `exMFunSet` is nonempty. -/
theorem exMFunSet_nonempty : exMFunSet.Nonempty :=
  ⟨(2 : ℝ) ^ 1 • ZeroAtInftyContinuousMap.single 1 1, mem_exMFunSet_iff.mpr ⟨1, le_rfl, rfl⟩⟩

/-- `exMFunSet` is cone-bounded (in fact contained in `c0NonnegCone`). -/
theorem exMFunSet_isConeBounded : IsConeBounded c0NonnegCone exMFunSet := by
  rw [isConeBounded_iff]; refine ⟨0, le_rfl, fun a ha ↦ ?_⟩
  obtain ⟨n, _, rfl⟩ := mem_exMFunSet_iff.mp ha
  refine ⟨0, by simp, _, ?_, zero_add _⟩
  rw [SetLike.mem_coe, mem_c0NonnegCone]; intro j
  simp only [smul_apply, ZeroAtInftyContinuousMap.single_apply, smul_eq_mul]
  split_ifs <;> positivity

/-- The limit functional `x* = (2⁻ᵏ)_{k ≥ 1}` in `StrongDual ℝ C₀(ℕ, ℝ)`. -/
noncomputable def exMFunDual : StrongDual ℝ C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
    ⟨fun k ↦ if k = 0 then 0 else (2 : ℝ)⁻¹ ^ k, memℓp_gen (by
      refine (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
        (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]; split_ifs <;> simp)⟩

/-- The sequence of functionals `x_n*` zeroing coordinate `n` in `StrongDual ℝ C₀(ℕ, ℝ)`. -/
noncomputable def exMFunDualSeq (n : ℕ) : StrongDual ℝ C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
    ⟨fun k ↦ if k = 0 ∨ k = n then 0 else (2 : ℝ)⁻¹ ^ k, memℓp_gen (by
      refine (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
        (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]; split_ifs <;> simp)⟩

private lemma exMFunDual_single (k : ℕ) :
    exMFunDual (ZeroAtInftyContinuousMap.single k 1) = if k = 0 then 0 else (2 : ℝ)⁻¹ ^ k := by
  simp [exMFunDual, ZeroAtInftyContinuousMap.dualEquiv_apply_single]

private lemma exMFunDualSeq_single (n k : ℕ) :
    exMFunDualSeq n (ZeroAtInftyContinuousMap.single k 1) =
      if k = 0 ∨ k = n then 0 else (2 : ℝ)⁻¹ ^ k := by
  simp [exMFunDualSeq, ZeroAtInftyContinuousMap.dualEquiv_apply_single]

/-- `exMFunDual` lies in `c0NonnegCone.strongDual`. -/
theorem exMFunDual_mem_strongDual : exMFunDual ∈ c0NonnegCone.strongDual := by
  rw [mem_strongDual_c0NonnegCone_iff]; intro k; rw [exMFunDual_single]; split_ifs <;> positivity

/-- Every `exMFunDualSeq n` lies in `c0NonnegCone.strongDual`. -/
theorem exMFunDualSeq_mem_strongDual (n : ℕ) : exMFunDualSeq n ∈ c0NonnegCone.strongDual := by
  rw [mem_strongDual_c0NonnegCone_iff]; intro k; rw [exMFunDualSeq_single]; split_ifs <;> positivity

/-- `exMFunDualSeq n` converges strongly (in dual norm) to `exMFunDual`. -/
theorem tendsto_exMFunDualSeq : Tendsto exMFunDualSeq atTop (𝓝 exMFunDual) := by
  have hnorm : ∀ n : ℕ, ‖exMFunDualSeq n - exMFunDual‖ ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    rw [ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one]
    have hterm : ∀ k : ℕ,
        ‖(exMFunDualSeq n - exMFunDual) (ZeroAtInftyContinuousMap.single k 1)‖ =
          if k = n then (if n = 0 then 0 else (2 : ℝ)⁻¹ ^ n) else 0 := fun k ↦ by
      rw [sub_apply, exMFunDualSeq_single, exMFunDual_single]
      by_cases hkn : k = n
      · subst hkn; by_cases hk0 : k = 0 <;> simp [hk0]
      · by_cases hk0 : k = 0
        · subst hk0; simp [hkn]
        · simp [hk0, hkn]
    simp_rw [hterm, tsum_ite_eq]; split_ifs <;> [positivity; exact le_rfl]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

/-- `mFun exMFunSet exMFunDual = 1`. -/
theorem mFun_exMFunSet_exMFunDual : mFun exMFunSet exMFunDual = (1 : EReal) := by
  have himg : (fun a : C₀(ℕ, ℝ) ↦ (exMFunDual a : EReal)) '' exMFunSet = {(1 : EReal)} := by
    ext y; simp only [Set.mem_image, mem_exMFunSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨n, hn, rfl⟩, rfl⟩
      have hval : exMFunDual ((2 : ℝ) ^ n • ZeroAtInftyContinuousMap.single n 1) = 1 := by
        simp [map_smul, exMFunDual_single, show n ≠ 0 by omega, inv_pow]
      rw [hval, EReal.coe_one]
    · rintro rfl
      exact ⟨_, ⟨1, le_rfl, rfl⟩, by simp [map_smul, exMFunDual_single]⟩
  rw [mFun_def, himg, sInf_singleton]

/-- For every `n ≥ 1`, `mFun exMFunSet (exMFunDualSeq n) = 0`. -/
theorem mFun_exMFunSet_exMFunDualSeq {n : ℕ} (hn : 1 ≤ n) :
    mFun exMFunSet (exMFunDualSeq n) = (0 : EReal) := by
  apply le_antisymm
  · have hle := mFun_le_apply (xStar := exMFunDualSeq n) (mem_exMFunSet_iff.mpr ⟨n, hn, rfl⟩)
    have hval : exMFunDualSeq n ((2 : ℝ) ^ n • ZeroAtInftyContinuousMap.single n 1) = 0 := by
      simp [map_smul, exMFunDualSeq_single]
    rwa [hval, EReal.coe_zero] at hle
  · rw [← EReal.coe_zero, coe_le_mFun_iff]
    intro a ha; obtain ⟨k, _, rfl⟩ := mem_exMFunSet_iff.mp ha
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (by positivity)
      (mem_strongDual_c0NonnegCone_iff.mp (exMFunDualSeq_mem_strongDual n) k)

/-- `mFun exMFunSet` is not strongly continuous on `c0NonnegCone.strongDual`. -/
theorem ex_mFun_not_continuousOn_strongDual :
    ¬ ContinuousOn (fun f : StrongDual ℝ C₀(ℕ, ℝ) ↦ mFun exMFunSet f)
      (c0NonnegCone.strongDual : Set (StrongDual ℝ C₀(ℕ, ℝ))) := by
  intro hcont
  have htend_seq := (hcont exMFunDual exMFunDual_mem_strongDual).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_exMFunDualSeq
      (Eventually.of_forall exMFunDualSeq_mem_strongDual))
  have htend0 : Tendsto (fun n : ℕ ↦ mFun exMFunSet (exMFunDualSeq n)) atTop (𝓝 (0 : EReal)) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (mFun_exMFunSet_exMFunDualSeq hn).symm⟩)
  rw [mFun_exMFunSet_exMFunDual] at htend_seq
  exact absurd (tendsto_nhds_unique htend0 htend_seq) (by simp)

/-- `mFun exMFunSet` is not weak-star continuous on `c0NonnegCone.strongDual`. -/
theorem ex_mFun_not_continuousOn_weakDual :
    ¬ ContinuousOn (fun w : WeakDual ℝ C₀(ℕ, ℝ) ↦ mFun exMFunSet w.toStrongDual)
      (StrongDual.toWeakDual '' (c0NonnegCone.strongDual : Set (StrongDual ℝ C₀(ℕ, ℝ)))) :=
  fun hcont ↦ ex_mFun_not_continuousOn_strongDual
    (hcont.comp NormedSpace.Dual.toWeakDual_continuous.continuousOn (Set.mapsTo_image _ _))

end MFunDiscontinuityExample

section R2ContinuousNotLipschitzExample

/-- The positive hyperbola `A = {(t, t⁻¹) | t > 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exR2Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun t : {t : ℝ // 0 < t} ↦ !₂[t.1, t.1⁻¹]

/-- Membership characterization for `exR2Set`. -/
@[simp, grind =] lemma mem_exR2Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exR2Set ↔ ∃ t : ℝ, 0 < t ∧ !₂[t, t⁻¹] = x := by simp [exR2Set]

/-- `exR2Set` is nonempty. -/
theorem exR2Set_nonempty : exR2Set.Nonempty :=
  ⟨!₂[1, 1], mem_exR2Set_iff.mpr ⟨1, one_pos, by simp⟩⟩

/-- `exR2Set` is cone-bounded with `ℓ = 0` with respect to `ProperCone.nonnegOrthant (Fin 2)`. -/
theorem exR2Set_isConeBounded :
    IsConeBounded (ProperCone.nonnegOrthant (Fin 2)) exR2Set := by
  rw [isConeBounded_iff]; refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_exR2Set_iff.mp hx
  refine ⟨0, by simp, _, ?_, zero_add _⟩
  rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
  intro i; fin_cases i <;> simp [ht.le, inv_nonneg]

private lemma apply_toDual_symm_fin2 (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    f v =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 0 * v.ofLp 0 +
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 1 * v.ofLp 1 := by
  rw [(InnerProductSpace.toDual_symm_apply
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (x := v) (y := f)).symm,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

private lemma mem_strongDual_nonnegOrthant_fin2_iff
    {f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))} :
    f ∈ (ProperCone.nonnegOrthant (Fin 2)).strongDual ↔
      0 ≤ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 0 ∧
      0 ≤ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 1 := by
  rw [ProperCone.mem_strongDual]
  set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2), f x = inner ℝ x u :=
    fun x ↦ by rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  constructor
  · intro hf
    have hu : u ∈ ProperCone.nonnegOrthant (Fin 2) := by
      rw [← SetLike.mem_coe, ← (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
        SetLike.mem_coe, ProperCone.mem_innerDual]
      intro x hx; rw [← hinner x]; exact hf hx
    rw [ProperCone.mem_nonnegOrthant_iff] at hu; exact ⟨hu 0, hu 1⟩
  · rintro ⟨h0, h1⟩ x hx
    have hu : u ∈ ProperCone.nonnegOrthant (Fin 2) := by
      rw [ProperCone.mem_nonnegOrthant_iff]; intro i; fin_cases i <;> assumption
    rw [← SetLike.mem_coe, ← (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
      SetLike.mem_coe, ProperCone.mem_innerDual] at hu
    rw [hinner x]; exact hu hx

/-- Explicit formula `mFun exR2Set f = 2 * √(a * b)` for `f` dual to `(a, b) ∈ ℝ₊²`. -/
theorem mFun_exR2Set_eq {f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))}
    (hf : f ∈ (ProperCone.nonnegOrthant (Fin 2)).strongDual) :
    mFun exR2Set f =
      ((2 * Real.sqrt
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 0 *
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 1)
          : ℝ) : EReal) := by
  set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  set a : ℝ := u.ofLp 0; set b : ℝ := u.ofLp 1
  have hab := mem_strongDual_nonnegOrthant_fin2_iff.mp hf
  have ha : 0 ≤ a := hab.1; have hb : 0 ≤ b := hab.2
  have hval : ∀ t : ℝ, f (!₂[t, t⁻¹]) = a * t + b * t⁻¹ :=
    fun t ↦ by rw [apply_toDual_symm_fin2]; rfl
  have hlower : ∀ x ∈ exR2Set, 2 * Real.sqrt (a * b) ≤ f x := by
    intro x hx; obtain ⟨t, ht, rfl⟩ := mem_exR2Set_iff.mp hx; rw [hval t]
    have hmul : Real.sqrt (a * t) * Real.sqrt (b * t⁻¹) = Real.sqrt (a * b) := by
      rw [← Real.sqrt_mul (mul_nonneg ha ht.le)]; congr 1; field_simp [ht.ne']
    nlinarith [sq_nonneg (Real.sqrt (a * t) - Real.sqrt (b * t⁻¹)),
      Real.sq_sqrt (mul_nonneg ha ht.le), Real.sq_sqrt (mul_nonneg hb (inv_nonneg.mpr ht.le))]
  have hbdd : BddBelow (f '' exR2Set) :=
    ⟨2 * Real.sqrt (a * b), by rintro _ ⟨x, hx, rfl⟩; exact hlower x hx⟩
  rw [mFun_eq_coe_sInf exR2Set_nonempty hbdd, EReal.coe_eq_coe_iff]
  change sInf (f '' exR2Set) = 2 * Real.sqrt (a * b)
  refine le_antisymm ?_ (le_csInf (exR2Set_nonempty.image (⇑f))
    (by rintro _ ⟨x, hx, rfl⟩; exact hlower x hx))
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t : ℝ := (b + 1) / ε
    have h1 := csInf_le hbdd ⟨_, mem_exR2Set_iff.mpr ⟨t, div_pos (by positivity) hε, rfl⟩, rfl⟩
    rw [hval t, ← ha0, zero_mul, zero_add] at h1
    have h2 : b * t⁻¹ < ε := by
      calc b * t⁻¹ = (b / (b + 1)) * ε := by dsimp [t]; field_simp [hε.ne']
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (lt_add_one b)) hε
        _ = ε := one_mul ε
    rw [← ha0, zero_mul, Real.sqrt_zero, mul_zero, zero_add]; exact h1.trans_lt h2
  · rcases eq_or_lt_of_le hb with hb0 | hbpos
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let t : ℝ := ε / (a + 1)
      have h1 := csInf_le hbdd ⟨_, mem_exR2Set_iff.mpr ⟨t, div_pos hε (by positivity), rfl⟩, rfl⟩
      rw [hval t, ← hb0, zero_mul, add_zero] at h1
      have h2 : a * t < ε := by
        calc a * t = (a / (a + 1)) * ε := by dsimp [t]; ring
          _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (lt_add_one a)) hε
          _ = ε := one_mul ε
      rw [← hb0, mul_zero, Real.sqrt_zero, mul_zero, zero_add]; exact h1.trans_lt h2
    · let t : ℝ := Real.sqrt (b / a)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hbpos hapos)
      have h1 := csInf_le hbdd ⟨_, mem_exR2Set_iff.mpr ⟨t, ht, rfl⟩, rfl⟩
      have hsq : t ^ 2 = b / a := Real.sq_sqrt (div_pos hbpos hapos).le
      have hprod1 : Real.sqrt (a * b) = a * t :=
        (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hapos ht)).mpr
          (by rw [← sq, mul_pow, hsq]; field_simp [hapos.ne'])
      have hprod2 : Real.sqrt (a * b) = b * t⁻¹ :=
        (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hbpos (inv_pos.mpr ht))).mpr
          (by rw [← sq, mul_pow, inv_pow, hsq]; field_simp [hapos.ne', hbpos.ne'])
      rw [hval t, ← hprod1, ← hprod2, ← two_mul] at h1; exact h1

/-- Real-valued restriction `(mFun exR2Set ·).toReal` is continuous on `K⁺`. -/
theorem ex_R2_continuousOn_mFun_toReal :
    ContinuousOn
      (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ (mFun exR2Set f).toReal)
      ((ProperCone.nonnegOrthant (Fin 2)).strongDual :
        Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  have hsymm := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous
  have hg : Continuous fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      2 * Real.sqrt
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 0 *
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f).ofLp 1) :=
    continuous_const.mul
      (((PiLp.continuous_apply 2 _ 0).comp hsymm).mul
        ((PiLp.continuous_apply 2 _ 1).comp hsymm)).sqrt
  exact hg.continuousOn.congr fun f hf ↦ by rw [mFun_exR2Set_eq hf, EReal.toReal_coe]

/-- `mFun exR2Set` is continuous on `(ProperCone.nonnegOrthant (Fin 2)).strongDual`. -/
theorem ex_R2_continuousOn_mFun :
    ContinuousOn
      (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ mFun exR2Set f)
      ((ProperCone.nonnegOrthant (Fin 2)).strongDual :
        Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  refine (continuous_coe_real_ereal.continuousOn.comp ex_R2_continuousOn_mFun_toReal
    (Set.mapsTo_univ _ _)).congr fun f hf ↦ ?_
  dsimp only [Function.comp_def]; rw [mFun_exR2Set_eq hf, EReal.toReal_coe]

/-- `mFun exR2Set` admits no global Lipschitz constant on `K⁺`. -/
theorem ex_R2_not_lipschitzOnWith_mFun (L : NNReal) :
    ¬ LipschitzOnWith L
      (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ (mFun exR2Set f).toReal)
      ((ProperCone.nonnegOrthant (Fin 2)).strongDual :
        Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  intro hLip
  let toDual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
  let xStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := toDual !₂[0, 1]
  let n : ℕ := ⌈(L : ℝ) ^ 2⌉₊ + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  let yStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := toDual !₂[(n : ℝ)⁻¹, 1]
  have hx_mem : xStar ∈ (ProperCone.nonnegOrthant (Fin 2)).strongDual :=
    mem_strongDual_nonnegOrthant_fin2_iff.mpr (by simp [xStar, toDual])
  have hy_mem : yStar ∈ (ProperCone.nonnegOrthant (Fin 2)).strongDual :=
    mem_strongDual_nonnegOrthant_fin2_iff.mpr (by simp [yStar, toDual, hn_pos.le])
  have hLip_real := hLip.dist_le_mul xStar hx_mem yStar hy_mem
  have hdist_f : dist (mFun exR2Set xStar).toReal (mFun exR2Set yStar).toReal =
      2 * Real.sqrt (n : ℝ)⁻¹ := by
    rw [mFun_exR2Set_eq hx_mem, mFun_exR2Set_eq hy_mem, EReal.toReal_coe, EReal.toReal_coe]
    simp only [xStar, yStar, toDual, LinearIsometryEquiv.symm_apply_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_zero, mul_zero, mul_one,
      Real.dist_eq, zero_sub, abs_neg]
    exact abs_of_nonneg (by positivity)
  have hdist_x : dist xStar yStar = (n : ℝ)⁻¹ := by
    rw [show xStar = toDual !₂[0, 1] from rfl, show yStar = toDual !₂[(n : ℝ)⁻¹, 1] from rfl,
      toDual.dist_map, dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_sub, sub_self, norm_neg, Real.norm_eq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, abs_of_pos (inv_pos.mpr hn_pos),
      Real.sqrt_sq (inv_pos.mpr hn_pos).le]
  rw [hdist_f, hdist_x] at hLip_real
  have hsqrt_eq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = Real.sqrt (n : ℝ)⁻¹ := by
    rw [Real.sqrt_inv]; field_simp [Real.sqrt_pos.mpr hn_pos |>.ne']; exact Real.sq_sqrt hn_pos.le
  have hmul : 2 * Real.sqrt (n : ℝ) ≤ (L : ℝ) :=
    le_of_mul_le_mul_right (by linarith [hsqrt_eq]) (inv_pos.mpr hn_pos)
  have hsq_le : 4 * (n : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at h; linarith
  have hceil : (L : ℝ) ^ 2 ≤ ⌈(L : ℝ) ^ 2⌉₊ := Nat.le_ceil _
  have hn_cast : (n : ℝ) = (⌈(L : ℝ) ^ 2⌉₊ : ℝ) + 1 := by simp [n]
  linarith

end R2ContinuousNotLipschitzExample

section WeakStarCompactOpennessAndC00

/-- Dual support-infimum functional `m_U*(x) = inf_{f ∈ U} f(x)` in `EReal`. -/
noncomputable def mStar {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set (StrongDual ℝ X)) (x : X) : EReal :=
  sInf ((fun f : StrongDual ℝ X ↦ (f x : EReal)) '' U)

/-- Definitional equality for `mStar`. -/
lemma mStar_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set (StrongDual ℝ X)) (x : X) :
    mStar U x = sInf ((fun f : StrongDual ℝ X ↦ (f x : EReal)) '' U) := rfl

/-- The open-cone candidate `C = {x ∈ X | ∀ f ∈ U, 0 < f x}`. -/
def posFunctionalSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set (StrongDual ℝ X)) : Set X := {x : X | ∀ f ∈ U, 0 < f x}

/-- Membership characterization for `posFunctionalSet`. -/
@[simp, grind =] lemma mem_posFunctionalSet_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set (StrongDual ℝ X)} {x : X} :
    x ∈ posFunctionalSet U ↔ ∀ f ∈ U, 0 < f x := .rfl

private lemma mStar_ne_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set (StrongDual ℝ X)} (hU : U.Nonempty) (x : X) : mStar U x ≠ ⊤ :=
  let ⟨f, hf⟩ := hU; ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨f, hf, rfl⟩)

private lemma mStar_ne_bot_of_isCompact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set (StrongDual ℝ X)} (hUcomp : IsCompact (StrongDual.toWeakDual '' U))
    (x : X) : mStar U x ≠ ⊥ := by
  have himg : (fun f : StrongDual ℝ X ↦ f x) '' U =
      (fun w : WeakDual ℝ X ↦ w x) '' (StrongDual.toWeakDual '' U) := by
    ext r; simp [Set.mem_image]
  obtain ⟨m, hm⟩ := himg ▸ (hUcomp.image (WeakDual.eval_continuous x)).bddBelow
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) <| by
    rw [mStar_def, le_sInf_iff]; rintro _ ⟨f, hf, rfl⟩; exact EReal.coe_le_coe (hm ⟨f, hf, rfl⟩)

private lemma posFunctionalSet_eq_preimage_Ioi_of_isCompact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set (StrongDual ℝ X)} (hUne : U.Nonempty)
    (hUcomp : IsCompact (StrongDual.toWeakDual '' U)) :
    posFunctionalSet U = (fun x : X ↦ (mStar U x).toReal) ⁻¹' Set.Ioi (0 : ℝ) := by
  ext x; simp only [mem_posFunctionalSet_iff, Set.mem_preimage, Set.mem_Ioi]
  have hcoe : ((mStar U x).toReal : EReal) = mStar U x :=
    EReal.coe_toReal (mStar_ne_top hUne x) (mStar_ne_bot_of_isCompact hUcomp x)
  constructor
  · intro hx
    obtain ⟨_, ⟨f₀, hf₀, rfl⟩, hmin⟩ := hUcomp.exists_isMinOn
      (hUne.image StrongDual.toWeakDual) (WeakDual.eval_continuous x).continuousOn
    have hle : (f₀ x : EReal) ≤ mStar U x := by
      rw [mStar_def, le_sInf_iff]; rintro _ ⟨f, hf, rfl⟩; exact EReal.coe_le_coe (hmin ⟨f, hf, rfl⟩)
    rw [← hcoe] at hle; exact (hx f₀ hf₀).trans_le (EReal.coe_le_coe_iff.mp hle)
  · intro hx f hf
    have hle : mStar U x ≤ (f x : EReal) := sInf_le ⟨f, hf, rfl⟩
    rw [← hcoe, EReal.coe_le_coe_iff] at hle; exact hx.trans_le hle

/-- In a Banach space, every weak-star compact subset `U ⊆ StrongDual ℝ X` is norm-bounded. -/
theorem isBounded_of_isCompact_toWeakDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {U : Set (StrongDual ℝ X)}
    (hUcomp : IsCompact (StrongDual.toWeakDual '' U)) :
    Bornology.IsBounded U := by
  have hwb : Bornology.IsBounded (StrongDual.toWeakDual '' U) :=
    (WeakDual.isBounded_iff_isVonNBounded).mpr (hUcomp.isVonNBounded ℝ)
  rwa [← WeakDual.isBounded_toWeakDual_preimage_iff_isBounded,
    Set.preimage_image_eq _ StrongDual.toWeakDual.injective] at hwb

/-- When `X` is complete and `U ⊆ StrongDual ℝ X` is nonempty and weak-star compact,
`x ↦ (mStar U x).toReal` is globally Lipschitz. -/
theorem lipschitzWith_mStar_toReal_of_completeSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {U : Set (StrongDual ℝ X)} (hUne : U.Nonempty)
    (hUcomp : IsCompact (StrongDual.toWeakDual '' U)) :
    ∃ M : NNReal, LipschitzWith M (fun x : X ↦ (mStar U x).toReal) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ X)).mp
    (isBounded_of_isCompact_toWeakDual hUcomp)
  let M : NNReal := ⟨max C 0, le_max_right C 0⟩
  have hM : ∀ f ∈ U, ‖f‖ ≤ (M : ℝ) := fun f hf ↦ by
    have hf_ball := hC hf; rw [Metric.mem_closedBall, dist_zero_right] at hf_ball
    exact hf_ball.trans (le_max_left C 0)
  refine ⟨M, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hxy_one : ∀ u v : X, (mStar U u).toReal - (mStar U v).toReal ≤ (M : ℝ) * dist u v := by
    intro u v
    have hcoeu := EReal.coe_toReal (mStar_ne_top hUne u) (mStar_ne_bot_of_isCompact hUcomp u)
    have hcoev := EReal.coe_toReal (mStar_ne_top hUne v) (mStar_ne_bot_of_isCompact hUcomp v)
    have hle_v : ((mStar U u).toReal - (M : ℝ) * dist u v : EReal) ≤ mStar U v := by
      rw [mStar_def U v, le_sInf_iff]; rintro _ ⟨f, hf, rfl⟩; dsimp only
      have hfu : (mStar U u).toReal ≤ f u := by
        rw [← EReal.coe_le_coe_iff, hcoeu]; exact sInf_le ⟨f, hf, rfl⟩
      have hdiff : f (u - v) ≤ (M : ℝ) * dist u v :=
        (le_abs_self _).trans <| (f.le_opNorm (u - v)).trans <|
          (mul_le_mul_of_nonneg_right (hM f hf) (norm_nonneg _)).trans_eq (by rw [dist_eq_norm])
      rw [map_sub] at hdiff; norm_cast; linarith
    rw [← hcoev] at hle_v; linarith [EReal.coe_le_coe_iff.mp hle_v]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hxy_one x y, by simpa [dist_comm] using hxy_one y x⟩

/-- In a Banach space `X`, for any nonempty weak-star compact `U ⊆ StrongDual ℝ X`,
`posFunctionalSet U = {x ∈ X | ∀ f ∈ U, 0 < f x}` is open. -/
theorem posFunctionalSet_isOpen_of_completeSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {U : Set (StrongDual ℝ X)} (hUne : U.Nonempty)
    (hUcomp : IsCompact (StrongDual.toWeakDual '' U)) : IsOpen (posFunctionalSet U) := by
  obtain ⟨_, hLip⟩ := lipschitzWith_mStar_toReal_of_completeSpace hUne hUcomp
  rw [posFunctionalSet_eq_preimage_Ioi_of_isCompact hUne hUcomp]
  exact isOpen_Ioi.preimage hLip.continuous

/-- The incomplete normed subspace `c₀₀ ⊆ C₀(ℕ, ℝ)` of finitely supported real sequences under
the sup norm. -/
def c00Space : Submodule ℝ C₀(ℕ, ℝ) :=
  Submodule.span ℝ (Set.range fun n : ℕ ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ))

/-- The `n`-th unit vector `e_n` inside `c00Space`. -/
def c00Basis (n : ℕ) : c00Space :=
  ⟨ZeroAtInftyContinuousMap.single n 1, Submodule.subset_span ⟨n, rfl⟩⟩

/-- Coordinate evaluation of `c00Basis`. -/
@[simp] lemma c00Basis_apply (n m : ℕ) :
    ((c00Basis n : c00Space) : C₀(ℕ, ℝ)) m = if m = n then 1 else 0 := by
  simp [c00Basis, ZeroAtInftyContinuousMap.single_apply]

/-- Norm of `c00Basis n` equals `1`. -/
lemma norm_c00Basis (n : ℕ) : ‖c00Basis n‖ = 1 := by
  change ‖ZeroAtInftyContinuousMap.single n (1 : ℝ)‖ = 1; simp

/-- The `n`-th coordinate dual functional on `c00Space`. -/
noncomputable def c00CoordDual (n : ℕ) : StrongDual ℝ c00Space :=
  (ZeroAtInftyContinuousMap.evalCLM ℝ n).comp c00Space.subtypeL

/-- Evaluation of `c00CoordDual` on `c00Basis`. -/
@[simp] lemma c00CoordDual_c00Basis (n m : ℕ) :
    c00CoordDual n (c00Basis m) = if n = m then 1 else 0 := by
  simp [c00CoordDual, c00Basis, ZeroAtInftyContinuousMap.single_apply]

/-- The functional `e₁*` in `StrongDual ℝ c00Space`. -/
noncomputable def exC00E1Star : StrongDual ℝ c00Space := c00CoordDual 1

/-- The functional `xₙ*` with `n` at coordinate `n` in `StrongDual ℝ c00Space`. -/
noncomputable def exC00XStar (n : ℕ) : StrongDual ℝ c00Space := (n : ℝ) • c00CoordDual n

/-- The weak-star compact dual set `U = {e₁*} ∪ {e₁* + xₙ* | n ≥ 1}` on `c00Space`. -/
noncomputable def exC00DualSet : Set (StrongDual ℝ c00Space) :=
  insert exC00E1Star (Set.range fun n : {n : ℕ // 1 ≤ n} ↦ exC00E1Star + exC00XStar n.1)

/-- `exC00DualSet` is nonempty. -/
theorem exC00DualSet_nonempty : exC00DualSet.Nonempty := ⟨exC00E1Star, Set.mem_insert _ _⟩

private lemma mem_c00Space_eventually_zero {z : C₀(ℕ, ℝ)} (hz : z ∈ c00Space) :
    ∃ N : ℕ, ∀ n ≥ N, z n = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨k + 1, fun n hn ↦ by simp [ZeroAtInftyContinuousMap.single_apply, show n ≠ k by omega]⟩
  | zero => exact ⟨0, fun _ _ ↦ rfl⟩
  | add x w _ _ ihx ihw =>
    obtain ⟨N₁, hN₁⟩ := ihx; obtain ⟨N₂, hN₂⟩ := ihw
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩
  | smul c x _ ihx =>
    obtain ⟨N, hN⟩ := ihx; exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

/-- The sequence `(xₙ*)` tends to `0` in the weak-star topology of `c00Space`. -/
theorem tendsto_toWeakDual_exC00XStar :
    Tendsto (fun n : ℕ ↦ StrongDual.toWeakDual (exC00XStar n)) atTop (𝓝 0) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]; intro y
  obtain ⟨N, hN⟩ := mem_c00Space_eventually_zero y.2
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  change 0 = exC00XStar n y
  rw [exC00XStar, smul_apply, smul_eq_mul,
    show c00CoordDual n y = 0 by
      simp [c00CoordDual, ZeroAtInftyContinuousMap.evalCLM_apply, hN n hn],
    mul_zero]

/-- `exC00DualSet` is compact in the weak-star topology `WeakDual ℝ c00Space`. -/
theorem isCompact_toWeakDual_exC00DualSet :
    IsCompact (StrongDual.toWeakDual '' exC00DualSet) := by
  have himg : StrongDual.toWeakDual '' exC00DualSet =
      insert (StrongDual.toWeakDual exC00E1Star)
        (Set.range fun k : ℕ ↦ StrongDual.toWeakDual (exC00E1Star + exC00XStar (k + 1))) := by
    ext w
    simp only [exC00DualSet, Set.mem_image, Set.mem_insert_iff, Set.mem_range, Subtype.exists]
    exact ⟨by rintro ⟨f, rfl | ⟨n, hn, rfl⟩, rfl⟩; exacts [Or.inl rfl,
        Or.inr ⟨n - 1, by rw [Nat.sub_add_cancel hn]⟩],
      by rintro (rfl | ⟨k, rfl⟩); exacts [⟨exC00E1Star, Or.inl rfl, rfl⟩,
        ⟨exC00E1Star + exC00XStar (k + 1), Or.inr ⟨k + 1, Nat.succ_pos k, rfl⟩, rfl⟩]⟩
  rw [himg]
  have htend : Tendsto (fun k : ℕ ↦ StrongDual.toWeakDual (exC00E1Star + exC00XStar (k + 1)))
      atTop (𝓝 (StrongDual.toWeakDual exC00E1Star)) := by
    simpa [map_add] using tendsto_const_nhds.add
      (tendsto_toWeakDual_exC00XStar.comp (tendsto_add_atTop_nat 1))
  exact htend.isCompact_insert_range

/-- The unit vector `e₁` lies in `posFunctionalSet exC00DualSet`. -/
theorem c00Basis_one_mem_posFunctionalSet : c00Basis 1 ∈ posFunctionalSet exC00DualSet := by
  rw [mem_posFunctionalSet_iff]; rintro f (rfl | ⟨⟨n, hn⟩, rfl⟩)
  · simp [exC00E1Star]
  · simp only [add_apply, exC00E1Star, exC00XStar, smul_apply, c00CoordDual_c00Basis, ↓reduceIte,
      smul_eq_mul]; split_ifs <;> positivity

/-- The perturbing sequence `xₙ = e₁ - (√n)⁻¹ • eₙ` in `c00Space`. -/
noncomputable def exC00Seq (n : ℕ) : c00Space :=
  c00Basis 1 - (Real.sqrt (n : ℝ))⁻¹ • c00Basis n

/-- For every `n ≥ 2`, `exC00Seq n ∉ posFunctionalSet exC00DualSet`. -/
theorem exC00Seq_notMem_posFunctionalSet {n : ℕ} (hn : 2 ≤ n) :
    exC00Seq n ∉ posFunctionalSet exC00DualSet := by
  rw [mem_posFunctionalSet_iff]; intro hmem
  have hpos := hmem (exC00E1Star + exC00XStar n) (Or.inr ⟨⟨n, by omega⟩, rfl⟩)
  have heval : (exC00E1Star + exC00XStar n) (exC00Seq n) = 1 - Real.sqrt (n : ℝ) := by
    simp only [exC00Seq, add_apply, map_sub, map_smul, exC00E1Star, exC00XStar, smul_apply,
      c00CoordDual_c00Basis, ↓reduceIte, show (1 : ℕ) ≠ n by omega, show n ≠ (1 : ℕ) by omega,
      smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hmul : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
      field_simp [hsqrt_ne]; exact (Real.sq_sqrt (Nat.cast_nonneg n)).symm
    rw [mul_comm (Real.sqrt (n : ℝ))⁻¹, hmul]
  rw [heval] at hpos
  have h1lt : (1 : ℝ) < Real.sqrt (n : ℝ) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact_mod_cast (by omega : 1 < n))
  linarith

/-- The sequence `exC00Seq n` converges in norm to `c00Basis 1` in `c00Space`. -/
theorem tendsto_exC00Seq : Tendsto exC00Seq atTop (𝓝 (c00Basis 1)) := by
  have hnorm : ∀ n : ℕ, ‖exC00Seq n - c00Basis 1‖ = (Real.sqrt (n : ℝ))⁻¹ := fun n ↦ by
    rw [exC00Seq, sub_sub_cancel_left, norm_neg, norm_smul, norm_c00Basis, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have htend0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr fun n ↦ by simp [Real.sqrt_eq_rpow]
  rw [tendsto_iff_norm_sub_tendsto_zero]; exact htend0.congr fun n ↦ (hnorm n).symm

/-- Without completeness of `X`, `posFunctionalSet exC00DualSet` is not open in `c00Space`. -/
theorem ex_c00_not_open : ¬ IsOpen (posFunctionalSet exC00DualSet) := by
  intro hopen
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_exC00Seq.eventually (hopen.mem_nhds c00Basis_one_mem_posFunctionalSet))
  exact exC00Seq_notMem_posFunctionalSet (le_max_right N 2) (hN (max N 2) (le_max_left N 2))

end WeakStarCompactOpennessAndC00

end Papers.arxiv_2601_07517
