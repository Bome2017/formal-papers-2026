module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Symbolic Gibbs Measures, Periodic-Point Pressure, and the Hölder Transfer Banach Algebra

Full-shift bridges `(ℕ → ι) ≃ₜ OneSidedMarkovSpace (FullRel ι)`, the commutative real Banach
algebra `Papers.arxiv_2601_05915.HolderAlg` carrying the Ruelle transfer operator and spectral-gap
Neumann summability, two-sided Gibbs cylinder bounds, full support and ergodicity of equilibrium
states, periodic-point pressure asymptotics, and single-coordinate Bernoulli equilibrium
specialization under standard Lean axioms.

## Main declarations
- Bridge: `Papers.arxiv_2601_05915.fullMarkovHomeomorph`,
  `Papers.arxiv_2601_05915.fullMarkovMeasurableEquiv`,
  `Papers.arxiv_2601_05915.fullMarkovHomeomorph_shift`,
  `Papers.arxiv_2601_05915.fullMarkovMeasurableEquiv_shift`,
  `Papers.arxiv_2601_05915.isPrimitive_transitionMatrix_fullRel`.
- Banach algebra: `Papers.arxiv_2601_05915.HolderAlg`,
  `Papers.arxiv_2601_05915.HolderAlg.exp_apply`,
  `Papers.arxiv_2601_05915.sftTransferCLM`, `Papers.arxiv_2601_05915.holderIntCLM`,
  `Papers.arxiv_2601_05915.summable_norm_pow_reduced_sftTransferCLM`.
- Gibbs, ergodicity & periodic pressure: `Papers.arxiv_2601_05915.prependWord`,
  `Papers.arxiv_2601_05915.exists_gibbs_cylinder_bounds`,
  `Papers.arxiv_2601_05915.cylinder_measureReal_pos`,
  `Papers.arxiv_2601_05915.ergodic_of_equilibrium_fullRel`,
  `Papers.arxiv_2601_05915.periodicWordPt`,
  `Papers.arxiv_2601_05915.isPeriodicPt_periodicWordPt`,
  `Papers.arxiv_2601_05915.periodicPtEquivWord`,
  `Papers.arxiv_2601_05915.tendsto_periodic_pressure_fullRel`.
- Bernoulli level-1: `Papers.arxiv_2601_05915.isOneSidedHolder_coordZero`,
  `Papers.arxiv_2601_05915.sftTopologicalPressure_coordZero_fullRel`,
  `Papers.arxiv_2601_05915.bernoulliCoordMeasure`,
  `Papers.arxiv_2601_05915.bernoulliFullMeasure`,
  `Papers.arxiv_2601_05915.measureFreeEnergy_coordZero_bernoulliFullMeasure`,
  `Papers.arxiv_2601_05915.eq_bernoulliFullMeasure_of_equilibrium_coordZero`,
  `Papers.arxiv_2601_05915.integral_coordZero_bernoulliFullMeasure`,
  `Papers.arxiv_2601_05915.integral_coordZero_of_equilibrium`.

## Source correspondence
Corresponds to `arXiv:2601.05915` (`Lyapunov_scheinder.tex`): equation `\label{EcuPressure}`,
Section 3 (`tendsto_periodic_pressure_fullRel`, `exists_gibbs_cylinder_bounds`,
`cylinder_measureReal_pos`, `sftTopologicalPressure_coordZero_fullRel`), and Section 6.2
`\label{Lemma3}` (`ergodic_of_equilibrium_fullRel`).

## Formalization Notes
None.
-/

@[expose] public section

open Dynamics Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. Full-Shift Topological and Measurable Bridges -/

section FullShiftBridge
/-- Canonical homeomorphism `(ℕ → ι) ≃ₜ Dynamics.OneSidedMarkovSpace (Dynamics.FullRel ι)`. -/
def fullMarkovHomeomorph (ι : Type*) [TopologicalSpace ι] :
    (ℕ → ι) ≃ₜ OneSidedMarkovSpace (FullRel ι) :=
  { toFun := fun ω ↦ ⟨ω, mem_oneSidedMarkovSet_iff.mpr (isOneSidedMarkovAdmissible_iff.mpr
      fun _ ↦ (fullRel_iff _ _).mpr trivial)⟩
    invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl
    continuous_toFun := continuous_id.subtype_mk _, continuous_invFun := continuous_subtype_val }
lemma fullMarkovHomeomorph_def (ι : Type*) [TopologicalSpace ι] (ω : ℕ → ι) :
    (fullMarkovHomeomorph ι ω).1 = ω := rfl
@[simp, grind =] lemma fullMarkovHomeomorph_val (ι : Type*) [TopologicalSpace ι] (ω : ℕ → ι) :
    (fullMarkovHomeomorph ι ω).1 = ω := rfl
@[simp, grind =] lemma fullMarkovHomeomorph_symm_apply (ι : Type*) [TopologicalSpace ι]
    (x : OneSidedMarkovSpace (FullRel ι)) : (fullMarkovHomeomorph ι).symm x = x.1 := rfl
/-- `fullMarkovHomeomorph` intertwines `TauCeti.Probability.shift` with `oneSidedMarkovShift`. -/
@[simp] theorem fullMarkovHomeomorph_shift (ι : Type*) [TopologicalSpace ι] (ω : ℕ → ι) :
    fullMarkovHomeomorph ι (TauCeti.Probability.shift ι ω) =
      oneSidedMarkovShift (FullRel ι) (fullMarkovHomeomorph ι ω) :=
  Subtype.ext (funext fun n ↦ by simp [TauCeti.Probability.shift_apply])

/-- Canonical measurable equivalence `(ℕ → ι) ≃ᵐ OneSidedMarkovSpace (FullRel ι)`. -/
def fullMarkovMeasurableEquiv (ι : Type*) [MeasurableSpace ι] :
    (ℕ → ι) ≃ᵐ OneSidedMarkovSpace (FullRel ι) :=
  { toFun := fun ω ↦ ⟨ω, mem_oneSidedMarkovSet_iff.mpr (isOneSidedMarkovAdmissible_iff.mpr
      fun _ ↦ (fullRel_iff _ _).mpr trivial)⟩
    invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl
    measurable_toFun := measurable_id.subtype_mk, measurable_invFun := measurable_subtype_coe }
lemma fullMarkovMeasurableEquiv_def (ι : Type*) [MeasurableSpace ι] (ω : ℕ → ι) :
    (fullMarkovMeasurableEquiv ι ω).1 = ω := rfl
@[simp, grind =] lemma fullMarkovMeasurableEquiv_val (ι : Type*) [MeasurableSpace ι] (ω : ℕ → ι) :
    (fullMarkovMeasurableEquiv ι ω).1 = ω := rfl
@[simp, grind =] lemma fullMarkovMeasurableEquiv_symm_apply (ι : Type*) [MeasurableSpace ι]
    (x : OneSidedMarkovSpace (FullRel ι)) : (fullMarkovMeasurableEquiv ι).symm x = x.1 := rfl
/-- `fullMarkovMeasurableEquiv` intertwines `shift` with `oneSidedMarkovShift`. -/
@[simp] theorem fullMarkovMeasurableEquiv_shift (ι : Type*) [MeasurableSpace ι] (ω : ℕ → ι) :
    fullMarkovMeasurableEquiv ι (TauCeti.Probability.shift ι ω) =
      oneSidedMarkovShift (FullRel ι) (fullMarkovMeasurableEquiv ι ω) :=
  Subtype.ext (funext fun n ↦ by simp [TauCeti.Probability.shift_apply])
/-- The transition matrix of `Dynamics.FullRel ι` on any finite alphabet `ι` is primitive. -/
theorem isPrimitive_transitionMatrix_fullRel {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
  Dynamics.isPrimitive_transitionMatrix_fullRel
end FullShiftBridge

/-! ### 2. Commutative Real Banach Algebra `HolderAlg` and Transfer Operator CLMs -/

section HolderBanachAlgebra
/-- Commutative real Banach algebra of one-sided $\theta$-Hölder observables. -/
structure HolderAlg {ι : Type*} (T : ι → ι → Prop) (θ : ℝ) where
  /-- Underlying real-valued observable on `Dynamics.OneSidedMarkovSpace T`. -/
  toFun : OneSidedMarkovSpace T → ℝ
  /-- Proof that `toFun` is one-sided $\theta$-Hölder. -/
  isHolder : IsOneSidedHolder θ toFun

namespace HolderAlg
section Basic
variable {ι : Type*} {T : ι → ι → Prop} {θ : ℝ}
/-- Coercion of `HolderAlg T θ` to functions `OneSidedMarkovSpace T → ℝ`. -/
instance instDFunLike : DFunLike (HolderAlg T θ) (OneSidedMarkovSpace T) (fun _ ↦ ℝ) :=
  ⟨HolderAlg.toFun, by rintro ⟨⟩ ⟨⟩ h; congr⟩
@[ext] theorem ext {u v : HolderAlg T θ} (h : ∀ x, u x = v x) : u = v := DFunLike.ext u v h
@[simp, grind =] lemma coe_mk (f : OneSidedMarkovSpace T → ℝ) (hf : IsOneSidedHolder θ f) :
    ⇑(⟨f, hf⟩ : HolderAlg T θ) = f := rfl
/-- Pointwise addition on `HolderAlg T θ`. -/
instance instAdd : Add (HolderAlg T θ) := ⟨fun u v ↦ ⟨⇑u + ⇑v, u.isHolder.add v.isHolder⟩⟩
/-- Pointwise subtraction on `HolderAlg T θ`. -/
instance instSub : Sub (HolderAlg T θ) := ⟨fun u v ↦ ⟨⇑u - ⇑v, u.isHolder.sub v.isHolder⟩⟩
/-- Pointwise negation on `HolderAlg T θ`. -/
instance instNeg : Neg (HolderAlg T θ) :=
  ⟨fun u ↦ ⟨-⇑u, (show -⇑u = (-1 : ℝ) • ⇑u by ext x; simp) ▸ u.isHolder.smul (-1)⟩⟩
/-- Pointwise multiplication on `HolderAlg T θ`. -/
instance instMul : Mul (HolderAlg T θ) := ⟨fun u v ↦ ⟨⇑u * ⇑v, u.isHolder.mul v.isHolder⟩⟩
/-- Real scalar multiplication on `HolderAlg T θ`. -/
instance instSMulReal : SMul ℝ (HolderAlg T θ) := ⟨fun c u ↦ ⟨c • ⇑u, u.isHolder.smul c⟩⟩
/-- Natural-number scalar multiplication on `HolderAlg T θ`. -/
instance instSMulNat : SMul ℕ (HolderAlg T θ) :=
  ⟨fun n u ↦ ⟨n • ⇑u, (show n • ⇑u = (n : ℝ) • ⇑u by ext x; simp) ▸ u.isHolder.smul (n : ℝ)⟩⟩
/-- Integer scalar multiplication on `HolderAlg T θ`. -/
instance instSMulInt : SMul ℤ (HolderAlg T θ) :=
  ⟨fun n u ↦ ⟨n • ⇑u, (show n • ⇑u = (n : ℝ) • ⇑u by ext x; simp) ▸ u.isHolder.smul (n : ℝ)⟩⟩
/-- Total one-sided $\theta$-Hölder norm on `HolderAlg T θ`. -/
noncomputable instance instNorm : Norm (HolderAlg T θ) := ⟨fun u ↦ oneSidedHolderNorm θ ⇑u⟩
/-- Metric distance `‖u - v‖` on `HolderAlg T θ`. -/
noncomputable instance instDist : Dist (HolderAlg T θ) := ⟨fun u v ↦ ‖u - v‖⟩
lemma norm_def (u : HolderAlg T θ) : ‖u‖ = oneSidedHolderNorm θ ⇑u := rfl
lemma dist_def (u v : HolderAlg T θ) : dist u v = ‖u - v‖ := rfl
@[simp, norm_cast, grind =] lemma coe_add (u v : HolderAlg T θ) : ⇑(u + v) = ⇑u + ⇑v := rfl
@[simp, norm_cast, grind =] lemma coe_sub (u v : HolderAlg T θ) : ⇑(u - v) = ⇑u - ⇑v := rfl
@[simp, norm_cast, grind =] lemma coe_neg (u : HolderAlg T θ) : ⇑(-u) = -⇑u := rfl
@[simp, norm_cast, grind =] lemma coe_mul (u v : HolderAlg T θ) : ⇑(u * v) = ⇑u * ⇑v := rfl
@[simp, norm_cast, grind =] lemma coe_smul (c : ℝ) (u : HolderAlg T θ) : ⇑(c • u) = c • ⇑u := rfl
@[simp, grind =] lemma mul_apply (u v : HolderAlg T θ) (x) : (u * v) x = u x * v x := rfl
@[simp, grind =] lemma smul_apply (c : ℝ) (u : HolderAlg T θ) (x) : (c • u) x = c * u x := rfl

private lemma norm_neg_eq (u : HolderAlg T θ) : ‖-u‖ = ‖u‖ := by
  have h1 := oneSidedHolderNorm_smul_le (-1 : ℝ) u.isHolder
  have h2 := oneSidedHolderNorm_smul_le (-1 : ℝ) (-u).isHolder
  rw [abs_neg, abs_one, one_mul, show (-1 : ℝ) • u.toFun = (-u).toFun from
    funext fun x ↦ by change (-1 : ℝ) * u x = -u x; ring] at h1
  rw [abs_neg, abs_one, one_mul, show (-1 : ℝ) • (-u).toFun = u.toFun from
    funext fun x ↦ by change (-1 : ℝ) * (-u x) = u x; ring] at h2
  exact le_antisymm h1 h2
end Basic

section AlgebraAndNorm
variable {ι : Type*} {T : ι → ι → Prop} {θ : ℝ} [Fact (0 < θ)]
/-- Zero element of `HolderAlg T θ`. -/
instance instZero : Zero (HolderAlg T θ) := ⟨⟨0, isOneSidedHolder_zero Fact.out⟩⟩
/-- Multiplicative identity of `HolderAlg T θ`. -/
instance instOne : One (HolderAlg T θ) := ⟨⟨1, isOneSidedHolder_const Fact.out 1⟩⟩
/-- Natural-number cast on `HolderAlg T θ`. -/
instance instNatCast : NatCast (HolderAlg T θ) := ⟨fun n ↦ ⟨n, isOneSidedHolder_const Fact.out n⟩⟩
/-- Integer cast on `HolderAlg T θ`. -/
instance instIntCast : IntCast (HolderAlg T θ) := ⟨fun n ↦ ⟨n, isOneSidedHolder_const Fact.out n⟩⟩
/-- Natural-number powers on `HolderAlg T θ`. -/
instance instPowNat : Pow (HolderAlg T θ) ℕ :=
  ⟨fun u n ↦ ⟨⇑u ^ n, Nat.rec (show IsOneSidedHolder θ (⇑u ^ 0) from
      pow_zero ⇑u ▸ isOneSidedHolder_const (Fact.out : 0 < θ) 1)
    (fun _ ih ↦ pow_succ ⇑u _ ▸ ih.mul u.isHolder) n⟩⟩
@[simp, norm_cast, grind =] lemma coe_zero : ⇑(0 : HolderAlg T θ) = 0 := rfl
@[simp, norm_cast, grind =] lemma coe_one : ⇑(1 : HolderAlg T θ) = 1 := rfl
/-- Commutative ring structure on `HolderAlg T θ`. -/
instance instCommRing : CommRing (HolderAlg T θ) :=
  DFunLike.coe_injective.commRing _ coe_zero coe_one coe_add coe_mul coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Real vector space structure on `HolderAlg T θ`. -/
instance instModuleReal : Module ℝ (HolderAlg T θ) :=
  DFunLike.coe_injective.module ℝ (AddMonoidHom.mk' (fun u : HolderAlg T θ ↦ ⇑u) coe_add) coe_smul
/-- Real algebra structure on `HolderAlg T θ`. -/
instance instAlgebraReal : Algebra ℝ (HolderAlg T θ) :=
  Algebra.ofModule (fun r u v ↦ ext fun x ↦ mul_assoc r (u x) (v x))
    (fun r u v ↦ ext fun x ↦ mul_left_comm (u x) r (v x))
/-- Pointwise bound `|u x| ≤ ‖u‖` for `u : HolderAlg T θ`. -/
theorem abs_apply_le_norm (u : HolderAlg T θ) (x : OneSidedMarkovSpace T) : |u x| ≤ ‖u‖ :=
  (abs_apply_le_oneSidedSupNorm u.isHolder x).trans
    (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg Fact.out ⇑u))
/-- Metric space structure on `HolderAlg T θ` induced by `oneSidedHolderNorm θ`. -/
noncomputable instance instMetricSpace : MetricSpace (HolderAlg T θ) where
  dist_self u := by rw [dist_def, sub_self, norm_def, coe_zero]; exact oneSidedHolderNorm_zero θ
  dist_comm u v := by rw [dist_def, dist_def, ← neg_sub v u, norm_neg_eq]
  dist_triangle u v w := by
    rw [dist_def, dist_def, dist_def, show u - w = (u - v) + (v - w) by abel,
      norm_def, norm_def, norm_def, coe_add]
    exact oneSidedHolderNorm_add_le (u - v).isHolder (v - w).isHolder
  eq_of_dist_eq_zero {u v} h := ext fun x ↦
    sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_apply_le_norm (u - v) x).trans_eq (dist_def u v ▸ h)))
/-- Commutative normed ring structure on `HolderAlg T θ`. -/
noncomputable instance instNormedCommRing : NormedCommRing (HolderAlg T θ) where
  dist_eq u v := by rw [dist_def, show -u + v = -(u - v) by abel, norm_neg_eq]
  norm_mul_le u v := by
    rw [norm_def, norm_def, norm_def, coe_mul]
    exact oneSidedHolderNorm_mul_le u.isHolder v.isHolder
/-- Normed real algebra structure on `HolderAlg T θ`. -/
noncomputable instance instNormedAlgebraReal : NormedAlgebra ℝ (HolderAlg T θ) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, coe_smul, Real.norm_eq_abs]
    exact oneSidedHolderNorm_smul_le c u.isHolder

/-- Completeness of `HolderAlg T θ`, making it a commutative real Banach algebra. -/
instance instCompleteSpace : CompleteSpace (HolderAlg T θ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_c (x : OneSidedMarkovSpace T) : CauchySeq fun k ↦ u k x :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun j hj k hk ↦ (Real.dist_eq (u j x) (u k x)).trans_lt
        ((abs_apply_le_norm (u j - u k) x).trans_lt (dist_def (u j) (u k) ▸ hN j hj k hk))⟩
  let f : OneSidedMarkovSpace T → ℝ := fun x ↦ limUnder atTop fun k ↦ u k x
  have hpt (x) : Tendsto (fun k ↦ u k x) atTop (𝓝 (f x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hpt_c x))
  have htail {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ k ≥ N, (∀ x, |u k x - f x| ≤ ε / 2) ∧
      ∀ (n : ℕ) (x y : OneSidedMarkovSpace T), OneSidedAgreesUpTo n x y →
        |(u k x - f x) - (u k y - f y)| ≤ (ε / 2) * θ ^ n := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ⟨fun x ↦ le_of_tendsto ((tendsto_const_nhds.sub (hpt x)).abs) ?_,
      fun n x y hxy ↦ le_of_tendsto (((tendsto_const_nhds.sub (hpt x)).sub
        (tendsto_const_nhds.sub (hpt y))).abs) ?_⟩⟩
    · filter_upwards [eventually_ge_atTop N] with j hj
      exact (abs_apply_le_norm (u k - u j) x).trans (dist_def (u k) (u j) ▸ (hN k hk j hj).le)
    · filter_upwards [eventually_ge_atTop N] with j hj
      have hsemi : oneSidedHolderSeminorm θ ⇑(u k - u j) ≤ ε / 2 :=
        (le_add_of_nonneg_left (oneSidedSupNorm_nonneg ⇑(u k - u j))).trans
          (by rw [← oneSidedHolderNorm_def, ← norm_def, ← dist_def]; exact (hN k hk j hj).le)
      exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow (u k - u j).isHolder hxy).trans
        (mul_le_mul_of_nonneg_right hsemi (pow_nonneg (Fact.out : 0 < θ).le n))
  obtain ⟨N₀, hN₀⟩ := htail two_pos
  have hf_hol : IsOneSidedHolder θ f := by
    rw [show f = ⇑(u N₀) - (fun x ↦ u N₀ x - f x) from funext fun x ↦ by
      change f x = u N₀ x - (u N₀ x - f x); ring]
    exact (u N₀).isHolder.sub (isOneSidedHolder_of_bounds Fact.out (by norm_num) (by norm_num)
      (hN₀ N₀ le_rfl).1 (hN₀ N₀ le_rfl).2).1
  refine ⟨⟨f, hf_hol⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (half_pos hε); refine ⟨N, fun k hk ↦ ?_⟩
  have hle : dist (u k) ⟨f, hf_hol⟩ ≤ ε / 2 / 2 + ε / 2 / 2 := by
    rw [dist_def, norm_def]; exact (isOneSidedHolder_of_bounds (T := T) Fact.out (by positivity)
      (by positivity) (hN k hk).1 (hN k hk).2).2.2.2
  linarith

/-- Pointwise evaluation of `NormedSpace.exp` on `HolderAlg T θ` coincides with `Real.exp`. -/
@[simp] theorem exp_apply (u : HolderAlg T θ) (x : OneSidedMarkovSpace T) :
    NormedSpace.exp u x = Real.exp (u x) := by
  let ev : HolderAlg T θ →+* ℝ :=
    { toFun := fun v ↦ v x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous ev := (LipschitzWith.of_dist_le_mul (K := 1) fun v w ↦ by
    simpa [ev, Real.dist_eq, dist_def] using abs_apply_le_norm (v - w) x).continuous
  simpa [ev, Real.exp_eq_exp_ℝ] using NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) ev hcont u
    (NormedSpace.expSeries_radius_eq_top ℝ (HolderAlg T θ) ▸ edist_lt_top _ _)
end AlgebraAndNorm
end HolderAlg

section TransferCLM
variable {ι : Type*} {T : ι → ι → Prop} {θ : ℝ} [Fact (0 < θ)] [Fact (θ < 1)]
/-- Continuous linear Ruelle transfer operator on `HolderAlg T θ`. -/
noncomputable def sftTransferCLM [Fintype ι] {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder θ ψ) : HolderAlg T θ →L[ℝ] HolderAlg T θ :=
  LinearMap.mkContinuous
    { toFun := fun g : HolderAlg T θ ↦ ⟨sftTransferOp T ψ ⇑g, by
        rw [funext (sftTransferOp_apply T ψ ⇑g)]
        exact (isOneSidedHolder_sftBranchTransferOp Fact.out Fact.out hψ g.isHolder).1⟩
      map_add' := fun g₁ g₂ ↦ HolderAlg.ext fun x ↦ sftTransferOp_add T ψ ⇑g₁ ⇑g₂ x
      map_smul' := fun c g ↦ HolderAlg.ext fun x ↦ sftTransferOp_smul T ψ c ⇑g x }
    ((Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) * (3 + oneSidedHolderSeminorm θ ψ) + 1)
    fun g ↦ by
      rw [HolderAlg.norm_def, HolderAlg.norm_def, LinearMap.coe_mk, AddHom.coe_mk,
        HolderAlg.coe_mk, funext (sftTransferOp_apply T ψ ⇑g)]
      exact (isOneSidedHolder_sftBranchTransferOp Fact.out Fact.out hψ g.isHolder).2
lemma sftTransferCLM_def [Fintype ι] {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder θ ψ) (g : HolderAlg T θ) (x) :
    sftTransferCLM hψ g x = sftTransferOp T ψ g x := rfl
@[simp, grind =] lemma sftTransferCLM_apply [Fintype ι] {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder θ ψ) (g : HolderAlg T θ) (x) :
    sftTransferCLM hψ g x = sftTransferOp T ψ g x := rfl
@[simp] lemma sftTransferCLM_pow_apply [Fintype ι] {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder θ ψ) (n : ℕ) (g : HolderAlg T θ) (x) :
    ((sftTransferCLM hψ) ^ n) g x = (sftTransferOp T ψ)^[n] g x := by
  induction n generalizing g x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      sftTransferCLM_apply, Function.iterate_succ_apply']
    exact congrFun (congrArg (sftTransferOp T ψ) (funext (ih g))) x

/-- Continuous linear integration functional $g \mapsto \int g\,d\mu$ on `HolderAlg T θ`. -/
noncomputable def holderIntCLM [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure (OneSidedMarkovSpace T)) [IsFiniteMeasure μ] : HolderAlg T θ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g : HolderAlg T θ ↦ ∫ x, g x ∂μ
      map_add' := fun g₁ g₂ ↦ integral_add (g₁.isHolder.integrable Fact.out μ)
        (g₂.isHolder.integrable Fact.out μ)
      map_smul' := fun c g ↦ by
        change (∫ x, c * g x ∂μ) = c • ∫ x, g x ∂μ; rw [integral_const_mul, smul_eq_mul] }
    (μ.real Set.univ) fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono (g.isHolder.integrable Fact.out μ).abs (integrable_const ‖g‖)
          fun x ↦ HolderAlg.abs_apply_le_norm g x).trans_eq (by rw [integral_const, smul_eq_mul]))
lemma holderIntCLM_def [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure (OneSidedMarkovSpace T)) [IsFiniteMeasure μ] (g : HolderAlg T θ) :
    holderIntCLM μ g = ∫ x, g x ∂μ := rfl
@[simp, grind =] lemma holderIntCLM_apply [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure (OneSidedMarkovSpace T)) [IsFiniteMeasure μ]
    (g : HolderAlg T θ) : holderIntCLM μ g = ∫ x, g x ∂μ := rfl

/-- **Spectral-gap Neumann summability on `HolderAlg T θ`** under `IsRuelleGibbsEquilibrium`. -/
theorem summable_norm_pow_reduced_sftTransferCLM [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [TopologicalSpace ι] {lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
    {μ₀ ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
    (hRG : IsRuelleGibbsEquilibrium T θ ψ lam h μ₀ ν νHat) :
    have := hRG.isProbabilityMeasure_m
    Summable (fun k : ℕ ↦
      ‖(lam⁻¹ • sftTransferCLM hRG.isOneSidedHolder_potential -
        ContinuousLinearMap.smulRight (holderIntCLM (θ := θ) μ₀)
          (⟨h, hRG.isOneSidedHolder_eigenfunc⟩ : HolderAlg T θ)) ^ k‖) := by
  have := hRG.isProbabilityMeasure_m
  set L := sftTransferCLM hRG.isOneSidedHolder_potential
  set h_alg : HolderAlg T θ := ⟨h, hRG.isOneSidedHolder_eigenfunc⟩
  set P := ContinuousLinearMap.smulRight (holderIntCLM (θ := θ) μ₀) h_alg; set A := lam⁻¹ • L
  have hAh : A h_alg = h_alg := HolderAlg.ext fun x ↦ by
    simp [A, L, h_alg, hRG.sftTransferOp_eigenfunc x, inv_mul_cancel_left₀ hRG.eigval_pos.ne']
  have hAP : A * P = P := ContinuousLinearMap.ext fun g ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_smul, hAh]
  have hAkP (k : ℕ) : A ^ k * P = P := by
    induction k with | zero => simp | succ _ ih => rw [pow_succ, mul_assoc, hAP, ih]
  have hPA : P * A = P := ContinuousLinearMap.ext fun g ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
    congr 1; simp only [holderIntCLM_apply, A, smul_apply, HolderAlg.smul_apply, L,
      sftTransferCLM_apply]
    rw [integral_const_mul, hRG.integral_sftTransferOp_m g (g.isHolder.measurable hRG.rho_lt_one)
      ⟨‖g‖, HolderAlg.abs_apply_le_norm g⟩, inv_mul_cancel_left₀ hRG.eigval_pos.ne']
  have hPP : P * P = P := ContinuousLinearMap.ext fun g ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, map_smul,
      smul_eq_mul, holderIntCLM_apply μ₀ h_alg, HolderAlg.coe_mk, hRG.integral_eigenfunc_m, mul_one]
  have hpow (m : ℕ) : (A - P) ^ (m + 1) = A ^ (m + 1) - P := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ (A - P) (r + 1), ih, sub_mul, mul_sub, mul_sub, ← pow_succ, hAkP, hPA, hPP]; abel
  obtain ⟨C, hC0, θ₁, ⟨hθ₁0, hθ₁1⟩, hgap⟩ := hRG.spectral_gap
  have hnorm_le (m : ℕ) : ‖(A - P) ^ (m + 1)‖ ≤ C * θ₁ ^ (m + 1) := by
    rw [hpow m]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (pow_nonneg hθ₁0.le (m + 1)))
      fun g ↦ ?_
    have hApow (k : ℕ) : A ^ k = (lam⁻¹ ^ k) • (L ^ k) := by
      induction k with
      | zero => simp
      | succ _ ih => rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, ← pow_succ, ← pow_succ]
    rw [HolderAlg.norm_def, show ⇑((A ^ (m + 1) - P) g) = fun x ↦
        lam⁻¹ ^ (m + 1) * (sftTransferOp T ψ)^[m + 1] g x - (∫ y, g y ∂μ₀) * h x from
      funext fun x ↦ by
        change (A ^ (m + 1)) g x - P g x = _
        rw [hApow (m + 1), smul_apply, HolderAlg.smul_apply, sftTransferCLM_pow_apply]; rfl]
    exact hgap g g.isHolder (m + 1)
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
    (((summable_geometric_of_lt_one hθ₁0.le hθ₁1).mul_left C).comp_injective (add_left_injective 1))
end TransferCLM
end HolderBanachAlgebra

/-! ### 3. Gibbs Cylinder Bounds, Full Support, Ergodicity, and Periodic-Point Pressure -/

section GibbsAndPeriodicPressure
/-- Prepend a finite word `w : Fin m → ι` to `z : OneSidedMarkovSpace (FullRel ι)`. -/
def prependWord {ι : Type*} {m : ℕ} (w : Fin m → ι)
    (z : OneSidedMarkovSpace (FullRel ι)) : OneSidedMarkovSpace (FullRel ι) :=
  ⟨fun k ↦ if hk : k < m then w ⟨k, hk⟩ else z.1 (k - m),
    mem_oneSidedMarkovSet_iff.mpr (isOneSidedMarkovAdmissible_iff.mpr fun _ ↦
      (fullRel_iff _ _).mpr trivial)⟩
lemma prependWord_def {ι : Type*} {m : ℕ} (w : Fin m → ι)
    (z : OneSidedMarkovSpace (FullRel ι)) (k : ℕ) :
    (prependWord w z).1 k = if hk : k < m then w ⟨k, hk⟩ else z.1 (k - m) := rfl

private lemma prependWord_succ_eq_cons {ι : Type*} {m : ℕ} (w : Fin (m + 1) → ι)
    (z : OneSidedMarkovSpace (FullRel ι)) : prependWord w z =
      oneSidedMarkovCons (w 0) (prependWord (Fin.tail w) z) ((fullRel_iff _ _).mpr trivial) := by
  refine Subtype.ext (funext fun k ↦ ?_)
  cases k with
  | zero => simp [prependWord_def]
  | succ j =>
    rw [oneSidedMarkovCons_val_succ, prependWord_def, prependWord_def]
    by_cases hj : j < m
    · rw [dite_eq_left (Nat.succ_lt_succ hj), dite_eq_left hj]; rfl
    · rw [dite_eq_right (fun h ↦ hj (Nat.lt_of_succ_lt_succ h)), dite_eq_right hj,
        Nat.succ_sub_succ_eq_sub]

/-- Prepending `w` lands inside `Dynamics.oneSidedCylinder (Dynamics.FullRel ι) w`. -/
theorem mem_oneSidedCylinder_prependWord {ι : Type*} {m : ℕ} (w : Fin m → ι)
    (z : OneSidedMarkovSpace (FullRel ι)) : prependWord w z ∈ oneSidedCylinder (FullRel ι) w :=
  mem_oneSidedCylinder_iff.mpr fun j ↦ by simp [prependWord_def, j.2]

private lemma sftTransferOp_iterate_indicator_cylinder {ι : Type*} [Fintype ι]
    (ζ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    ∀ {m : ℕ} (w : Fin m → ι) (g : OneSidedMarkovSpace (FullRel ι) → ℝ) (z),
      (sftTransferOp (FullRel ι) ζ)^[m]
        (fun y ↦ g y * (oneSidedCylinder (FullRel ι) w).indicator (fun _ ↦ 1) y) z =
        Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m (prependWord w z)) *
          g (prependWord w z)
  | 0, w, g, z => by
    have huniv : oneSidedCylinder (FullRel ι) w = Set.univ := by
      ext y; simp [mem_oneSidedCylinder_iff]
    have hz : prependWord w z = z := Subtype.ext (funext fun k ↦ by simp [prependWord_def])
    simp [huniv, hz, birkhoffSum_zero_apply]
  | m + 1, w, g, z => by
    let F y := g y * (oneSidedCylinder (FullRel ι) w).indicator (fun _ ↦ 1) y
    have hstep : sftTransferOp (FullRel ι) ζ F = fun y ↦
        (Real.exp (ζ (oneSidedMarkovCons (w 0) y ((fullRel_iff _ _).mpr trivial))) *
          g (oneSidedMarkovCons (w 0) y ((fullRel_iff _ _).mpr trivial))) *
        (oneSidedCylinder (FullRel ι) (Fin.tail w)).indicator (fun _ ↦ 1) y := by
      funext y; classical
      rw [sftTransferOp_def, Finset.sum_eq_single (w 0)]
      · have htriv : FullRel ι (w 0) (y.1 0) := (fullRel_iff _ _).mpr trivial
        rw [dite_eq_left htriv]; dsimp only [F]
        have hmem_iff : oneSidedMarkovCons (w 0) y htriv ∈ oneSidedCylinder (FullRel ι) w ↔
            y ∈ oneSidedCylinder (FullRel ι) (Fin.tail w) := by
          simp only [mem_oneSidedCylinder_iff, Fin.tail_def]
          exact ⟨fun h j ↦ by simpa using h j.succ,
            fun h j ↦ Fin.cases (by simp) (fun k ↦ by simpa using h k) j⟩
        by_cases hy : y ∈ oneSidedCylinder (FullRel ι) (Fin.tail w)
        · rw [Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy]; ring
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy]; ring
      · intro a _ ha; have htriv : FullRel ι a (y.1 0) := (fullRel_iff _ _).mpr trivial
        rw [dite_eq_left htriv]; dsimp only [F]
        have hnot : oneSidedMarkovCons a y htriv ∉ oneSidedCylinder (FullRel ι) w :=
          fun hm ↦ ha (by simpa using (mem_oneSidedCylinder_iff.mp hm) 0)
        rw [Set.indicator_of_notMem hnot, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ (w 0)) h
    have hshift : oneSidedMarkovShift (FullRel ι) (prependWord w z) = prependWord (Fin.tail w) z :=
      by rw [prependWord_succ_eq_cons, oneSidedMarkovShift_oneSidedMarkovCons]
    change (sftTransferOp (FullRel ι) ζ)^[m + 1] F z = _
    rw [Function.iterate_succ_apply, hstep,
      sftTransferOp_iterate_indicator_cylinder ζ (Fin.tail w),
      ← prependWord_succ_eq_cons w z, ← hshift, birkhoffSum_succ_apply', Real.exp_add]; ring

private lemma abs_birkhoffSum_sub_le_of_mem_cylinder {ι : Type*} {θ : ℝ}
    {ζ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hθ1 : θ < 1) (hζ : IsOneSidedHolder θ ζ)
    {m : ℕ} {w : Fin m → ι} {x y : OneSidedMarkovSpace (FullRel ι)}
    (hx : x ∈ oneSidedCylinder (FullRel ι) w) (hy : y ∈ oneSidedCylinder (FullRel ι) w) :
    |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m x -
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m y| ≤
      oneSidedHolderSeminorm θ ζ / (1 - θ) := by
  have hθ0 : 0 < θ := hζ.1; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set σ := oneSidedMarkovShift (FullRel ι)
  have htri (n : ℕ) : |birkhoffSum σ ζ n x - birkhoffSum σ ζ n y| ≤
      ∑ k ∈ Finset.range n, |ζ (σ^[k] x) - ζ (σ^[k] y)| := by
    induction n with
    | zero => simp [birkhoffSum_zero_apply]
    | succ _ ih =>
      rw [birkhoffSum_succ_apply, birkhoffSum_succ_apply, Finset.sum_range_succ, add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add ih le_rfl)
  have hterm : ∀ k ∈ Finset.range m,
      |ζ (σ^[k] x) - ζ (σ^[k] y)| ≤ oneSidedHolderSeminorm θ ζ * θ ^ (m - 1 - k) := fun k hk ↦ by
    have hkm : k < m := Finset.mem_range.mp hk
    have hagr : OneSidedAgreesUpTo (m - k) (σ^[k] x) (σ^[k] y) :=
      oneSidedAgreesUpTo_iff.mpr fun j hj ↦ by
        rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
        exact ((mem_oneSidedCylinder_iff.mp hx) ⟨j + k, by omega⟩).trans
          ((mem_oneSidedCylinder_iff.mp hy) ⟨j + k, by omega⟩).symm
    exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow hζ hagr).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1.le (by omega))
        (oneSidedHolderSeminorm_nonneg hθ0 ζ))
  have hsum_eq : ∑ k ∈ Finset.range m, θ ^ (m - 1 - k) = ∑ j ∈ Finset.range m, θ ^ j :=
    Finset.sum_bij (fun k _ ↦ m - 1 - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)
  have hgeom : ∑ j ∈ Finset.range m, θ ^ j ≤ (1 - θ)⁻¹ := by
    have hne : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ1.ne
    rw [geom_sum_eq hθ1.ne, show (θ ^ m - 1) / (θ - 1) = (1 - θ ^ m) / (1 - θ) by
      field_simp [hne, h1θ.ne']; ring, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ0.le m]) h1θ.le
  refine ((htri m).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [← Finset.mul_sum, hsum_eq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hgeom (oneSidedHolderSeminorm_nonneg hθ0 ζ)

private lemma integral_holderAlg_mul_comp_shift_iterate {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [TopologicalSpace ι]
    {T : ι → ι → Prop} {ρ lam : ℝ} [Fact (0 < ρ)] [Fact (ρ < 1)]
    {ψ h : OneSidedMarkovSpace T → ℝ} {μ₀ ν : Measure (OneSidedMarkovSpace T)}
    {νHat : Measure (TwoSidedMarkovSpace T)}
    (hRG : IsRuelleGibbsEquilibrium T ρ ψ lam h μ₀ ν νHat) (g : HolderAlg T ρ) (n : ℕ)
    {η : OneSidedMarkovSpace T → ℝ} (hη_m : Measurable η) (hη_b : ∀ x, |η x| ≤ 1) :
    lam ^ n * ∫ y, g y * η ((oneSidedMarkovShift T)^[n] y) ∂μ₀ =
      ∫ x, ((sftTransferCLM hRG.isOneSidedHolder_potential ^ n) g) x * η x ∂μ₀ := by
  induction n generalizing g η with
  | zero => simp
  | succ k ih =>
    have hstep (x) : sftTransferOp T ψ (fun y ↦ g y * η ((oneSidedMarkovShift T)^[k + 1] y)) x =
        (sftTransferCLM hRG.isOneSidedHolder_potential g) x *
          η ((oneSidedMarkovShift T)^[k] x) := by
      rw [sftTransferCLM_apply, sftTransferOp_apply, sftTransferOp_apply,
        sftBranchTransferOp_def, sftBranchTransferOp_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hx : x ∈ oneSidedBranchDomain T a
      · rw [branchWeight_of_mem hx, Function.iterate_succ_apply,
          oneSidedMarkovShift_oneSidedInverseBranch hx]; ring
      · rw [branchWeight_of_notMem hx]; ring
    have hgη_m : Measurable (fun y ↦ g y * η ((oneSidedMarkovShift T)^[k + 1] y)) :=
      (g.isHolder.measurable hRG.rho_lt_one).mul
        (hη_m.comp ((measurable_oneSidedMarkovShift T).iterate (k + 1)))
    have hgη_b (y) : |g y * η ((oneSidedMarkovShift T)^[k + 1] y)| ≤ ‖g‖ :=
      (abs_mul _ _).trans_le ((mul_le_mul (HolderAlg.abs_apply_le_norm g y) (hη_b _)
        (abs_nonneg _) (norm_nonneg g)).trans_eq (mul_one _))
    rw [pow_succ, mul_assoc,
      ← hRG.integral_sftTransferOp_m (fun y ↦ g y * η ((oneSidedMarkovShift T)^[k + 1] y))
        hgη_m ⟨‖g‖, hgη_b⟩,
      funext hstep, ih (sftTransferCLM hRG.isOneSidedHolder_potential g) hη_m hη_b]
    congr 1

section EquilibriumFullRel
variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {θ : ℝ}

/-- **Gibbs cylinder property** on `Dynamics.OneSidedMarkovSpace (Dynamics.FullRel ι)`. -/
theorem exists_gibbs_cylinder_bounds (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ζ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hζ : IsOneSidedHolder θ ζ)
    {ν : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure ν]
    (hν_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) ζ ν =
      sftTopologicalPressure (FullRel ι) ζ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (w : Fin m → ι) (x : OneSidedMarkovSpace (FullRel ι)),
      x ∈ oneSidedCylinder (FullRel ι) w →
        C⁻¹ ≤ ν.real (oneSidedCylinder (FullRel ι) w) /
            Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m x -
              (m : ℝ) * sftTopologicalPressure (FullRel ι) ζ) ∧
          ν.real (oneSidedCylinder (FullRel ι) w) /
            Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m x -
              (m : ℝ) * sftTopologicalPressure (FullRel ι) ζ) ≤ C := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : Fact (0 < θ) := ⟨hθ0⟩; let _ : Fact (θ < 1) := ⟨hθ1⟩
  obtain ⟨lam, h, μ₀, ν₀, νHat, hRG⟩ :=
    ruelle_perronFrobenius_gibbs_of_isPrimitive isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hζ
  have hν_eq : ν = ν₀ := hRG.eq_of_measureFreeEnergy_eq_sftTopologicalPressure hν_mp hν_fe
  have := hRG.isProbabilityMeasure_m
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder hRG.isOneSidedHolder_eigenfunc hθ1
    hRG.eigenfunc_pos
  have hhi (y) : h y ≤ oneSidedSupNorm h :=
    (le_abs_self (h y)).trans (abs_apply_le_oneSidedSupNorm hRG.isOneSidedHolder_eigenfunc y)
  let D := oneSidedHolderSeminorm θ ζ / (1 - θ)
  let C := max (oneSidedSupNorm h * Real.exp D) (c₀⁻¹ * Real.exp D) + 1
  have hC1 : 1 ≤ C := by
    linarith [le_max_left (oneSidedSupNorm h * Real.exp D) (c₀⁻¹ * Real.exp D),
      mul_nonneg (oneSidedSupNorm_nonneg h) (Real.exp_pos D).le]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC1, fun m w x hx ↦ ?_⟩
  let S := oneSidedCylinder (FullRel ι) w
  have hSm := measurableSet_oneSidedCylinder (FullRel ι) w
  let f_alg : HolderAlg (FullRel ι) θ :=
    ⟨h, hRG.isOneSidedHolder_eigenfunc⟩ * ⟨S.indicator (fun _ ↦ 1),
      isOneSidedHolder_indicator_cylinder hθ0 w⟩
  let g_alg := (sftTransferCLM hRG.isOneSidedHolder_potential ^ m) f_alg
  have hiter_int := (integral_holderAlg_mul_comp_shift_iterate hRG f_alg m
    (η := fun _ ↦ 1) measurable_const (by simp)).symm
  simp only [mul_one] at hiter_int
  have hf_int : ∫ y, f_alg y ∂μ₀ = ν.real S := by
    rw [show (⇑f_alg : _ → ℝ) = fun y ↦ h y * S.indicator (fun _ ↦ 1) y from rfl,
      hν_eq, ← hRG.integral_nu_eq, integral_indicator_const _ hSm, smul_eq_mul, mul_one]
  rw [hf_int, show lam ^ m = Real.exp ((m : ℝ) * sftTopologicalPressure (FullRel ι) ζ) by
    rw [hRG.sftTopologicalPressure_eq_log_eigval, Real.exp_nat_mul,
      Real.exp_log hRG.eigval_pos]] at hiter_int
  have hg_eq (z) : g_alg z =
      Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m (prependWord w z)) *
        h (prependWord w z) :=
    (sftTransferCLM_pow_apply hRG.isOneSidedHolder_potential m f_alg z).trans
      (sftTransferOp_iterate_indicator_cylinder ζ w h z)
  have hg_int : Integrable (⇑g_alg) μ₀ := g_alg.isHolder.integrable hθ1 μ₀
  set Sx := birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m x
  set P := sftTopologicalPressure (FullRel ι) ζ
  have hdiff (z) := abs_birkhoffSum_sub_le_of_mem_cylinder hθ1 hζ
    (mem_oneSidedCylinder_prependWord w z) hx
  have hpt_hi (z) : g_alg z ≤ C * Real.exp Sx := by
    have hexp_le : Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m (prependWord w z)) ≤
        Real.exp D * Real.exp Sx := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff z)).2])
    rw [hg_eq z]
    exact ((mul_le_mul hexp_le (hhi _) (hRG.eigenfunc_pos _).le (by positivity)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le)
  have hpt_lo (z) : C⁻¹ * Real.exp Sx ≤ g_alg z := by
    have hexp_ge : Real.exp (-D) * Real.exp Sx ≤
        Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m (prependWord w z)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff z)).1])
    have hcC : C⁻¹ ≤ c₀ * Real.exp (-D) := by
      rw [show c₀ * Real.exp (-D) = (c₀⁻¹ * Real.exp D)⁻¹ by rw [Real.exp_neg, mul_inv, inv_inv],
        inv_le_inv₀ hC_pos (mul_pos (inv_pos.mpr hc₀) (Real.exp_pos D))]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    rw [hg_eq z]
    exact ((mul_le_mul_of_nonneg_right hcC (Real.exp_pos _).le).trans_eq (by ring)).trans
      (mul_le_mul hexp_ge (hlo _) hc₀.le (Real.exp_pos _).le)
  have hint_hi : ∫ z, g_alg z ∂μ₀ ≤ C * Real.exp Sx :=
    (integral_mono hg_int (integrable_const _) hpt_hi).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hint_lo : C⁻¹ * Real.exp Sx ≤ ∫ z, g_alg z ∂μ₀ :=
    (by rw [integral_const, probReal_univ, one_smul] :
      C⁻¹ * Real.exp Sx = ∫ _z, C⁻¹ * Real.exp Sx ∂μ₀).trans_le
      (integral_mono (integrable_const _) hg_int hpt_lo)
  rw [show ν.real S / Real.exp (Sx - (m : ℝ) * P) = (∫ z, g_alg z ∂μ₀) / Real.exp Sx by
    rw [Real.exp_sub Sx ((m : ℝ) * P), div_div_eq_mul_div, mul_comm (ν.real S), hiter_int]]
  exact ⟨(le_div_iff₀ (Real.exp_pos Sx)).mpr hint_lo,
    (div_le_iff₀ (Real.exp_pos Sx)).mpr hint_hi⟩

/-- **Full cylinder support** of equilibrium states on `OneSidedMarkovSpace (FullRel ι)`. -/
theorem cylinder_measureReal_pos (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ζ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hζ : IsOneSidedHolder θ ζ)
    {ν : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure ν]
    (hν_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) ζ ν =
      sftTopologicalPressure (FullRel ι) ζ) {m : ℕ} (w : Fin m → ι) :
    0 < ν.real (oneSidedCylinder (FullRel ι) w) := by
  obtain ⟨C, hC1, hC⟩ := exists_gibbs_cylinder_bounds hθ0 hθ1 hζ hν_mp hν_fe
  let x₀ := prependWord w (constOneSidedFull (Classical.arbitrary ι))
  have hlo := (hC m w x₀ (mem_oneSidedCylinder_prependWord w _)).1
  have hpos_exp := Real.exp_pos (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ m x₀ -
    (m : ℝ) * sftTopologicalPressure (FullRel ι) ζ)
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hC1)) hpos_exp)
    ((le_div_iff₀ hpos_exp).mp hlo)

/-- **Ergodicity of equilibrium states on the full one-sided shift**. -/
theorem ergodic_of_equilibrium_fullRel (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ζ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hζ : IsOneSidedHolder θ ζ)
    {ν : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure ν]
    (hν_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) ζ ν =
      sftTopologicalPressure (FullRel ι) ζ) :
    Ergodic (oneSidedMarkovShift (FullRel ι)) ν := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : Fact (0 < θ) := ⟨hθ0⟩; let _ : Fact (θ < 1) := ⟨hθ1⟩
  obtain ⟨lam, h, μ₀, ν₀, νHat, hRG⟩ :=
    ruelle_perronFrobenius_gibbs_of_isPrimitive isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hζ
  obtain rfl : ν = ν₀ := hRG.eq_of_measureFreeEnergy_eq_sftTopologicalPressure hν_mp hν_fe
  have := hRG.isProbabilityMeasure_m; have hlam_pos : 0 < lam := hRG.eigval_pos
  set σ := oneSidedMarkovShift (FullRel ι)
  obtain ⟨C, hC0, θ₁, ⟨hθ₁0, hθ₁1⟩, hgap⟩ := hRG.spectral_gap
  have hint_ind (A : Set (OneSidedMarkovSpace (FullRel ι))) (hAm : MeasurableSet A) :
      ∫ y, h y * A.indicator (fun _ ↦ (1 : ℝ)) y ∂μ₀ = ν.real A := by
    rw [← hRG.integral_nu_eq, integral_indicator_const _ hAm, smul_eq_mul, mul_one]
  refine Ergodic.of_preimage_eq hν_mp fun E hE hσE ↦ ?_
  have hcyl_indep {k : ℕ} (w : Fin k → ι) :
      ν.real (oneSidedCylinder (FullRel ι) w ∩ E) =
        ν.real (oneSidedCylinder (FullRel ι) w) * ν.real E := by
    let S := oneSidedCylinder (FullRel ι) w
    have hSm := measurableSet_oneSidedCylinder (FullRel ι) w
    let h_alg : HolderAlg (FullRel ι) θ := ⟨h, hRG.isOneSidedHolder_eigenfunc⟩
    let g_alg : HolderAlg (FullRel ι) θ := h_alg * ⟨S.indicator (fun _ ↦ 1),
      isOneSidedHolder_indicator_cylinder hθ0 w⟩
    let φ : OneSidedMarkovSpace (FullRel ι) → ℝ := E.indicator (fun _ ↦ 1)
    have hφ_m : Measurable φ := measurable_const.indicator hE
    have hφ_b (x) : |φ x| ≤ 1 := by by_cases hx : x ∈ E <;> simp [φ, hx]
    have hφ_inv (n : ℕ) (y) : φ (σ^[n] y) = φ y := by
      have hmem : σ^[n] y ∈ E ↔ y ∈ E := by
        rw [← Set.mem_preimage, Function.IsFixedPt.preimage_iterate hσE n]
      by_cases hy : y ∈ E <;> simp [φ, hy, hmem.mpr, mt hmem.mp]
    have hlhs : ∫ y, g_alg y * φ y ∂μ₀ = ν.real (S ∩ E) := by
      rw [← hint_ind (S ∩ E) (hSm.inter hE)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        change (h y * S.indicator (fun _ ↦ (1 : ℝ)) y) * E.indicator (fun _ ↦ (1 : ℝ)) y =
          h y * (S ∩ E).indicator (fun _ ↦ (1 : ℝ)) y
        by_cases hyS : y ∈ S <;> by_cases hyE : y ∈ E <;> simp [hyS, hyE])
    have hbound (n : ℕ) : |ν.real (S ∩ E) - ν.real S * ν.real E| ≤ C * θ₁ ^ n * ‖g_alg‖ := by
      let u_n : HolderAlg (FullRel ι) θ :=
        (lam⁻¹ ^ n) • ((sftTransferCLM hRG.isOneSidedHolder_potential ^ n) g_alg)
      let v_n : HolderAlg (FullRel ι) θ := (∫ y, g_alg y ∂μ₀) • h_alg
      have hiter_m := integral_holderAlg_mul_comp_shift_iterate hRG g_alg n hφ_m hφ_b
      rw [show (fun y ↦ g_alg y * φ (σ^[n] y)) = fun y ↦ g_alg y * φ y from
        funext fun y ↦ by rw [hφ_inv n y], hlhs] at hiter_m
      have hid_n : ν.real (S ∩ E) = ∫ x, u_n x * φ x ∂μ₀ := by
        have := congrArg (lam⁻¹ ^ n * ·) hiter_m
        simp only [inv_pow, inv_mul_cancel_left₀ (pow_pos hlam_pos n).ne'] at this
        rw [this, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [u_n, inv_pow, mul_assoc])
      have hrhs_n : ν.real S * ν.real E = ∫ x, v_n x * φ x ∂μ₀ := by
        rw [← hint_ind S hSm, ← hint_ind E hE, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          change (∫ y, g_alg y ∂μ₀) * (h x * φ x) = ((∫ y, g_alg y ∂μ₀) * h x) * φ x; ring)
      have hmul_int (w : HolderAlg (FullRel ι) θ) : Integrable (fun x ↦ w x * φ x) μ₀ :=
        Integrable.of_bound ((w.isHolder.measurable hθ1).mul hφ_m).aestronglyMeasurable ‖w‖
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (HolderAlg.abs_apply_le_norm w x) (hφ_b x) (abs_nonneg _)
              (norm_nonneg w)).trans_eq (mul_one _))
      have hDn_norm : ‖u_n - v_n‖ ≤ C * θ₁ ^ n * ‖g_alg‖ := by
        rw [HolderAlg.norm_def, HolderAlg.norm_def, show ⇑(u_n - v_n) = fun x ↦
            lam⁻¹ ^ n * (sftTransferOp (FullRel ι) ζ)^[n] ⇑g_alg x - (∫ y, g_alg y ∂μ₀) * h x from
          funext fun x ↦ by
            change lam⁻¹ ^ n * ((sftTransferCLM hRG.isOneSidedHolder_potential ^ n) g_alg) x -
              (∫ y, g_alg y ∂μ₀) * h x = _
            rw [sftTransferCLM_pow_apply]]
        exact hgap ⇑g_alg g_alg.isHolder n
      rw [hid_n, hrhs_n, ← integral_sub (hmul_int u_n) (hmul_int v_n)]
      refine abs_integral_le_integral_abs.trans
        ((integral_mono ((hmul_int u_n).sub (hmul_int v_n)).abs (integrable_const _) fun x ↦ ?_
          ).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
      simp only [Pi.sub_apply, ← sub_mul, abs_mul]
      exact (mul_le_mul ((HolderAlg.abs_apply_le_norm (u_n - v_n) x).trans hDn_norm) (hφ_b x)
        (abs_nonneg _) (mul_nonneg (mul_nonneg hC0 (pow_nonneg hθ₁0.le n)) (norm_nonneg g_alg))
          ).trans_eq (mul_one _)
    have htend : Tendsto (fun n : ℕ ↦ C * θ₁ ^ n * ‖g_alg‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₁0.le hθ₁1)).mul_const _
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' htend hbound))
  let μ₁ : Measure (OneSidedMarkovSpace (FullRel ι)) := ν.restrict E
  let μ₂ : Measure (OneSidedMarkovSpace (FullRel ι)) := ENNReal.ofReal (ν.real E) • ν
  have hμ₁_eq_μ₂ : μ₁ = μ₂ :=
    ext_of_generate_finite _ generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders (FullRel ι))
      (fun _ ⟨k, w, hs⟩ ↦ by
        subst hs; have hSm := measurableSet_oneSidedCylinder (FullRel ι) w; dsimp only [μ₁, μ₂]
        rw [Measure.restrict_apply hSm, smul_apply, smul_eq_mul,
          ← ENNReal.ofReal_toReal (measure_ne_top ν (oneSidedCylinder (FullRel ι) w ∩ E)),
          ← ENNReal.ofReal_toReal (measure_ne_top ν (oneSidedCylinder (FullRel ι) w)),
          ← Measure.real_def, ← Measure.real_def, hcyl_indep w, mul_comm,
          ENNReal.ofReal_mul measureReal_nonneg])
      (by simp [μ₁, μ₂, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν E)])
  have heval := congrArg (fun μ : Measure (OneSidedMarkovSpace (FullRel ι)) ↦ μ.real E) hμ₁_eq_μ₂
  simp only [μ₁, μ₂, Measure.real_def, Measure.restrict_apply hE, Set.inter_self,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    at heval
  have h01 : ν.real E = 0 ∨ ν.real E = 1 :=
    (mul_eq_zero.mp (show ν.real E * (ν.real E - 1) = 0 by
      change (ν E).toReal * ((ν E).toReal - 1) = 0; linarith)).imp id sub_eq_zero.mp
  rw [eventuallyEmptyOrUniv_iff]
  rcases h01 with h0 | h1
  · exact Or.inr (ae_iff.mpr (by
      simpa using ((ENNReal.toReal_eq_zero_iff (ν E)).mp h0).resolve_right (measure_ne_top ν E)))
  · have hc0 : ν.real Eᶜ = 0 := by rw [measureReal_compl hE, probReal_univ, h1, sub_self]
    exact Or.inl (ae_iff.mpr
      (((ENNReal.toReal_eq_zero_iff (ν Eᶜ)).mp hc0).resolve_right (measure_ne_top ν Eᶜ)))
end EquilibriumFullRel

/-- Periodic path $k \mapsto w(k \bmod (m + 1))$ in `OneSidedMarkovSpace (FullRel ι)`. -/
def periodicWordPt {ι : Type*} {m : ℕ} (w : Fin (m + 1) → ι) :
    OneSidedMarkovSpace (FullRel ι) :=
  ⟨fun k ↦ w ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩,
    mem_oneSidedMarkovSet_iff.mpr (isOneSidedMarkovAdmissible_iff.mpr fun _ ↦
      (fullRel_iff _ _).mpr trivial)⟩
lemma periodicWordPt_def {ι : Type*} {m : ℕ} (w : Fin (m + 1) → ι) (k : ℕ) :
    (periodicWordPt w).1 k = w ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩ := rfl
@[simp, grind =] lemma periodicWordPt_val_apply {ι : Type*} {m : ℕ} (w : Fin (m + 1) → ι) (k : ℕ) :
    (periodicWordPt w).1 k = w ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩ := rfl
/-- `periodicWordPt w` is a periodic point of period `m + 1` under `oneSidedMarkovShift`. -/
theorem isPeriodicPt_periodicWordPt {ι : Type*} {m : ℕ} (w : Fin (m + 1) → ι) :
    Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) (m + 1) (periodicWordPt w) :=
  Subtype.ext (funext fun k ↦ by
    rw [oneSidedMarkovShift_iterate_val_apply, periodicWordPt_val_apply, periodicWordPt_val_apply]
    exact congrArg w (Fin.ext (Nat.add_mod_right k (m + 1))))
/-- `periodicWordPt w` lies in `Dynamics.oneSidedCylinder (Dynamics.FullRel ι) w`. -/
theorem mem_oneSidedCylinder_periodicWordPt {ι : Type*} {m : ℕ} (w : Fin (m + 1) → ι) :
    periodicWordPt w ∈ oneSidedCylinder (FullRel ι) w :=
  mem_oneSidedCylinder_iff.mpr fun j ↦ by
    rw [periodicWordPt_val_apply]; exact congrArg w (Fin.ext (Nat.mod_eq_of_lt j.2))

/-- Explicit bijection between `(m + 1)`-periodic points and words `Fin (m + 1) → ι`. -/
def periodicPtEquivWord (ι : Type*) (m : ℕ) :
    {x : OneSidedMarkovSpace (FullRel ι) //
      Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) (m + 1) x} ≃ (Fin (m + 1) → ι) where
  toFun x j := x.1.1 j.1
  invFun w := ⟨periodicWordPt w, isPeriodicPt_periodicWordPt w⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have hstep (q r : ℕ) : x.1 ((m + 1) * q + r) = x.1 r := by
      induction q with
      | zero => simp
      | succ q ih =>
        have hper := congrFun (congrArg Subtype.val hx) ((m + 1) * q + r)
        rw [oneSidedMarkovShift_iterate_val_apply] at hper
        rw [show (m + 1) * (q + 1) + r = ((m + 1) * q + r) + (m + 1) by ring, hper, ih]
    refine Subtype.ext (Subtype.ext (funext fun k ↦ ?_))
    rw [periodicWordPt_val_apply]; conv_rhs => rw [← Nat.div_add_mod k (m + 1)]
    exact (hstep (k / (m + 1)) (k % (m + 1))).symm
  right_inv w := funext fun j ↦ by
    dsimp only; rw [periodicWordPt_val_apply]; exact congrArg w (Fin.ext (Nat.mod_eq_of_lt j.2))
@[simp, grind =] lemma periodicPtEquivWord_apply {ι : Type*} (m : ℕ)
    (x : {x : OneSidedMarkovSpace (FullRel ι) //
      Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) (m + 1) x})
    (j : Fin (m + 1)) : periodicPtEquivWord ι m x j = x.1.1 j.1 := rfl
@[simp, grind =] lemma periodicPtEquivWord_symm_apply {ι : Type*} (m : ℕ) (w : Fin (m + 1) → ι) :
    ((periodicPtEquivWord ι m).symm w).1 = periodicWordPt w := rfl

/-- **Periodic-point topological pressure formula** on `OneSidedMarkovSpace (FullRel ι)`. -/
theorem tendsto_periodic_pressure_fullRel {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ζ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hζ : IsOneSidedHolder θ ζ) :
    Tendsto (fun m : ℕ ↦
      Real.log (∑ w : Fin (m + 1) → ι,
        Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ (m + 1) (periodicWordPt w))) /
        ((m + 1 : ℕ) : ℝ))
      atTop (𝓝 (sftTopologicalPressure (FullRel ι) ζ)) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨ν, ⟨hν_prob, hν_mp, hν_fe⟩, _⟩ :=
    existsUnique_oneSided_equilibrium isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hζ
  obtain ⟨C, hC1, hC⟩ := exists_gibbs_cylinder_bounds hθ0 hθ1 hζ hν_mp hν_fe
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1; set P := sftTopologicalPressure (FullRel ι) ζ
  let Z (m : ℕ) : ℝ := ∑ w : Fin (m + 1) → ι,
    Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ζ (m + 1) (periodicWordPt w))
  have hZ_pos (m : ℕ) : 0 < Z m := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ_bounds (m : ℕ) : C⁻¹ * Real.exp (((m + 1 : ℕ) : ℝ) * P) ≤ Z m ∧
      Z m ≤ C * Real.exp (((m + 1 : ℕ) : ℝ) * P) := by
    let E := Real.exp (((m + 1 : ℕ) : ℝ) * P); have hE_pos : 0 < E := Real.exp_pos _
    have hdisj :
        ((Finset.univ : Finset (Fin (m + 1) → ι)) : Set (Fin (m + 1) → ι)).PairwiseDisjoint
          (oneSidedCylinder (FullRel ι)) := fun w₁ _ w₂ _ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (funext fun j ↦
        ((mem_oneSidedCylinder_iff.mp hx₁) j).symm.trans ((mem_oneSidedCylinder_iff.mp hx₂) j))
    have hsum1 : ∑ w : Fin (m + 1) → ι, ν.real (oneSidedCylinder (FullRel ι) w) = 1 := by
      rw [← measureReal_biUnion_finset hdisj
        (fun w _ ↦ measurableSet_oneSidedCylinder (FullRel ι) w),
        show (⋃ w ∈ (Finset.univ : Finset (Fin (m + 1) → ι)),
            oneSidedCylinder (FullRel ι) w) = Set.univ by
          ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_univ,
            iff_true]; exact ⟨fun j ↦ x.1 j.1, mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl⟩,
        probReal_univ]
    have h1 : E ≤ C * Z m := (by rw [← Finset.mul_sum, hsum1, mul_one] :
      E = ∑ w : Fin (m + 1) → ι, E * ν.real (oneSidedCylinder (FullRel ι) w)).trans_le
        ((Finset.sum_le_sum fun w _ ↦ by
          have hb := (div_le_iff₀ (Real.exp_pos _)).mp
            (hC (m + 1) w (periodicWordPt w) (mem_oneSidedCylinder_periodicWordPt w)).2
          rw [Real.exp_sub, ← mul_div_assoc] at hb; linarith [(le_div_iff₀ hE_pos).mp hb]
            ).trans_eq (Finset.mul_sum _ _ _).symm)
    have h2 : C⁻¹ * Z m ≤ E := (Finset.mul_sum _ _ _).trans_le
      ((Finset.sum_le_sum
        (g := fun w : Fin (m + 1) → ι ↦ E * ν.real (oneSidedCylinder (FullRel ι) w)) fun w _ ↦ by
          have hb := (le_div_iff₀ (Real.exp_pos _)).mp
            (hC (m + 1) w (periodicWordPt w) (mem_oneSidedCylinder_periodicWordPt w)).1
          rw [Real.exp_sub, ← mul_div_assoc] at hb; linarith [(div_le_iff₀ hE_pos).mp hb]
            ).trans_eq (by rw [← Finset.mul_sum, hsum1, mul_one]))
    have hlo_Z := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC_pos.le)
    rw [inv_mul_cancel_left₀ hC_pos.ne'] at hlo_Z
    have hhi_Z := mul_le_mul_of_nonneg_left h2 hC_pos.le
    rw [mul_inv_cancel_left₀ hC_pos.ne'] at hhi_Z; exact ⟨hlo_Z, hhi_Z⟩
  have htend_shift (c : ℝ) : Tendsto (fun m : ℕ ↦ c / ((m + 1 : ℕ) : ℝ) + P) atTop (𝓝 P) := by
    simpa [zero_add] using (tendsto_const_nhds (x := c).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (htend_shift (Real.log C⁻¹)) (htend_shift (Real.log C))
    (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
  · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hC_pos) (Real.exp_pos _)) (hZ_bounds m).1
    rw [Real.log_mul (inv_ne_zero hC_pos.ne') (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact (by rw [add_div, mul_div_cancel_left₀ P hm_pos.ne'] :
      Real.log C⁻¹ / ((m + 1 : ℕ) : ℝ) + P = _).trans_le
        (div_le_div_of_nonneg_right hlog hm_pos.le)
  · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hlog := Real.log_le_log (hZ_pos m) (hZ_bounds m).2
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact (div_le_div_of_nonneg_right hlog hm_pos.le).trans_eq
      (by rw [add_div, mul_div_cancel_left₀ P hm_pos.ne'])
end GibbsAndPeriodicPressure

/-! ### 4. Level-1 (Single-Coordinate) Bernoulli Equilibrium Specialization -/

section BernoulliSpecialization
/-- Any single-coordinate observable $x \mapsto g(x_0)$ on a finite-alphabet one-sided shift is
$\theta$-Hölder for every $\theta > 0$. -/
theorem isOneSidedHolder_coordZero {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    {θ : ℝ} (hθ0 : 0 < θ) (g : ι → ℝ) :
    IsOneSidedHolder θ (fun x : OneSidedMarkovSpace T ↦ g (x.1 0)) := by
  have := Fintype.ofFinite ι; let S : ℝ := ∑ a : ι, |g a|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ abs_nonneg (g a)
  have hS (x : OneSidedMarkovSpace T) : |g (x.1 0)| ≤ S :=
    Finset.single_le_sum (fun a _ ↦ abs_nonneg (g a)) (Finset.mem_univ (x.1 0))
  refine (isOneSidedHolder_of_bounds hθ0 hS0 (mul_nonneg zero_le_two hS0) hS fun n x y hxy ↦ ?_).1
  cases n with
  | zero => rw [pow_zero, mul_one]; linarith [abs_sub (g (x.1 0)) (g (y.1 0)), hS x, hS y]
  | succ k =>
    rw [(oneSidedAgreesUpTo_iff.mp hxy) 0 (Nat.succ_pos k), sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hS0) (pow_nonneg hθ0.le (k + 1))

/-- Topological pressure of $x \mapsto g(x_0)$ on `OneSidedMarkovSpace (FullRel ι)` equals
$\log \sum_{a \in \iota} \exp(g(a))$. -/
theorem sftTopologicalPressure_coordZero_fullRel {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) :
    sftTopologicalPressure (FullRel ι) (fun x : OneSidedMarkovSpace (FullRel ι) ↦ g (x.1 0)) =
      Real.log (∑ a : ι, Real.exp (g a)) := by
  set ζ : OneSidedMarkovSpace (FullRel ι) → ℝ := fun x ↦ g (x.1 0); set Z := ∑ a : ι, Real.exp (g a)
  have hiter (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)) :
      (sftTransferOp (FullRel ι) ζ)^[n] (fun _ ↦ 1) x = Z ^ n := by
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      classical
      rw [Function.iterate_succ_apply', sftTransferOp_def]
      have hterm (a : ι) : (if h : FullRel ι a (x.1 0) then Real.exp (ζ (oneSidedMarkovCons a x h))
          * (sftTransferOp (FullRel ι) ζ)^[k] (fun _ ↦ 1) (oneSidedMarkovCons a x h) else 0) =
          Real.exp (g a) * Z ^ k := by
        have htriv : FullRel ι a (x.1 0) := (fullRel_iff _ _).mpr trivial
        rw [dite_eq_left htriv, ih (oneSidedMarkovCons a x htriv)]; simp [ζ]
      simp_rw [hterm, ← Finset.sum_mul, pow_succ']; rfl
  let x₀ : OneSidedMarkovSpace (FullRel ι) := constOneSidedFull (Classical.arbitrary ι)
  refine sftTopologicalPressure_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sftPartitionSum_def, show (Set.range fun x ↦ (sftTransferOp (FullRel ι) ζ)^[n]
      (fun _ ↦ 1) x) = {Z ^ n} by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hr⟩ ↦ hr.symm.trans (hiter n x), fun hr ↦ ⟨x₀, hr ▸ hiter n x₀⟩⟩,
    csSup_singleton, Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (μ : β → Measure α) (E : Set α) : (∑ b ∈ s, μ b) E = ∑ b ∈ s, μ b E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_apply, ih]

section BernoulliMeasures
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]
/-- Single-coordinate Boltzmann probability measure on `ι`. -/
noncomputable def bernoulliCoordMeasure (g : ι → ℝ) : Measure ι :=
  ∑ a : ι, ENNReal.ofReal (Real.exp (g a) / ∑ b : ι, Real.exp (g b)) • Measure.dirac a
lemma bernoulliCoordMeasure_def (g : ι → ℝ) : bernoulliCoordMeasure g =
    ∑ a : ι, ENNReal.ofReal (Real.exp (g a) / ∑ b : ι, Real.exp (g b)) • Measure.dirac a := rfl
@[simp] lemma bernoulliCoordMeasure_singleton [DiscreteMeasurableSpace ι] (g : ι → ℝ) (a : ι) :
    bernoulliCoordMeasure g {a} = ENNReal.ofReal (Real.exp (g a) / ∑ b : ι, Real.exp (g b)) := by
  classical
  rw [bernoulliCoordMeasure_def, finset_sum_measure_apply, Finset.sum_eq_single a]
  · simp
  · intro c _ hca; simp [Ne.symm hca]
  · intro h; exact absurd (Finset.mem_univ a) h
@[simp, grind =] lemma bernoulliCoordMeasure_real_singleton [DiscreteMeasurableSpace ι]
    (g : ι → ℝ) (a : ι) :
    (bernoulliCoordMeasure g).real {a} = Real.exp (g a) / ∑ b : ι, Real.exp (g b) := by
  rw [Measure.real_def, bernoulliCoordMeasure_singleton, ENNReal.toReal_ofReal
    (div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))]
/-- Over a nonempty finite alphabet, `bernoulliCoordMeasure g` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliCoordMeasure [Nonempty ι] (g : ι → ℝ) :
    IsProbabilityMeasure (bernoulliCoordMeasure g) := by
  have hZ : 0 < ∑ b : ι, Real.exp (g b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos (g b)) Finset.univ_nonempty
  refine ⟨?_⟩; rw [bernoulliCoordMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (Real.exp_pos (g a)).le hZ.le,
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- One-sided Bernoulli product probability measure on `OneSidedMarkovSpace (FullRel ι)`. -/
noncomputable def bernoulliFullMeasure (g : ι → ℝ) : Measure (OneSidedMarkovSpace (FullRel ι)) :=
  (Measure.infinitePi fun _ : ℕ ↦ bernoulliCoordMeasure g).map (fullMarkovMeasurableEquiv ι)
lemma bernoulliFullMeasure_def (g : ι → ℝ) : bernoulliFullMeasure g =
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliCoordMeasure g).map (fullMarkovMeasurableEquiv ι) :=
  rfl
/-- Over a nonempty finite alphabet, `bernoulliFullMeasure g` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliFullMeasure [Nonempty ι] (g : ι → ℝ) :
    IsProbabilityMeasure (bernoulliFullMeasure g) :=
  ⟨by rw [bernoulliFullMeasure_def,
    Measure.map_apply (fullMarkovMeasurableEquiv ι).measurable .univ,
    Set.preimage_univ, measure_univ]⟩
/-- `bernoulliFullMeasure g` is shift-invariant on `OneSidedMarkovSpace (FullRel ι)`. -/
theorem measurePreserving_bernoulliFullMeasure [Nonempty ι] (g : ι → ℝ) :
    MeasurePreserving (oneSidedMarkovShift (FullRel ι))
      (bernoulliFullMeasure g) (bernoulliFullMeasure g) :=
  (⟨(fullMarkovMeasurableEquiv ι).measurable, rfl⟩ : MeasurePreserving _ _ _).of_semiconj
    (measurePreserving_shift_infinitePi (bernoulliCoordMeasure g))
    (fullMarkovMeasurableEquiv_shift ι) (measurable_oneSidedMarkovShift (FullRel ι))

/-- Single-coordinate expectation formula under `bernoulliFullMeasure g`. -/
theorem integral_coordZero_bernoulliFullMeasure [Nonempty ι] [DiscreteMeasurableSpace ι]
    (g f : ι → ℝ) : (∫ x, f (x.1 0) ∂bernoulliFullMeasure g) =
      (∑ a : ι, f a * Real.exp (g a)) / (∑ b : ι, Real.exp (g b)) := by
  have hatom (a : ι) : (bernoulliFullMeasure g).real (oneSidedAtomSet (FullRel ι) a) =
      Real.exp (g a) / ∑ b : ι, Real.exp (g b) := by
    rw [Measure.real_def, bernoulliFullMeasure_def,
      Measure.map_apply (fullMarkovMeasurableEquiv ι).measurable
        (measurableSet_oneSidedAtomSet (FullRel ι) a),
      show fullMarkovMeasurableEquiv ι ⁻¹' oneSidedAtomSet (FullRel ι) a =
        (({0} : Finset ℕ) : Set ℕ).pi (fun _ ↦ {a}) by ext ω; simp [mem_oneSidedAtomSet_iff],
      Measure.infinitePi_pi (fun _ : ℕ ↦ bernoulliCoordMeasure g)
        (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_singleton,
      bernoulliCoordMeasure_singleton, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))]
  have hdecomp : (fun x : OneSidedMarkovSpace (FullRel ι) ↦ f (x.1 0)) =
      fun x ↦ ∑ a : ι, f a * (oneSidedAtomSet (FullRel ι) a).indicator (fun _ ↦ (1 : ℝ)) x := by
    funext x; classical
    rw [Finset.sum_eq_single (x.1 0)]
    · rw [Set.indicator_of_mem (mem_oneSidedAtomSet_iff.mpr rfl), mul_one]
    · intro a _ hne
      rw [Set.indicator_of_notMem (fun hm ↦ hne (mem_oneSidedAtomSet_iff.mp hm).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ (x.1 0)) h
  rw [hdecomp, integral_finsetSum Finset.univ fun a _ ↦ ((integrable_const (1 : ℝ)).indicator
    (measurableSet_oneSidedAtomSet (FullRel ι) a)).const_mul _]
  have hterm (a : ι) : (∫ x, f a * (oneSidedAtomSet (FullRel ι) a).indicator (fun _ ↦ (1 : ℝ)) x
      ∂bernoulliFullMeasure g) = f a * Real.exp (g a) / ∑ b : ι, Real.exp (g b) := by
    rw [integral_const_mul,
      integral_indicator_const _ (measurableSet_oneSidedAtomSet (FullRel ι) a),
      smul_eq_mul, mul_one, hatom a, mul_div_assoc]
  simp_rw [hterm, ← Finset.sum_div]

/-- `bernoulliFullMeasure g` attains the topological pressure of $x \mapsto g(x_0)$. -/
theorem measureFreeEnergy_coordZero_bernoulliFullMeasure [Nonempty ι] [DiscreteMeasurableSpace ι]
    (g : ι → ℝ) :
    measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) (fun x ↦ g (x.1 0))
      (bernoulliFullMeasure g) = sftTopologicalPressure (FullRel ι) (fun x ↦ g (x.1 0)) := by
  set Z : ℝ := ∑ b : ι, Real.exp (g b)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun b _ ↦ Real.exp_pos (g b)) Finset.univ_nonempty
  have hks := (measurePreserving_shift_infinitePi
    (bernoulliCoordMeasure g)).kolmogorovSinaiEntropy_congr_equiv
      (measurePreserving_bernoulliFullMeasure g) ⟨(fullMarkovMeasurableEquiv ι).measurable, rfl⟩
      (fullMarkovMeasurableEquiv_shift ι)
  rw [kolmogorovSinaiEntropy_shift_infinitePi] at hks
  have hks_nn : 0 ≤ ∑ a : ι, Real.negMulLog ((bernoulliCoordMeasure g).real {a}) :=
    Finset.sum_nonneg fun a _ ↦ by
      rw [bernoulliCoordMeasure_real_singleton]
      exact Real.negMulLog_nonneg (div_nonneg (Real.exp_pos _).le hZ_pos.le)
        ((div_le_one hZ_pos).mpr (Finset.single_le_sum (fun b _ ↦ (Real.exp_pos (g b)).le)
          (Finset.mem_univ a)))
  rw [measureFreeEnergy_def, ← hks, ENNReal.toReal_ofReal hks_nn,
    integral_coordZero_bernoulliFullMeasure, sftTopologicalPressure_coordZero_fullRel]
  have hterm (a : ι) : Real.negMulLog ((bernoulliCoordMeasure g).real {a}) =
      -(g a * Real.exp (g a) / Z) + (Real.exp (g a) / Z) * Real.log Z := by
    rw [bernoulliCoordMeasure_real_singleton, Real.negMulLog,
      Real.log_div (Real.exp_pos (g a)).ne' hZ_pos.ne', Real.log_exp]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.sum_div, div_self hZ_pos.ne', one_mul]; linarith

/-- Any equilibrium state of $x \mapsto g(x_0)$ on `OneSidedMarkovSpace (FullRel ι)` equals
`bernoulliFullMeasure g`. -/
theorem eq_bernoulliFullMeasure_of_equilibrium_coordZero [Nonempty ι] [DiscreteMeasurableSpace ι]
    (g : ι → ℝ) {ν : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure ν]
    (hν_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) (fun x ↦ g (x.1 0)) ν =
      sftTopologicalPressure (FullRel ι) (fun x ↦ g (x.1 0))) :
    ν = bernoulliFullMeasure g := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨μ, _, huniq⟩ := existsUnique_oneSided_equilibrium isPrimitive_transitionMatrix_fullRel
    (ρ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (isOneSidedHolder_coordZero (by norm_num) g)
  exact (huniq ν ⟨‹_›, hν_mp, hν_fe⟩).trans
    (huniq (bernoulliFullMeasure g) ⟨inferInstance, measurePreserving_bernoulliFullMeasure g,
      measureFreeEnergy_coordZero_bernoulliFullMeasure g⟩).symm

/-- Single-coordinate integral formula for any equilibrium state of $x \mapsto g(x_0)$. -/
theorem integral_coordZero_of_equilibrium [Nonempty ι] [DiscreteMeasurableSpace ι]
    (g f : ι → ℝ) {ν : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure ν]
    (hν_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) (fun x ↦ g (x.1 0)) ν =
      sftTopologicalPressure (FullRel ι) (fun x ↦ g (x.1 0))) :
    (∫ x, f (x.1 0) ∂ν) =
      (∑ a : ι, f a * Real.exp (g a)) / (∑ b : ι, Real.exp (g b)) := by
  rw [eq_bernoulliFullMeasure_of_equilibrium_coordZero g hν_mp hν_fe]
  exact integral_coordZero_bernoulliFullMeasure g f
end BernoulliMeasures
end BernoulliSpecialization

end Papers.arxiv_2601_05915
