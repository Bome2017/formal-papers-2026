module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20121.Ambiguity
public import Papers.arxiv_2608_20121.Duality
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Ultrafilter
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Strong Duality for Time-Varying Unsafe Regions

This module formalizes (in Lean with standard Lean axioms) strong duality
(`\label{theorem:functional}`, `\label{ex:3}` Case 3) for the measure and functional programs
with a time-dependent unsafe region `K_xt ⊆ [0, T] × X` in
`sn-article.tex`:
- extended-real optimal values (`timeVaryingMeasureOptEReal`, `timeVaryingFunctionalOptEReal`) and
  unconditional weak duality (`timeVaryingMeasureOptEReal_le_timeVaryingFunctionalOptEReal`);
- the normed predual space `TVDualPredual` (`C¹_c × ℝ × ℝ^A × C_b(ℝ × ℝ^n)`), the primal cone
  `IsTVPrimalCone` (`μ_a + μ_z = μ_T`), the weak-star embedding `tvPrimalEmbed`, and weak-star
  closedness (`isClosed_tvPrimalImageSet`, `isClosed_tvPrimalImageCone`) via Prokhorov
  compactness;
- strong duality via Hahn–Banach separation
  (`timeVaryingMeasureOptEReal_eq_timeVaryingFunctionalOptEReal`,
  `timeVaryingMeasureOpt_eq_timeVaryingFunctionalOpt`).

## Main declarations

- `Papers.arxiv_2608_20121.TVDualPredual`, `Papers.arxiv_2608_20121.IsTVPrimalCone`,
  `Papers.arxiv_2608_20121.tvPrimalEmbed`, `Papers.arxiv_2608_20121.tvPrimalImageSet`,
  `Papers.arxiv_2608_20121.isClosed_tvPrimalImageSet`: weak-star closed primal cone.
- `Papers.arxiv_2608_20121.timeVaryingMeasureOptEReal_eq_timeVaryingFunctionalOptEReal`,
  `Papers.arxiv_2608_20121.timeVaryingMeasureOpt_eq_timeVaryingFunctionalOpt`: strong duality.

## Source correspondence

- `sn-article.tex`: `\label{ex:3}` Case 3, `\label{sec:appendix_A}`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Extended-Real Optimal Values and Weak Duality -/

/-- `EReal`-valued supremum of the time-varying measure program (`⊥` when infeasible). -/
def timeVaryingMeasureOptEReal {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) '' timeVaryingMeasureSet T X X₀ K_xt f A b)

/-- Defining equality for `timeVaryingMeasureOptEReal`. -/
theorem timeVaryingMeasureOptEReal_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOptEReal T X X₀ K_xt f A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) '' timeVaryingMeasureSet T X X₀ K_xt f A b) := by rfl

/-- The `EReal`-valued optimum of the time-varying measure program is at most `1`. -/
theorem timeVaryingMeasureOptEReal_le_one {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOptEReal T X X₀ K_xt f A b ≤ 1 := by
  rw [timeVaryingMeasureOptEReal_def]; refine sSup_le ?_; rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (timeVaryingMeasureSet_subset_Icc T X X₀ K_xt f A b hp).2

/-- When feasible, `timeVaryingMeasureOptEReal` equals `(timeVaryingMeasureOpt : EReal)`. -/
theorem timeVaryingMeasureOptEReal_eq_coe {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    timeVaryingMeasureOptEReal T X X₀ K_xt f A b =
      (timeVaryingMeasureOpt T X X₀ K_xt f A b : EReal) := by
  rw [timeVaryingMeasureOptEReal_def, timeVaryingMeasureOpt_def]; refine le_antisymm ?_ ?_
  · refine sSup_le ?_; rintro _ ⟨p, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (le_csSup (timeVaryingMeasureSet_bddAbove T X X₀ K_xt f A b) hp)
  · obtain ⟨p₀, hp₀⟩ := hne
    have hbot : sSup ((fun p : ℝ ↦ (p : EReal)) ''
        timeVaryingMeasureSet T X X₀ K_xt f A b) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot p₀) (le_sSup ⟨p₀, hp₀, rfl⟩)
    have htop : sSup ((fun p : ℝ ↦ (p : EReal)) ''
        timeVaryingMeasureSet T X X₀ K_xt f A b) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 1)
        (timeVaryingMeasureOptEReal_le_one T X X₀ K_xt f A b)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine csSup_le ⟨p₀, hp₀⟩ fun p hp ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]; exact le_sSup ⟨p, hp, rfl⟩

/-- `EReal`-valued infimum of the time-varying functional program (`⊥` when unbounded below). -/
def timeVaryingFunctionalOptEReal {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : EReal :=
  sInf ((fun c : ℝ ↦ (c : EReal)) '' timeVaryingFunctionalSet T X X₀ K_xt f A b)

/-- Defining equality for `timeVaryingFunctionalOptEReal`. -/
theorem timeVaryingFunctionalOptEReal_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingFunctionalOptEReal T X X₀ K_xt f A b =
      sInf ((fun c : ℝ ↦ (c : EReal)) '' timeVaryingFunctionalSet T X X₀ K_xt f A b) := by rfl

/-- The constant function `1` with `(γ, ν) = (0, -1)` gives objective `1`. -/
theorem one_mem_timeVaryingFunctionalSet {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    (1 : ℝ) ∈ timeVaryingFunctionalSet T X X₀ K_xt f A b :=
  (mem_timeVaryingFunctionalSet_iff).mpr ⟨fun _ ↦ 1, 0, -1,
    (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A _ 0 (-1)).mpr
      ⟨contDiff_const, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, by simp⟩

/-- The `EReal`-valued infimum of the time-varying functional program is at most `1`. -/
theorem timeVaryingFunctionalOptEReal_le_one {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingFunctionalOptEReal T X X₀ K_xt f A b ≤ 1 := by
  rw [timeVaryingFunctionalOptEReal_def]
  exact sInf_le ⟨1, one_mem_timeVaryingFunctionalSet T X X₀ K_xt f A b, rfl⟩

/-- When the time-varying measure program is feasible, `timeVaryingFunctionalSet` is bounded
below. -/
theorem timeVaryingFunctionalSet_bddBelow_of_measure {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    BddBelow (timeVaryingFunctionalSet T X X₀ K_xt f A b) := by
  obtain ⟨_, hp⟩ := hne
  obtain ⟨μ₀, μ, μ_T, μ_a, hmeas, rfl⟩ := (mem_timeVaryingMeasureSet_iff).mp hp
  refine ⟨μ_a.real Set.univ, fun c hc ↦ ?_⟩
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := (mem_timeVaryingFunctionalSet_iff).mp hc
  exact timeVaryingMeasure_le_timeVaryingFunctional hX hX₀X hf hmeas hfunc

/-- When feasible, `timeVaryingFunctionalOptEReal` equals `(timeVaryingFunctionalOpt : EReal)`. -/
theorem timeVaryingFunctionalOptEReal_eq_coe {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    timeVaryingFunctionalOptEReal T X X₀ K_xt f A b =
      (timeVaryingFunctionalOpt T X X₀ K_xt f A b : EReal) := by
  have hbdd := timeVaryingFunctionalSet_bddBelow_of_measure hX hX₀X hf hne
  rw [timeVaryingFunctionalOptEReal_def, timeVaryingFunctionalOpt_def]; refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := hbdd
    have hbot : sInf ((fun c : ℝ ↦ (c : EReal)) '' timeVaryingFunctionalSet T X X₀ K_xt f A b) ≠
        ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot m)
      (le_sInf fun _ ⟨c, hc, hce⟩ ↦ hce ▸ EReal.coe_le_coe_iff.mpr (hm hc))
    have htop : sInf ((fun c : ℝ ↦ (c : EReal)) '' timeVaryingFunctionalSet T X X₀ K_xt f A b) ≠
        ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 1)
      (timeVaryingFunctionalOptEReal_le_one T X X₀ K_xt f A b)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine le_csInf (timeVaryingFunctionalSet_nonempty T X X₀ K_xt f A b) fun c hc ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]; exact sInf_le ⟨c, hc, rfl⟩
  · exact le_sInf fun _ ⟨c, hc, hce⟩ ↦ hce ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd hc)

/-- Unconditional weak duality in `EReal` for time-varying unsafe regions (`P* ≤ D*`). -/
theorem timeVaryingMeasureOptEReal_le_timeVaryingFunctionalOptEReal {n : ℕ} {T : ℝ}
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOptEReal T X X₀ K_xt f A b ≤
      timeVaryingFunctionalOptEReal T X X₀ K_xt f A b := by
  rw [timeVaryingMeasureOptEReal_def, timeVaryingFunctionalOptEReal_def]
  refine sSup_le ?_; rintro _ ⟨p, hp, rfl⟩
  obtain ⟨μ₀, μ, μ_T, μ_a, hmeas, rfl⟩ := (mem_timeVaryingMeasureSet_iff).mp hp
  refine le_sInf ?_; rintro _ ⟨c, hc, rfl⟩
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := (mem_timeVaryingFunctionalSet_iff).mp hc
  exact EReal.coe_le_coe_iff.mpr
    (timeVaryingMeasure_le_timeVaryingFunctional hX hX₀X hf hmeas hfunc)

/-! ### 2. Predual Space and Primal Embedding -/

/-- Normed predual Banach space `C¹_c × ℝ × ℝ^A × C_b(ℝ × ℝ^n)` whose weak dual hosts the
time-varying primal linear program with constraint `μ_a ≤ μ_T`. -/
@[ext] structure TVDualPredual (n : ℕ) (A : Finset (Fin n →₀ ℕ)) (R : ℝ) where
  /-- Function and Fréchet-derivative bounded continuous pair. -/
  jet : Z_amb n
  /-- Compact-support `C^1` and derivative consistency membership. -/
  mem : jet ∈ C1CompactSubmodule n R
  /-- Lagrange multiplier for probability mass normalization. -/
  ν : ℝ
  /-- Lagrange multipliers for initial moment constraints. -/
  γ : A → ℝ
  /-- Space-time continuous bounded test function for the domination constraint `μ_a ≤ μ_T`. -/
  g : (ℝ × StateSpace n) →ᵇ ℝ

namespace TVDualPredual

variable {n : ℕ} {A : Finset (Fin n →₀ ℕ)} {R : ℝ}

/-- Underlying `ℝ × StateSpace n → ℝ` test function of a `TVDualPredual` element. -/
def val (e : TVDualPredual n A R) : ℝ × StateSpace n → ℝ := e.jet.1
/-- Defining equality for `TVDualPredual.val`. -/
theorem val_def (e : TVDualPredual n A R) : e.val = (e.jet.1 : ℝ × StateSpace n → ℝ) := by rfl
/-- Pointwise evaluation formula for `TVDualPredual.val`. -/
@[simp, grind =] theorem val_apply (e : TVDualPredual n A R) (z : ℝ × StateSpace n) :
    e.val z = e.jet.1 z := by rfl

/-- Construct a `TVDualPredual` element from a `C1CompactSubmodule` element. -/
def ofC1 (p : C1CompactSubmodule n R) (ν : ℝ) (γ : A → ℝ) (g : (ℝ × StateSpace n) →ᵇ ℝ) :
    TVDualPredual n A R := ⟨p.1, p.2, ν, γ, g⟩
/-- Defining equality for `TVDualPredual.ofC1`. -/
theorem ofC1_def (p : C1CompactSubmodule n R) (ν : ℝ) (γ : A → ℝ)
    (g : (ℝ × StateSpace n) →ᵇ ℝ) : ofC1 p ν γ g = ⟨p.1, p.2, ν, γ, g⟩ := by rfl
@[simp, grind =] theorem ofC1_jet (p : C1CompactSubmodule n R) (ν : ℝ) (γ : A → ℝ)
    (g : (ℝ × StateSpace n) →ᵇ ℝ) : (ofC1 p ν γ g).jet = p.1 := by rfl
@[simp, grind =] theorem ofC1_ν (p : C1CompactSubmodule n R) (ν : ℝ) (γ : A → ℝ)
    (g : (ℝ × StateSpace n) →ᵇ ℝ) : (ofC1 p ν γ g).ν = ν := by rfl
@[simp, grind =] theorem ofC1_γ (p : C1CompactSubmodule n R) (ν : ℝ) (γ : A → ℝ)
    (g : (ℝ × StateSpace n) →ᵇ ℝ) : (ofC1 p ν γ g).γ = γ := by rfl
@[simp, grind =] theorem ofC1_g (p : C1CompactSubmodule n R) (ν : ℝ) (γ : A → ℝ)
    (g : (ℝ × StateSpace n) →ᵇ ℝ) : (ofC1 p ν γ g).g = g := by rfl

/-- Underlying raw product embedding of `TVDualPredual`. -/
@[expose] def raw (x : TVDualPredual n A R) :
    Z_amb n × ℝ × (A → ℝ) × ((ℝ × StateSpace n) →ᵇ ℝ) := (x.jet, x.ν, x.γ, x.g)
/-- Defining equality for `TVDualPredual.raw`. -/
theorem raw_def (x : TVDualPredual n A R) : x.raw = (x.jet, x.ν, x.γ, x.g) := by rfl
/-- Injectivity of `TVDualPredual.raw`. -/
theorem raw_inj : Function.Injective (raw (n := n) (A := A) (R := R)) := by
  intro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
  simp only [raw, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

instance : Zero (TVDualPredual n A R) := ⟨⟨0, (C1CompactSubmodule n R).zero_mem, 0, 0, 0⟩⟩
instance : Add (TVDualPredual n A R) := ⟨fun x y ↦
  ⟨x.jet + y.jet, (C1CompactSubmodule n R).add_mem x.mem y.mem, x.ν + y.ν, x.γ + y.γ, x.g + y.g⟩⟩
instance : Neg (TVDualPredual n A R) := ⟨fun x ↦ ⟨-x.jet, by
  have h : -x.jet = (-1 : ℝ) • x.jet := by ext <;> simp
  rw [h]; exact (C1CompactSubmodule n R).smul_mem (-1 : ℝ) x.mem, -x.ν, -x.γ, -x.g⟩⟩
instance : Sub (TVDualPredual n A R) := ⟨fun x y ↦ ⟨x.jet - y.jet, by
  have h : x.jet - y.jet = x.jet + (-1 : ℝ) • y.jet := by ext <;> simp [sub_eq_add_neg]
  rw [h]; exact (C1CompactSubmodule n R).add_mem x.mem
    ((C1CompactSubmodule n R).smul_mem (-1 : ℝ) y.mem), x.ν - y.ν, x.γ - y.γ, x.g - y.g⟩⟩
instance : SMul ℕ (TVDualPredual n A R) := ⟨fun k x ↦ ⟨k • x.jet, by
  have h : k • x.jet = (k : ℝ) • x.jet := by ext <;> simp
  rw [h]; exact (C1CompactSubmodule n R).smul_mem (k : ℝ) x.mem, k • x.ν, k • x.γ, k • x.g⟩⟩
instance : SMul ℤ (TVDualPredual n A R) := ⟨fun k x ↦ ⟨k • x.jet, by
  have h : k • x.jet = (k : ℝ) • x.jet := by ext <;> simp
  rw [h]; exact (C1CompactSubmodule n R).smul_mem (k : ℝ) x.mem, k • x.ν, k • x.γ, k • x.g⟩⟩
instance : SMul ℝ (TVDualPredual n A R) := ⟨fun c x ↦
  ⟨c • x.jet, (C1CompactSubmodule n R).smul_mem c x.mem, c • x.ν, c • x.γ, c • x.g⟩⟩

instance : AddCommGroup (TVDualPredual n A R) := raw_inj.addCommGroup raw rfl
  (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ (TVDualPredual n A R) := raw_inj.module ℝ
  { toFun := raw, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Linear embedding into the raw product Banach space. -/
@[expose] def toRaw :
    TVDualPredual n A R →ₗ[ℝ] (Z_amb n × ℝ × (A → ℝ) × ((ℝ × StateSpace n) →ᵇ ℝ)) where
  toFun := raw; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Defining equality for `TVDualPredual.toRaw`. -/
theorem toRaw_def : ⇑(toRaw (n := n) (A := A) (R := R)) = raw := by rfl
/-- Evaluation formula for `TVDualPredual.toRaw`. -/
@[simp, grind =] theorem toRaw_apply (x : TVDualPredual n A R) : toRaw x = raw x := by rfl

instance : NormedAddCommGroup (TVDualPredual n A R) :=
  NormedAddCommGroup.induced (TVDualPredual n A R) _ toRaw (fun _ _ h ↦ raw_inj h)
/-- Norm characterization in `TVDualPredual`. -/
theorem norm_eq (x : TVDualPredual n A R) : ‖x‖ = ‖raw x‖ := by rfl
instance : NormedSpace ℝ (TVDualPredual n A R) where
  toModule := inferInstance
  norm_smul_le c x := by rw [norm_eq, norm_eq]; exact norm_smul_le c (raw x)
instance : IsTopologicalAddGroup (TVDualPredual n A R) :=
  @SeminormedAddCommGroup.toIsTopologicalAddGroup (TVDualPredual n A R) _

theorem norm_jet_le (x : TVDualPredual n A R) : ‖x.jet‖ ≤ ‖x‖ := le_max_left _ _
theorem norm_ν_le (x : TVDualPredual n A R) : ‖x.ν‖ ≤ ‖x‖ :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem norm_γ_le (x : TVDualPredual n A R) : ‖x.γ‖ ≤ ‖x‖ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem norm_g_le (x : TVDualPredual n A R) : ‖x.g‖ ≤ ‖x‖ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

@[simp, grind =] theorem zero_jet : (0 : TVDualPredual n A R).jet = 0 := by rfl
@[simp, grind =] theorem zero_ν : (0 : TVDualPredual n A R).ν = 0 := by rfl
@[simp, grind =] theorem zero_γ : (0 : TVDualPredual n A R).γ = 0 := by rfl
@[simp, grind =] theorem zero_g : (0 : TVDualPredual n A R).g = 0 := by rfl
@[simp, grind =] theorem add_jet (x y : TVDualPredual n A R) :
    (x + y).jet = x.jet + y.jet := by rfl
@[simp, grind =] theorem add_ν (x y : TVDualPredual n A R) : (x + y).ν = x.ν + y.ν := by rfl
@[simp, grind =] theorem add_γ (x y : TVDualPredual n A R) : (x + y).γ = x.γ + y.γ := by rfl
@[simp, grind =] theorem add_g (x y : TVDualPredual n A R) : (x + y).g = x.g + y.g := by rfl
@[simp, grind =] theorem smul_jet (c : ℝ) (x : TVDualPredual n A R) :
    (c • x).jet = c • x.jet := by rfl
@[simp, grind =] theorem smul_ν (c : ℝ) (x : TVDualPredual n A R) : (c • x).ν = c * x.ν := by rfl
@[simp, grind =] theorem smul_γ (c : ℝ) (x : TVDualPredual n A R) : (c • x).γ = c • x.γ := by rfl
@[simp, grind =] theorem smul_g (c : ℝ) (x : TVDualPredual n A R) : (c • x).g = c • x.g := by rfl

end TVDualPredual

/-- Cone membership predicate for `(μ₀, μ, μ_T, μ_a, μ_z)` in the time-varying primal LP. -/
def IsTVPrimalCone {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    (μ₀ : Measure (StateSpace n)) (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)) : Prop :=
  SupportedOn X₀ μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
    SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K_xt μ_a ∧ SupportedOn (Icc 0 T ×ˢ X) μ_z

/-- Defining equality for `IsTVPrimalCone`. -/
theorem isTVPrimalCone_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (μ₀ : Measure (StateSpace n))
    (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)) :
    IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z =
      (SupportedOn X₀ μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧ SupportedOn (Icc 0 T ×ˢ X) μ_T ∧
        SupportedOn K_xt μ_a ∧ SupportedOn (Icc 0 T ×ˢ X) μ_z) := by rfl

/-- Characterization of `IsTVPrimalCone`. -/
@[simp, grind =] theorem isTVPrimalCone_iff {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (μ₀ : Measure (StateSpace n))
    (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)) :
    IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z ↔
      SupportedOn X₀ μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧ SupportedOn (Icc 0 T ×ˢ X) μ_T ∧
        SupportedOn K_xt μ_a ∧ SupportedOn (Icc 0 T ×ˢ X) μ_z := by rfl

private lemma isTVPrimalCone_zero {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) : IsTVPrimalCone T X X₀ K_xt 0 0 0 0 0 :=
  ⟨⟨inferInstance, by simp⟩, ⟨inferInstance, by simp⟩, ⟨inferInstance, by simp⟩,
    ⟨inferInstance, by simp⟩, ⟨inferInstance, by simp⟩⟩

private lemma isTVPrimalCone_add {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} {μ₀₁ μ₀₂ : Measure (StateSpace n)}
    {μ₁ μ₂ μT₁ μT₂ μa₁ μa₂ μz₁ μz₂ : Measure (ℝ × StateSpace n)}
    (h₁ : IsTVPrimalCone T X X₀ K_xt μ₀₁ μ₁ μT₁ μa₁ μz₁)
    (h₂ : IsTVPrimalCone T X X₀ K_xt μ₀₂ μ₂ μT₂ μa₂ μz₂) :
    IsTVPrimalCone T X X₀ K_xt (μ₀₁ + μ₀₂) (μ₁ + μ₂) (μT₁ + μT₂) (μa₁ + μa₂) (μz₁ + μz₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1,
    h₁.2.2.2.1.add h₂.2.2.2.1, h₁.2.2.2.2.add h₂.2.2.2.2⟩

private lemma isTVPrimalCone_smul {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (c : ℝ≥0) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)}
    (h : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z) :
    IsTVPrimalCone T X X₀ K_xt (c • μ₀) (c • μ) (c • μ_T) (c • μ_a) (c • μ_z) :=
  ⟨h.1.smul c, h.2.1.smul c, h.2.2.1.smul c, h.2.2.2.1.smul c, h.2.2.2.2.smul c⟩

/-- Raw bilinear pairing evaluating `(μ₀, μ, μ_T, μ_a, μ_z)` against
`e : TVDualPredual n A R`. -/
def tvPrimalPairing {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (μ₀ : Measure (StateSpace n))
    (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)) (e : TVDualPredual n A R) : ℝ :=
  (∫ z, e.val z ∂μ_T - ∫ x, e.val (0, x) ∂μ₀ - ∫ z, lieDeriv f e.val z.1 z.2 ∂μ) +
    e.ν * μ₀.real Set.univ + (∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀) +
    (∫ z, e.g z ∂μ_T - ∫ z, e.g z ∂μ_a - ∫ z, e.g z ∂μ_z)

/-- Defining equality for `tvPrimalPairing`. -/
theorem tvPrimalPairing_def {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (μ₀ : Measure (StateSpace n))
    (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)) :
    tvPrimalPairing (R := R) f A μ₀ μ μ_T μ_a μ_z = fun e ↦
      (∫ z, e.val z ∂μ_T - ∫ x, e.val (0, x) ∂μ₀ - ∫ z, lieDeriv f e.val z.1 z.2 ∂μ) +
        e.ν * μ₀.real Set.univ + (∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀) +
        (∫ z, e.g z ∂μ_T - ∫ z, e.g z ∂μ_a - ∫ z, e.g z ∂μ_z) := by rfl

/-- Evaluation formula for `tvPrimalPairing`. -/
@[simp, grind =] theorem tvPrimalPairing_apply {n : ℕ} {R : ℝ}
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (μ₀ : Measure (StateSpace n)) (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n))
    (e : TVDualPredual n A R) :
    tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e =
      (∫ z, e.val z ∂μ_T - ∫ x, e.val (0, x) ∂μ₀ - ∫ z, lieDeriv f e.val z.1 z.2 ∂μ) +
        e.ν * μ₀.real Set.univ + (∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀) +
        (∫ z, e.g z ∂μ_T - ∫ z, e.g z ∂μ_a - ∫ z, e.g z ∂μ_z) := by rfl

private lemma integrable_tvVal {n : ℕ} {A : Finset (Fin n →₀ ℕ)} {R : ℝ}
    {μ : Measure (ℝ × StateSpace n)} [IsFiniteMeasure μ] (e : TVDualPredual n A R) :
    Integrable e.val μ := e.jet.1.integrable μ

private lemma integrable_tvVal_init {n : ℕ} {A : Finset (Fin n →₀ ℕ)} {R : ℝ}
    {μ₀ : Measure (StateSpace n)} [IsFiniteMeasure μ₀] (e : TVDualPredual n A R) :
    Integrable (fun x ↦ e.val (0, x)) μ₀ :=
  (e.jet.1.compContinuous ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩).integrable μ₀

private lemma integrable_tvLieDeriv {n : ℕ} {R T : ℝ} {X : Set (StateSpace n)} (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {μ : Measure (ℝ × StateSpace n)}
    (hμ : SupportedOn (Icc 0 T ×ˢ X) μ) (e : TVDualPredual n A R) :
    Integrable (fun z ↦ lieDeriv f e.val z.1 z.2) μ := by
  obtain ⟨Uf, hUf_open, hUf_sub, hfUf⟩ := hf
  exact hμ.integrable_of_continuousOn (isCompact_Icc.prod hX)
    ((continuousOn_lieDeriv hUf_open (mem_C1CompactSubmodule_iff.mp e.mem).1.contDiffOn
      Subset.rfl hfUf.continuousOn).mono hUf_sub)

private lemma tv_norm_integral_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {h : E → ℝ} (hh : Integrable h μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖h x‖ ≤ C) :
    ‖∫ x, h x ∂μ‖ ≤ C * μ.real Set.univ :=
  (norm_integral_le_integral_norm h).trans
    ((integral_mono_ae hh.norm (integrable_const C) hC).trans_eq (by simp [mul_comm]))

private lemma tv_norm_integral_bcf_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (b : E →ᵇ ℝ) {r : ℝ} (hbr : ‖b‖ ≤ r) :
    ‖∫ x, b x ∂μ‖ ≤ μ.real Set.univ * r :=
  (tv_norm_integral_le (b.integrable μ)
    (Eventually.of_forall fun x ↦ (b.norm_coe_le_norm x).trans hbr)).trans_eq (mul_comm _ _)

private lemma tvPrimalPairing_add_predual {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)}
    (hc : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z) (e₁ e₂ : TVDualPredual n A R) :
    tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z (e₁ + e₂) =
      tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e₁ + tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e₂ := by
  have h0 := hc.1.1; have hT := hc.2.2.1.1; have ha := hc.2.2.2.1.1; have hz := hc.2.2.2.2.1
  have hlie : ∀ z : ℝ × StateSpace n, lieDeriv f (e₁ + e₂).val z.1 z.2 =
      lieDeriv f e₁.val z.1 z.2 + lieDeriv f e₂.val z.1 z.2 := fun z ↦
    lieDeriv_add f ((mem_C1CompactSubmodule_iff.mp e₁.mem).1.differentiable one_ne_zero z)
      ((mem_C1CompactSubmodule_iff.mp e₂.mem).1.differentiable one_ne_zero z)
  simp only [tvPrimalPairing_apply]
  simp_rw [show ∀ z, (e₁ + e₂).val z = e₁.val z + e₂.val z from fun _ ↦ rfl, hlie,
    show ∀ z, (e₁ + e₂).g z = e₁.g z + e₂.g z from fun _ ↦ rfl]
  rw [integral_add (integrable_tvVal e₁) (integrable_tvVal e₂),
    integral_add (integrable_tvVal_init e₁) (integrable_tvVal_init e₂),
    integral_add (integrable_tvLieDeriv hX hf hc.2.1 e₁) (integrable_tvLieDeriv hX hf hc.2.1 e₂),
    integral_add (e₁.g.integrable μ_T) (e₂.g.integrable μ_T),
    integral_add (e₁.g.integrable μ_a) (e₂.g.integrable μ_a),
    integral_add (e₁.g.integrable μ_z) (e₂.g.integrable μ_z)]
  simp only [TVDualPredual.add_ν, TVDualPredual.add_γ, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]; ring

private lemma tvPrimalPairing_smul_predual {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)} (c : ℝ) (e : TVDualPredual n A R) :
    tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z (c • e) =
      c * tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e := by
  have hv : (c • e).val = fun z ↦ c * e.val z := rfl
  have hl : (fun z : ℝ × StateSpace n ↦ lieDeriv f (c • e).val z.1 z.2) =
      fun z ↦ c * lieDeriv f e.val z.1 z.2 := funext fun z ↦ lieDeriv_smul f c e.val z.1 z.2
  have hg : ∀ z, (c • e).g z = c * e.g z := fun _ ↦ rfl
  simp only [tvPrimalPairing_apply, TVDualPredual.smul_ν, TVDualPredual.smul_γ, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp_rw [hg]
  rw [show ∫ z, (c • e).val z ∂μ_T = c * ∫ z, e.val z ∂μ_T from hv ▸ integral_const_mul c _,
    show ∫ x, (c • e).val (0, x) ∂μ₀ = c * ∫ x, e.val (0, x) ∂μ₀ from hv ▸ integral_const_mul c _,
    show ∫ z, lieDeriv f (c • e).val z.1 z.2 ∂μ = c * ∫ z, lieDeriv f e.val z.1 z.2 ∂μ from
      hl ▸ integral_const_mul c _,
    integral_const_mul c _, integral_const_mul c _, integral_const_mul c _]; ring

/-- Existence of an operator-norm bound on `tvPrimalPairing` for a cone-feasible 5-tuple. -/
theorem exists_bound_tvPrimalPairing {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)}
    (hc : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z) :
    ∃ C : ℝ, ∀ e : TVDualPredual n A R, ‖tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e‖ ≤ C * ‖e‖ := by
  have h0 := hc.1.1; have h := hc.2.1.1; have hT := hc.2.2.1.1
  have ha := hc.2.2.2.1.1; have hz := hc.2.2.2.2.1
  obtain ⟨Cf₀, hCf₀⟩ := (isCompact_Icc.prod hX).exists_bound_of_continuousOn
    (continuousOn_const.prodMk hf.continuousOn :
      ContinuousOn (fun z : ℝ × StateSpace n ↦ ((1 : ℝ), f z.1 z.2)) (Icc 0 T ×ˢ X))
  let Cf := max Cf₀ 0; let Cmom := ∑ α : A, |∫ x, spaceMonomial α.1 x ∂μ₀|
  let C := (μ_T.real Set.univ + μ₀.real Set.univ + Cf * μ.real Set.univ) + μ₀.real Set.univ +
    Cmom + (μ_T.real Set.univ + μ_a.real Set.univ + μ_z.real Set.univ)
  refine ⟨C, fun e ↦ ?_⟩
  have hj1 : ‖e.jet.1‖ ≤ ‖e‖ := (le_max_left _ _).trans e.norm_jet_le
  have hj2 : ‖e.jet.2‖ ≤ ‖e‖ := (le_max_right _ _).trans e.norm_jet_le
  have hT_le : ‖∫ z, e.val z ∂μ_T‖ ≤ μ_T.real Set.univ * ‖e‖ :=
    tv_norm_integral_bcf_le (μ := μ_T) e.jet.1 hj1
  have h0_le : ‖∫ x, e.val (0, x) ∂μ₀‖ ≤ μ₀.real Set.univ * ‖e‖ :=
    (tv_norm_integral_le (integrable_tvVal_init e) (Eventually.of_forall fun x ↦
      (e.jet.1.norm_coe_le_norm (0, x)).trans hj1)).trans_eq (mul_comm _ _)
  have hlie_le : ‖∫ z, lieDeriv f e.val z.1 z.2 ∂μ‖ ≤ (Cf * μ.real Set.univ) * ‖e‖ := by
    have hbd := tv_norm_integral_le (C := Cf * ‖e‖) (integrable_tvLieDeriv hX hf hc.2.1 e) (by
      filter_upwards [ae_iff.mpr hc.2.1.2] with z hzm
      calc ‖lieDeriv f e.val z.1 z.2‖ = ‖e.jet.2 z ((1 : ℝ), f z.1 z.2)‖ := by
              rw [lieDeriv_def, TVDualPredual.val_def,
                (mem_C1CompactSubmodule_iff.mp e.mem).2.2 z]
        _ ≤ ‖e.jet.2 z‖ * ‖((1 : ℝ), f z.1 z.2)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖e‖ * Cf := mul_le_mul ((e.jet.2.norm_coe_le_norm z).trans hj2)
            ((hCf₀ z hzm).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg e)
        _ = Cf * ‖e‖ := mul_comm _ _)
    linarith
  have hγ_sum : ‖∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀‖ ≤ Cmom * ‖e‖ := by
    calc ‖∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀‖
        ≤ ∑ α : A, ‖e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀‖ := norm_sum_le _ _
      _ ≤ ∑ α : A, ‖e‖ * |∫ x, spaceMonomial α.1 x ∂μ₀| := Finset.sum_le_sum fun α _ ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm e.γ α).trans e.norm_γ_le)
            (abs_nonneg _)
      _ = Cmom * ‖e‖ := by rw [← Finset.mul_sum, mul_comm]
  have hν_abs : ‖e.ν * μ₀.real Set.univ‖ ≤ μ₀.real Set.univ * ‖e‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_left e.norm_ν_le measureReal_nonneg
  have htri {a b c : ℝ} : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_sub_le (a - b) c).trans (add_le_add (norm_sub_le a b) le_rfl)
  have hadd4 {a b c d : ℝ} : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ d).trans (add_le_add ((norm_add_le _ c).trans
      (add_le_add (norm_add_le a b) le_rfl)) le_rfl)
  rw [tvPrimalPairing_apply]; dsimp only [C]
  linarith [htri (a := ∫ z, e.val z ∂μ_T) (b := ∫ x, e.val (0, x) ∂μ₀)
    (c := ∫ z, lieDeriv f e.val z.1 z.2 ∂μ),
    htri (a := ∫ z, e.g z ∂μ_T) (b := ∫ z, e.g z ∂μ_a) (c := ∫ z, e.g z ∂μ_z),
    hadd4 (a := ∫ z, e.val z ∂μ_T - ∫ x, e.val (0, x) ∂μ₀ - ∫ z, lieDeriv f e.val z.1 z.2 ∂μ)
      (b := e.ν * μ₀.real Set.univ) (c := ∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀)
      (d := ∫ z, e.g z ∂μ_T - ∫ z, e.g z ∂μ_a - ∫ z, e.g z ∂μ_z),
    hT_le, h0_le, hlie_le, hν_abs, hγ_sum,
    tv_norm_integral_bcf_le (μ := μ_T) e.g e.norm_g_le,
    tv_norm_integral_bcf_le (μ := μ_a) e.g e.norm_g_le,
    tv_norm_integral_bcf_le (μ := μ_z) e.g e.norm_g_le]

/-- Embedding of `(μ₀, μ, μ_T, μ_a, μ_z)` into `WeakDual ℝ (TVDualPredual n A R)`. -/
def tvPrimalEmbed {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)}
    (hc : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z) : WeakDual ℝ (TVDualPredual n A R) :=
  let L : TVDualPredual n A R →ₗ[ℝ] ℝ :=
    { toFun := tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z
      map_add' := fun e₁ e₂ ↦ tvPrimalPairing_add_predual hX hf A hc e₁ e₂
      map_smul' := fun c e ↦ (tvPrimalPairing_smul_predual f A c e).trans (by simp) }
  let hex := exists_bound_tvPrimalPairing (R := R) hX hf A hc
  StrongDual.toWeakDual (L.mkContinuous (Classical.choose hex) (Classical.choose_spec hex))

/-- Defining equality for `tvPrimalEmbed`. -/
theorem tvPrimalEmbed_def {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)}
    (hc : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z) :
    ⇑(tvPrimalEmbed (R := R) hX hf A hc) = tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z := by rfl

/-- Evaluation formula for `tvPrimalEmbed`. -/
@[simp, grind =] theorem tvPrimalEmbed_apply {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)}
    (hc : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z) (e : TVDualPredual n A R) :
    tvPrimalEmbed hX hf A hc e = tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e := by rfl

private def tvBDualPairing {n : ℕ} (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) {R : ℝ}
    (e : TVDualPredual n A R) : ℝ := e.ν + ∑ α : A, e.γ α * b α.1

/-- Target functional `e ↦ e.ν + ∑ α : A, e.γ α * b α.1` in `WeakDual ℝ (TVDualPredual n A R)`. -/
def tvBDual {n : ℕ} (R : ℝ) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    WeakDual ℝ (TVDualPredual n A R) :=
  let L : TVDualPredual n A R →ₗ[ℝ] ℝ :=
    { toFun := tvBDualPairing A b
      map_add' := fun e₁ e₂ ↦ by simp [tvBDualPairing, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c e ↦ by simp [tvBDualPairing, mul_assoc, ← Finset.mul_sum]; ring }
  let C : ℝ := 1 + ∑ α : A, |b α.1|
  StrongDual.toWeakDual (L.mkContinuous C fun e ↦ by
    have hsum : ‖∑ α : A, e.γ α * b α.1‖ ≤ (∑ α : A, |b α.1|) * ‖e‖ := by
      calc ‖∑ α : A, e.γ α * b α.1‖ ≤ ∑ α : A, ‖e.γ α * b α.1‖ := norm_sum_le _ _
        _ ≤ ∑ α : A, ‖e‖ * |b α.1| := Finset.sum_le_sum fun α _ ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm e.γ α).trans e.norm_γ_le)
              (abs_nonneg _)
        _ = (∑ α : A, |b α.1|) * ‖e‖ := by rw [← Finset.mul_sum, mul_comm]
    change ‖e.ν + ∑ α : A, e.γ α * b α.1‖ ≤ C * ‖e‖
    exact (norm_add_le _ _).trans <| (add_le_add e.norm_ν_le hsum).trans_eq (by simp [C]; ring))

/-- Defining equality for `tvBDual`. -/
theorem tvBDual_def {n : ℕ} (R : ℝ) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    ⇑(tvBDual R A b) = fun e : TVDualPredual n A R ↦ e.ν + ∑ α : A, e.γ α * b α.1 := by rfl

/-- Evaluation formula for `tvBDual`. -/
@[simp, grind =] theorem tvBDual_apply {n : ℕ} {R : ℝ} (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) (e : TVDualPredual n A R) :
    tvBDual R A b e = e.ν + ∑ α : A, e.γ α * b α.1 := by rfl

private lemma tvPrimalPairing_add_arg {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) {μ₀₁ μ₀₂ : Measure (StateSpace n)}
    {μ₁ μ₂ μT₁ μT₂ μa₁ μa₂ μz₁ μz₂ : Measure (ℝ × StateSpace n)}
    (h₁ : IsTVPrimalCone T X X₀ K_xt μ₀₁ μ₁ μT₁ μa₁ μz₁)
    (h₂ : IsTVPrimalCone T X X₀ K_xt μ₀₂ μ₂ μT₂ μa₂ μz₂) (e : TVDualPredual n A R) :
    tvPrimalPairing f A (μ₀₁ + μ₀₂) (μ₁ + μ₂) (μT₁ + μT₂) (μa₁ + μa₂) (μz₁ + μz₂) e =
      tvPrimalPairing f A μ₀₁ μ₁ μT₁ μa₁ μz₁ e + tvPrimalPairing f A μ₀₂ μ₂ μT₂ μa₂ μz₂ e := by
  have h01 := h₁.1.1; have h02 := h₂.1.1; have hT1 := h₁.2.2.1.1; have hT2 := h₂.2.2.1.1
  have ha1 := h₁.2.2.2.1.1; have ha2 := h₂.2.2.2.1.1
  have hz1 := h₁.2.2.2.2.1; have hz2 := h₂.2.2.2.2.1
  have hmom : ∀ α : A, ∫ x, spaceMonomial α.1 x ∂(μ₀₁ + μ₀₂) =
      ∫ x, spaceMonomial α.1 x ∂μ₀₁ + ∫ x, spaceMonomial α.1 x ∂μ₀₂ := fun α ↦
    integral_add_measure
      ((h₁.1.mono hX₀X).integrable_of_continuousOn hX (continuous_spaceMonomial α.1).continuousOn)
      ((h₂.1.mono hX₀X).integrable_of_continuousOn hX (continuous_spaceMonomial α.1).continuousOn)
  simp only [tvPrimalPairing_apply]
  rw [integral_add_measure (integrable_tvVal e) (integrable_tvVal e),
    integral_add_measure (integrable_tvVal_init e) (integrable_tvVal_init e),
    integral_add_measure (integrable_tvLieDeriv hX hf h₁.2.1 e)
      (integrable_tvLieDeriv hX hf h₂.2.1 e),
    measureReal_add_apply, integral_add_measure (e.g.integrable μT₁) (e.g.integrable μT₂),
    integral_add_measure (e.g.integrable μa₁) (e.g.integrable μa₂),
    integral_add_measure (e.g.integrable μz₁) (e.g.integrable μz₂)]
  simp_rw [hmom, mul_add, Finset.sum_add_distrib]; ring

private lemma tvPrimalPairing_smul_arg {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (c : ℝ≥0) (μ₀ : Measure (StateSpace n))
    (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)) (e : TVDualPredual n A R) :
    tvPrimalPairing f A (c • μ₀) (c • μ) (c • μ_T) (c • μ_a) (c • μ_z) e =
      (c : ℝ) * tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e := by
  simp only [tvPrimalPairing_apply, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    measureReal_nnreal_smul_apply]
  simp_rw [mul_left_comm (e.γ _) (c : ℝ), ← Finset.mul_sum]; ring

private lemma tv_lieDeriv_zero {n : ℕ} (f : ℝ → StateSpace n → StateSpace n) (t : ℝ)
    (x : StateSpace n) : lieDeriv f (0 : ℝ × StateSpace n → ℝ) t x = 0 := by simp [lieDeriv_def]

private lemma tv_cutoff_ae_nhds {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {s : Set E} (hs : μ sᶜ = 0) {g h : E → ℝ} (hgh : ∀ x ∈ s, g =ᶠ[𝓝 x] h) :
    ∫ x, g x ∂μ = ∫ x, h x ∂μ :=
  integral_congr_ae (by filter_upwards [ae_iff.mpr hs] with x hx using (hgh x hx).eq_of_nhds)

private lemma tvPrimalEmbed_eq_tvBDual_iff {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R) {μ₀ : Measure (StateSpace n)}
    {μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n)}
    (hc : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z) :
    tvPrimalEmbed hX hf A hc = tvBDual R A b ↔
      IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a ∧ μ_a + μ_z = μ_T := by
  have h0 := hc.1.1; have hTf := hc.2.2.1.1; have ha := hc.2.2.2.1.1; have hz := hc.2.2.2.2.1
  constructor
  · intro heq
    have h_eval : ∀ e : TVDualPredual n A R,
        tvPrimalPairing f A μ₀ μ μ_T μ_a μ_z e = e.ν + ∑ α : A, e.γ α * b α.1 := fun e ↦ by
      simpa [tvPrimalEmbed_apply, tvBDual_apply] using DFunLike.congr_fun heq e
    have hμ₀_real : μ₀.real Set.univ = 1 := by
      let e0 : TVDualPredual n A R := ⟨0, (C1CompactSubmodule n R).zero_mem, 1, 0, 0⟩
      have hv : e0.val = 0 := rfl
      simpa [e0, hv, tv_lieDeriv_zero] using h_eval e0
    have hμ₀_univ : μ₀ Set.univ = 1 := by
      rw [← ofReal_measureReal (measure_ne_top μ₀ Set.univ), hμ₀_real, ENNReal.ofReal_one]
    have hμ₀_mom : ∀ α ∈ A, ∫ x, spaceMonomial α x ∂μ₀ = b α := fun α hα ↦ by
      classical
      let eα : TVDualPredual n A R :=
        ⟨0, (C1CompactSubmodule n R).zero_mem, 0, Pi.single ⟨α, hα⟩ 1, 0⟩
      have hv : eα.val = 0 := rfl
      simpa [eα, hv, tv_lieDeriv_zero, Pi.single_apply] using h_eval eα
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
      (isCompact_Icc.prod hX).exists_contDiff_cutoff Metric.isOpen_ball hRball
    have hliouv : IsWeakLiouville T X f μ₀ μ μ_T := by
      rw [isWeakLiouville_iff]; intro v hv
      let pv := cutoffMemC1Compact hχ_cd hχ_cpt (hχ_ts.trans Metric.ball_subset_closedBall) hv
      let ev := TVDualPredual.ofC1 (A := A) pv 0 0 0
      have hnhds : ∀ z ∈ Icc 0 T ×ˢ X, ev.val =ᶠ[𝓝 z] v := fun z hz ↦ by
        filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
        have hy1 : χ y = 1 := interior_subset hy; simp [ev, pv, hy1]
      have hterm := tv_cutoff_ae_nhds hc.2.2.1.2 hnhds
      have hinit : ∫ x, ev.val (0, x) ∂μ₀ = ∫ x, v (0, x) ∂μ₀ := integral_congr_ae (by
        filter_upwards [ae_iff.mpr hc.1.2] with x hx
        exact (hnhds (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds)
      have hocc : ∫ z, lieDeriv f ev.val z.1 z.2 ∂μ = ∫ z, lieDeriv f v z.1 z.2 ∂μ :=
        integral_congr_ae (by
          filter_upwards [ae_iff.mpr hc.2.1.2] with z hzm
          exact lieDeriv_congr_nhds f (hnhds z hzm))
      have hres := h_eval ev; rw [tvPrimalPairing_apply, hterm, hinit, hocc] at hres
      simp only [ev, TVDualPredual.ofC1_ν, TVDualPredual.ofC1_γ, TVDualPredual.ofC1_g,
        FunLike.coe_zero, Pi.zero_apply, integral_zero, zero_mul, Finset.sum_const_zero, add_zero,
        sub_self] at hres; linarith
    have hsum_meas : μ_a + μ_z = μ_T := by
      have h_eq : ∀ g : (ℝ × StateSpace n) →ᵇ ℝ,
          ∫ z, g z ∂(μ_a + μ_z) = ∫ z, g z ∂μ_T := fun g ↦ by
        let eg : TVDualPredual n A R := ⟨0, (C1CompactSubmodule n R).zero_mem, 0, 0, g⟩
        have hv : eg.val = 0 := rfl
        have hres := h_eval eg
        simp only [eg, tvPrimalPairing_apply, hv, tv_lieDeriv_zero, Pi.zero_apply, integral_zero,
          sub_self, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at hres
        rw [integral_add_measure (g.integrable μ_a) (g.integrable μ_z)]; linarith
      exact le_antisymm (measure_le_of_forall_integral_bcf_le fun g _ ↦ (h_eq g).le)
        (measure_le_of_forall_integral_bcf_le fun g _ ↦ (h_eq g).ge)
    exact ⟨(isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ μ μ_T μ_a).mpr
      ⟨(isFeasibleInitMeasure_iff X₀ A b μ₀).mpr ⟨hc.1, hμ₀_univ, hμ₀_mom⟩,
        hc.2.1, hc.2.2.1, hc.2.2.2.1, hliouv, hsum_meas ▸ Measure.le_add_right le_rfl⟩, hsum_meas⟩
  · rintro ⟨hmeas, hsum⟩; refine DFunLike.ext _ _ fun e ↦ ?_
    obtain ⟨hinit, _, _, _, hliouv_fn, _⟩ :=
      (isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ μ μ_T μ_a).mp hmeas
    have hliouv := (isWeakLiouville_iff T X f μ₀ μ μ_T).mp hliouv_fn e.val
      (mem_C1CompactSubmodule_iff.mp e.mem).1
    have hmom := ((isFeasibleInitMeasure_iff X₀ A b μ₀).mp hinit).2.2
    have hg_eq : ∫ z, e.g z ∂μ_T = ∫ z, e.g z ∂μ_a + ∫ z, e.g z ∂μ_z := by
      rw [← hsum, integral_add_measure (e.g.integrable μ_a) (e.g.integrable μ_z)]
    rw [tvPrimalEmbed_apply, tvPrimalPairing_apply, tvBDual_apply, hliouv,
      hinit.measureReal_univ, mul_one, hg_eq,
      Finset.sum_congr rfl fun α _ ↦ by rw [hmom α.1 α.2]]; ring

/-! ### 3. Convexity and Weak-Star Closedness of the Primal Image -/

/-- Image of `IsTVPrimalCone` under `(tvPrimalEmbed, μ_a.real Set.univ)`. -/
def tvPrimalImageSet {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)} (X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    Set (WeakDual ℝ (TVDualPredual n A R) × ℝ) :=
  {d | ∃ (μ₀ : Measure (StateSpace n)) (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n))
      (hcone : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z),
      d = (tvPrimalEmbed hX hf A hcone, μ_a.real Set.univ)}

/-- Defining equality for `tvPrimalImageSet`. -/
theorem tvPrimalImageSet_def {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)} (X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    tvPrimalImageSet R T X₀ K_xt hX hf A =
      {d | ∃ (μ₀ : Measure (StateSpace n)) (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n))
        (hcone : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z),
        d = (tvPrimalEmbed hX hf A hcone, μ_a.real Set.univ)} := by rfl

/-- Membership characterization for `tvPrimalImageSet`. -/
@[simp, grind =] theorem mem_tvPrimalImageSet_iff {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n} {hX : IsCompact X}
    {hf : IsSmoothOn (Icc 0 T ×ˢ X) f} {A : Finset (Fin n →₀ ℕ)}
    {d : WeakDual ℝ (TVDualPredual n A R) × ℝ} :
    d ∈ tvPrimalImageSet R T X₀ K_xt hX hf A ↔
      ∃ (μ₀ : Measure (StateSpace n)) (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n))
        (hcone : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z),
        d = (tvPrimalEmbed hX hf A hcone, μ_a.real Set.univ) := by rfl

/-- Projection of `tvPrimalImageSet` onto `WeakDual ℝ (TVDualPredual n A R)`. -/
def tvPrimalImageCone {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)} (X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    Set (WeakDual ℝ (TVDualPredual n A R)) := Prod.fst '' tvPrimalImageSet R T X₀ K_xt hX hf A

/-- Defining equality for `tvPrimalImageCone`. -/
theorem tvPrimalImageCone_def {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)} (X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    tvPrimalImageCone R T X₀ K_xt hX hf A =
      Prod.fst '' tvPrimalImageSet R T X₀ K_xt hX hf A := by rfl

/-- Membership characterization for `tvPrimalImageCone`. -/
@[simp, grind =] theorem mem_tvPrimalImageCone_iff {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n} {hX : IsCompact X}
    {hf : IsSmoothOn (Icc 0 T ×ˢ X) f} {A : Finset (Fin n →₀ ℕ)}
    {φ : WeakDual ℝ (TVDualPredual n A R)} :
    φ ∈ tvPrimalImageCone R T X₀ K_xt hX hf A ↔
      ∃ d ∈ tvPrimalImageSet R T X₀ K_xt hX hf A, d.1 = φ := by rfl

private lemma zero_mem_tvPrimalImageSet {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    (0 : WeakDual ℝ (TVDualPredual n A R) × ℝ) ∈ tvPrimalImageSet R T X₀ K_xt hX hf A :=
  (mem_tvPrimalImageSet_iff).mpr ⟨0, 0, 0, 0, 0, isTVPrimalCone_zero T X X₀ K_xt, Prod.ext
    (DFunLike.ext _ _ fun _ ↦ by rw [tvPrimalEmbed_apply]; simp; rfl) (by simp)⟩

private lemma smul_mem_tvPrimalImageSet {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) {t : ℝ} (ht : 0 ≤ t)
    {d : WeakDual ℝ (TVDualPredual n A R) × ℝ} (hd : d ∈ tvPrimalImageSet R T X₀ K_xt hX hf A) :
    t • d ∈ tvPrimalImageSet R T X₀ K_xt hX hf A := by
  obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, rfl⟩ := (mem_tvPrimalImageSet_iff).mp hd
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  exact (mem_tvPrimalImageSet_iff).mpr ⟨t₀ • μ₀, t₀ • μ, t₀ • μ_T, t₀ • μ_a, t₀ • μ_z,
    isTVPrimalCone_smul t₀ hcone, Prod.ext (DFunLike.ext _ _ fun e ↦ by
      change t * tvPrimalEmbed hX hf A hcone e = _
      rw [tvPrimalEmbed_apply, tvPrimalEmbed_apply]
      exact (tvPrimalPairing_smul_arg f A t₀ μ₀ μ μ_T μ_a μ_z e).symm)
      (by change t * μ_a.real Set.univ = (t₀ • μ_a).real Set.univ
          rw [measureReal_nnreal_smul_apply]; rfl)⟩

private lemma convex_tvPrimalImageSet {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    Convex ℝ (tvPrimalImageSet R T X₀ K_xt hX hf A) := by
  rw [convex_iff_forall_pos]; intro d₁ hd₁ d₂ hd₂ a b ha hb _
  obtain ⟨μ₀₁, μ₁, μT₁, μa₁, μz₁, h₁, rfl⟩ := (mem_tvPrimalImageSet_iff).mp hd₁
  obtain ⟨μ₀₂, μ₂, μT₂, μa₂, μz₂, h₂, rfl⟩ := (mem_tvPrimalImageSet_iff).mp hd₂
  let a₀ : ℝ≥0 := ⟨a, ha.le⟩; let b₀ : ℝ≥0 := ⟨b, hb.le⟩
  have hfa₁ := (isTVPrimalCone_smul a₀ h₁).2.2.2.1.1
  have hfa₂ := (isTVPrimalCone_smul b₀ h₂).2.2.2.1.1
  refine (mem_tvPrimalImageSet_iff).mpr ⟨a₀ • μ₀₁ + b₀ • μ₀₂, a₀ • μ₁ + b₀ • μ₂,
    a₀ • μT₁ + b₀ • μT₂, a₀ • μa₁ + b₀ • μa₂, a₀ • μz₁ + b₀ • μz₂,
    isTVPrimalCone_add (isTVPrimalCone_smul a₀ h₁) (isTVPrimalCone_smul b₀ h₂),
    Prod.ext (DFunLike.ext _ _ fun e ↦ ?_) ?_⟩
  · change a * tvPrimalEmbed hX hf A h₁ e + b * tvPrimalEmbed hX hf A h₂ e = _
    rw [tvPrimalEmbed_apply, tvPrimalEmbed_apply, tvPrimalEmbed_apply,
      tvPrimalPairing_add_arg hX hX₀X hf A
        (isTVPrimalCone_smul a₀ h₁) (isTVPrimalCone_smul b₀ h₂),
      tvPrimalPairing_smul_arg, tvPrimalPairing_smul_arg]; rfl
  · change a * μa₁.real Set.univ + b * μa₂.real Set.univ = _
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]; rfl

private lemma tv_tendsto_integral_of_continuousOn {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Filter ι}
    {μs : ι → FiniteMeasure E} {μ : FiniteMeasure E} (hlim : Tendsto μs L (𝓝 μ)) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hμs : ∀ᶠ i in L, (μs i : Measure E) Kᶜ = 0) (hμ : (μ : Measure E) Kᶜ = 0)
    {g : E → ℝ} (hg : ContinuousOn g U) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure E)) L (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_ts⟩ := hK.exists_contDiff_cutoff hU hKU
  let gtilde : E → ℝ := fun x ↦ χ x * g x
  have hgtilde_cont : Continuous gtilde := by
    rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ U
    · exact hχ_smooth.continuous.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
    · have h0 : gtilde =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hχ_ts h)] with y hy
        simp [gtilde, hy]
      exact continuousAt_const.congr_of_eventuallyEq h0
  obtain ⟨C, hC⟩ := (hχ_cpt.mul_right).exists_bound_of_continuous hgtilde_cont
  let b := BoundedContinuousFunction.ofNormedAddCommGroup gtilde hgtilde_cont C hC
  have hb_eq : ∀ x ∈ K, b x = g x := fun x hx ↦ by
    have hx1 : χ x = 1 := interior_subset (hχ_one hx); simp [b, gtilde, hx1]
  have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) b
  rw [integral_congr_ae (by filter_upwards [ae_iff.mpr hμ] with x hx; exact hb_eq x hx)] at ht
  refine ht.congr' ?_; filter_upwards [hμs] with i hi
  exact integral_congr_ae (by filter_upwards [ae_iff.mpr hi] with x hx; exact hb_eq x hx)

private lemma tv_mk_fm_limit {E ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {U : Ultrafilter ι} {K : Set E} (hK : IsCompact K) (C : ℝ)
    {μs : ι → Measure E} (hsupp : ∀ᶠ i in U, μs i Kᶜ = 0)
    (hbd : ∀ᶠ i in U, (μs i).real Set.univ ≤ C) (μf : ι → FiniteMeasure E)
    (hf : ∀ᶠ i in U, (μf i : Measure E) = μs i) :
    ∃ μ : FiniteMeasure E, (μ : Measure E) Kᶜ = 0 ∧ Tendsto μf U (𝓝 μ) :=
  TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero hK (by
    filter_upwards [hsupp, hbd, hf] with i hs hb hEq; rw [hEq]; exact ⟨hs, hb⟩)

private lemma exists_tvPrimalCone_of_tendsto {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X) (hX₀ : IsCompact X₀)
    (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R) {ι : Type*} {U : Ultrafilter ι}
    {μ₀s : ι → Measure (StateSpace n)} {μs μTs μas μzs : ι → Measure (ℝ × StateSpace n)}
    (hc_ev : ∀ᶠ i in U, IsTVPrimalCone T X X₀ K_xt (μ₀s i) (μs i) (μTs i) (μas i) (μzs i))
    {ℓ : WeakDual ℝ (TVDualPredual n A R)} (hlim : ∀ e : TVDualPredual n A R, Tendsto
      (fun i ↦ tvPrimalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e) U (𝓝 (ℓ e))) :
    ∃ (μ₀ : Measure (StateSpace n)) (μ μ_T μ_a μ_z : Measure (ℝ × StateSpace n))
      (hcone : IsTVPrimalCone T X X₀ K_xt μ₀ μ μ_T μ_a μ_z),
      tvPrimalEmbed hX hf A hcone = ℓ ∧
        Tendsto (fun i ↦ (μas i).real Set.univ) U (𝓝 (μ_a.real Set.univ)) := by
  classical
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
    (isCompact_Icc.prod hX).exists_contDiff_cutoff Metric.isOpen_ball hRball
  have hχ_ball := hχ_ts.trans Metric.ball_subset_closedBall
  let p_one := cutoffMemC1Compact hχ_cd hχ_cpt hχ_ball (v := fun _ ↦ (1 : ℝ)) contDiff_const
  let p_Tsubt := cutoffMemC1Compact hχ_cd hχ_cpt hχ_ball (v := fun w ↦ T - w.1)
    (contDiff_const.sub contDiff_fst)
  let e₁ : TVDualPredual n A R := ⟨0, (C1CompactSubmodule n R).zero_mem, 1, 0, 0⟩
  let e₂ := TVDualPredual.ofC1 (A := A) p_one 0 0 0
  let e₃ := TVDualPredual.ofC1 (A := A) p_Tsubt 0 0 0
  let e₄ : TVDualPredual n A R := ⟨0, (C1CompactSubmodule n R).zero_mem, 0, 0,
    BoundedContinuousFunction.const (ℝ × StateSpace n) 1⟩
  have hnhds_one : ∀ z ∈ Icc 0 T ×ˢ X, e₂.val =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) := fun z hz ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
    have hy1 : χ y = 1 := interior_subset hy; simp [e₂, p_one, hy1]
  have hnhds_Tsubt : ∀ z ∈ Icc 0 T ×ˢ X, e₃.val =ᶠ[𝓝 z] (fun w ↦ T - w.1) := fun z hz ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
    have hy1 : χ y = 1 := interior_subset hy; simp [e₃, p_Tsubt, hy1]
  have hlie_Tsubt : ∀ z : ℝ × StateSpace n,
      lieDeriv f (fun w : ℝ × StateSpace n ↦ T - w.1) z.1 z.2 = -1 := fun ⟨t, x⟩ ↦ by
    have hfd : HasFDerivAt (fun w : ℝ × StateSpace n ↦ T - w.1)
        (0 - ContinuousLinearMap.fst ℝ ℝ (StateSpace n)) (t, x) :=
      (hasFDerivAt_const T (t, x)).sub (ContinuousLinearMap.fst ℝ ℝ (StateSpace n)).hasFDerivAt
    simp [lieDeriv_def, hfd.fderiv]
  have he₁_ev : ∀ᶠ i in U, tvPrimalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₁ =
      (μ₀s i).real Set.univ := hc_ev.mono fun _ _ ↦ by
    have hv1 : e₁.val = 0 := rfl; simp [e₁, hv1, tv_lieDeriv_zero]
  have he₂_ev : ∀ᶠ i in U, tvPrimalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₂ =
      (μTs i).real Set.univ - (μ₀s i).real Set.univ := by
    filter_upwards [hc_ev] with i hi; have := hi.1.1; have := hi.2.2.1.1
    have hT_eq : ∫ z, e₂.val z ∂(μTs i) = (μTs i).real Set.univ := by
      rw [tv_cutoff_ae_nhds hi.2.2.1.2 hnhds_one]; simp
    have h0_eq : ∫ x, e₂.val (0, x) ∂(μ₀s i) = (μ₀s i).real Set.univ := by
      rw [integral_congr_ae (by
        filter_upwards [ae_iff.mpr hi.1.2] with x hx
        exact (hnhds_one (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds)]
      simp
    have hlie_eq : ∫ z, lieDeriv f e₂.val z.1 z.2 ∂(μs i) = 0 :=
      (integral_congr_ae (by
        filter_upwards [ae_iff.mpr hi.2.1.2] with z hz
        exact (lieDeriv_congr_nhds f (hnhds_one z hz)).trans (lieDeriv_const f 1 z.1 z.2))).trans
        (integral_zero _ _)
    rw [tvPrimalPairing_apply, hT_eq, h0_eq, hlie_eq]; simp [e₂]
  have he₃_ev : ∀ᶠ i in U, (μs i).real Set.univ ≤
      tvPrimalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₃ +
        T * (μ₀s i).real Set.univ := by
    filter_upwards [hc_ev] with i hi; have := hi.1.1; have := hi.2.2.1.1
    have hT_nn : 0 ≤ ∫ z, e₃.val z ∂(μTs i) := by
      rw [tv_cutoff_ae_nhds hi.2.2.1.2 hnhds_Tsubt]
      exact integral_nonneg_of_ae (by
        filter_upwards [ae_iff.mpr hi.2.2.1.2] with z hz; exact sub_nonneg.mpr hz.1.2)
    have h0_eq : ∫ x, e₃.val (0, x) ∂(μ₀s i) = T * (μ₀s i).real Set.univ := by
      rw [integral_congr_ae (by
        filter_upwards [ae_iff.mpr hi.1.2] with x hx
        simpa using (hnhds_Tsubt (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds)]; simp [mul_comm]
    have hlie_eq : ∫ z, lieDeriv f e₃.val z.1 z.2 ∂(μs i) = -(μs i).real Set.univ := by
      rw [integral_congr_ae (by
        filter_upwards [ae_iff.mpr hi.2.1.2] with z hz
        exact (lieDeriv_congr_nhds f (hnhds_Tsubt z hz)).trans (hlie_Tsubt z))]; simp
    rw [tvPrimalPairing_apply, h0_eq, hlie_eq]; simp only [e₃, TVDualPredual.ofC1_ν,
      TVDualPredual.ofC1_γ, TVDualPredual.ofC1_g, FunLike.coe_zero, Pi.zero_apply, integral_zero,
      zero_mul, Finset.sum_const_zero, add_zero, sub_zero]; linarith
  have he₄_ev : ∀ᶠ i in U, tvPrimalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₄ =
      (μTs i).real Set.univ - (μas i).real Set.univ - (μzs i).real Set.univ :=
    hc_ev.mono fun _ hi ↦ by
      have := hi.2.2.1.1; have := hi.2.2.2.1.1; have := hi.2.2.2.2.1
      have hv4 : e₄.val = 0 := rfl; simp [e₄, hv4, tv_lieDeriv_zero]
  have hμ₀_bd : ∀ᶠ i in U, (μ₀s i).real Set.univ ≤ ℓ e₁ + 1 :=
    (((hlim e₁).congr' he₁_ev).eventually (gt_mem_nhds (lt_add_one (ℓ e₁)))).mono fun _ h ↦ h.le
  have hμT_bd : ∀ᶠ i in U, (μTs i).real Set.univ ≤ (ℓ e₂ + ℓ e₁) + 1 := by
    have ht := ((hlim e₂).add (hlim e₁)).eventually (gt_mem_nhds (lt_add_one (ℓ e₂ + ℓ e₁)))
    filter_upwards [he₂_ev, he₁_ev, ht] with i h₂ h₁ hlt; linarith
  have hμ_bd : ∀ᶠ i in U, (μs i).real Set.univ ≤ (ℓ e₃ + T * ℓ e₁) + 1 := by
    have ht := ((hlim e₃).add ((tendsto_const_nhds (x := T)).mul (hlim e₁))).eventually
      (gt_mem_nhds (lt_add_one (ℓ e₃ + T * ℓ e₁)))
    filter_upwards [he₃_ev, he₁_ev, ht] with i h₃ h₁ hlt; rw [h₁] at hlt; linarith
  have hμaz_bd : ∀ᶠ i in U, (μas i).real Set.univ + (μzs i).real Set.univ ≤
      (ℓ e₂ + ℓ e₁ - ℓ e₄) + 1 := by
    have ht := (((hlim e₂).add (hlim e₁)).sub (hlim e₄)).eventually
      (gt_mem_nhds (lt_add_one (ℓ e₂ + ℓ e₁ - ℓ e₄)))
    filter_upwards [he₂_ev, he₁_ev, he₄_ev, ht] with i h₂ h₁ h₄ hlt; linarith
  let toFM {E : Type} [MeasurableSpace E] (μ : Measure E) : FiniteMeasure E :=
    if h : IsFiniteMeasure μ then ⟨μ, h⟩ else 0
  let μ₀f := fun i ↦ toFM (μ₀s i); let μf := fun i ↦ toFM (μs i)
  let μTf := fun i ↦ toFM (μTs i); let μaf := fun i ↦ toFM (μas i)
  let μzf := fun i ↦ toFM (μzs i)
  have hf_eq : ∀ᶠ i in U, (μ₀f i : Measure (StateSpace n)) = μ₀s i ∧
      (μf i : Measure (ℝ × StateSpace n)) = μs i ∧ (μTf i : Measure (ℝ × StateSpace n)) = μTs i ∧
      (μaf i : Measure (ℝ × StateSpace n)) = μas i ∧
      (μzf i : Measure (ℝ × StateSpace n)) = μzs i :=
    hc_ev.mono fun _ hi ↦ ⟨by simp [μ₀f, toFM, hi.1.1], by simp [μf, toFM, hi.2.1.1],
      by simp [μTf, toFM, hi.2.2.1.1], by simp [μaf, toFM, hi.2.2.2.1.1],
      by simp [μzf, toFM, hi.2.2.2.2.1]⟩
  obtain ⟨μ₀_lim, hμ₀_c, hμ₀_tend⟩ := tv_mk_fm_limit hX₀ (ℓ e₁ + 1)
    (hc_ev.mono fun _ h ↦ h.1.2) hμ₀_bd μ₀f (hf_eq.mono fun _ h ↦ h.1)
  obtain ⟨μ_lim, hμ_c, hμ_tend⟩ := tv_mk_fm_limit (isCompact_Icc.prod hX) (ℓ e₃ + T * ℓ e₁ + 1)
    (hc_ev.mono fun _ h ↦ h.2.1.2) hμ_bd μf (hf_eq.mono fun _ h ↦ h.2.1)
  obtain ⟨μT_lim, hμT_c, hμT_tend⟩ := tv_mk_fm_limit (isCompact_Icc.prod hX) (ℓ e₂ + ℓ e₁ + 1)
    (hc_ev.mono fun _ h ↦ h.2.2.1.2) hμT_bd μTf (hf_eq.mono fun _ h ↦ h.2.2.1)
  obtain ⟨μa_lim, hμa_c, hμa_tend⟩ := tv_mk_fm_limit hK (ℓ e₂ + ℓ e₁ - ℓ e₄ + 1)
    (hc_ev.mono fun _ h ↦ h.2.2.2.1.2)
    (hμaz_bd.mono fun i h ↦ by linarith [measureReal_nonneg (μ := μzs i) (s := Set.univ)])
    μaf (hf_eq.mono fun _ h ↦ h.2.2.2.1)
  obtain ⟨μz_lim, hμz_c, hμz_tend⟩ := tv_mk_fm_limit (isCompact_Icc.prod hX)
    (ℓ e₂ + ℓ e₁ - ℓ e₄ + 1) (hc_ev.mono fun _ h ↦ h.2.2.2.2.2)
    (hμaz_bd.mono fun i h ↦ by linarith [measureReal_nonneg (μ := μas i) (s := Set.univ)])
    μzf (hf_eq.mono fun _ h ↦ h.2.2.2.2)
  have hcone_lim : IsTVPrimalCone T X X₀ K_xt (μ₀_lim : Measure (StateSpace n))
      (μ_lim : Measure (ℝ × StateSpace n)) (μT_lim : Measure (ℝ × StateSpace n))
      (μa_lim : Measure (ℝ × StateSpace n)) (μz_lim : Measure (ℝ × StateSpace n)) :=
    (isTVPrimalCone_iff T X X₀ K_xt _ _ _ _ _).mpr ⟨⟨μ₀_lim.2, hμ₀_c⟩, ⟨μ_lim.2, hμ_c⟩,
      ⟨μT_lim.2, hμT_c⟩, ⟨μa_lim.2, hμa_c⟩, ⟨μz_lim.2, hμz_c⟩⟩
  refine ⟨μ₀_lim, μ_lim, μT_lim, μa_lim, μz_lim, hcone_lim, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun e ↦ ?_; obtain ⟨Uf, hUf_open, hUf_sub, hfUf⟩ := id hf
    have ht_T := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμT_tend) e.jet.1
    have ht_0 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ₀_tend)
      (e.jet.1.compContinuous ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩)
    have ht_lie := tv_tendsto_integral_of_continuousOn hμ_tend (isCompact_Icc.prod hX) hUf_open
      hUf_sub (by filter_upwards [hc_ev, hf_eq] with i hi hEq; rw [hEq.2.1]; exact hi.2.1.2)
      hμ_c (continuousOn_lieDeriv hUf_open (mem_C1CompactSubmodule_iff.mp e.mem).1.contDiffOn
        Subset.rfl hfUf.continuousOn)
    have ht_mass := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ₀_tend)
      (BoundedContinuousFunction.const (StateSpace n) 1)
    have ht_mom : ∀ α : A, Tendsto (fun i ↦ ∫ x, spaceMonomial α.1 x ∂(μ₀f i : Measure _))
        U (𝓝 (∫ x, spaceMonomial α.1 x ∂(μ₀_lim : Measure _))) := fun α ↦
      tv_tendsto_integral_of_continuousOn hμ₀_tend hX₀ isOpen_univ (subset_univ _)
        (by filter_upwards [hc_ev, hf_eq] with i hi hEq; rw [hEq.1]; exact hi.1.2)
        hμ₀_c (continuous_spaceMonomial α.1).continuousOn
    have hsum :=
      tendsto_finsetSum Finset.univ fun α _ ↦ (tendsto_const_nhds (x := e.γ α)).mul (ht_mom α)
    have hmass' : Tendsto (fun i ↦ e.ν * (μ₀f i : Measure (StateSpace n)).real Set.univ)
        U (𝓝 (e.ν * (μ₀_lim : Measure (StateSpace n)).real Set.univ)) := by
      simpa using (tendsto_const_nhds (x := e.ν)).mul ht_mass
    have ht_all : Tendsto (fun i ↦ tvPrimalPairing f A (μ₀f i) (μf i) (μTf i) (μaf i) (μzf i) e)
        U (𝓝 (tvPrimalPairing f A μ₀_lim μ_lim μT_lim μa_lim μz_lim e)) := by
      have hcomb := (((ht_T.sub ht_0).sub ht_lie).add hmass').add hsum |>.add
        ((((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμT_tend) e.g).sub
          ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμa_tend) e.g)).sub
          ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμz_tend) e.g))
      simpa only [tvPrimalPairing_apply, TVDualPredual.val_def,
        BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk, Function.comp_apply,
        Function.uncurry_def] using hcomb
    have ht_orig : Tendsto (fun i ↦ tvPrimalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e)
        U (𝓝 (tvPrimalPairing f A μ₀_lim μ_lim μT_lim μa_lim μz_lim e)) :=
      ht_all.congr' (hf_eq.mono fun _ h ↦ by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2])
    rw [tvPrimalEmbed_apply]; exact tendsto_nhds_unique ht_orig (hlim e)
  · have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμa_tend)
      (BoundedContinuousFunction.const (ℝ × StateSpace n) 1)
    have ht' : Tendsto (fun i ↦ (μaf i : Measure (ℝ × StateSpace n)).real Set.univ) U
        (𝓝 ((μa_lim : Measure (ℝ × StateSpace n)).real Set.univ)) := by simpa using ht
    exact ht'.congr' (hf_eq.mono fun _ h ↦ by rw [h.2.2.2.1])

/-- The time-varying primal image set `tvPrimalImageSet` is weak-star closed. -/
theorem isClosed_tvPrimalImageSet {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X) (hX₀ : IsCompact X₀)
    (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R) :
    IsClosed (tvPrimalImageSet R T X₀ K_xt hX hf A) := by
  classical
  rw [isClosed_iff_ultrafilter]; rintro ⟨ℓ, r⟩ u hu_le hSu
  let S := tvPrimalImageSet R T X₀ K_xt hX hf A
  have hex : ∀ d ∈ S, ∃ p : Measure (StateSpace n) × Measure (ℝ × StateSpace n) ×
      Measure (ℝ × StateSpace n) × Measure (ℝ × StateSpace n) × Measure (ℝ × StateSpace n),
      ∃ hc : IsTVPrimalCone T X X₀ K_xt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
      d = (tvPrimalEmbed hX hf A hc, p.2.2.2.1.real Set.univ) := fun d hd ↦ by
    obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hc, rfl⟩ := (mem_tvPrimalImageSet_iff).mp hd
    exact ⟨(μ₀, μ, μ_T, μ_a, μ_z), hc, rfl⟩
  let pick (d : WeakDual ℝ (TVDualPredual n A R) × ℝ) :=
    if hd : d ∈ S then (hex d hd).choose else 0
  have hspec : ∀ᶠ d in (u : Filter _), ∃ hc : IsTVPrimalCone T X X₀ K_xt (pick d).1 (pick d).2.1
      (pick d).2.2.1 (pick d).2.2.2.1 (pick d).2.2.2.2,
      d = (tvPrimalEmbed hX hf A hc, (pick d).2.2.2.1.real Set.univ) := by
    filter_upwards [hSu] with d hd; dsimp only [pick]
    split_ifs with h'; exacts [(hex d hd).choose_spec, absurd hd h']
  have hlim : ∀ e : TVDualPredual n A R, Tendsto (fun d ↦ tvPrimalPairing f A (pick d).1
      (pick d).2.1 (pick d).2.2.1 (pick d).2.2.2.1 (pick d).2.2.2.2 e) u (𝓝 (ℓ e)) := fun e ↦
    (((WeakDual.eval_continuous e).comp continuous_fst).continuousAt.tendsto.mono_left
      hu_le).congr' (hspec.mono fun d ⟨hc, hd⟩ ↦ by
        conv_lhs => rw [hd]; exact tvPrimalEmbed_apply hX hf A hc e)
  obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hc, hEmbed, hμa_lim⟩ := exists_tvPrimalCone_of_tendsto hT hX hX₀
    hX₀X hK hf A hRball (hspec.mono fun _ ⟨h, _⟩ ↦ h) hlim
  have hr_lim : Tendsto (fun d ↦ (pick d).2.2.2.1.real Set.univ) u (𝓝 r) :=
    (continuous_snd.continuousAt.tendsto.mono_left hu_le).congr'
      (hspec.mono fun _ ⟨_, hd⟩ ↦ by conv_lhs => rw [hd])
  exact (mem_tvPrimalImageSet_iff).mpr ⟨μ₀, μ, μ_T, μ_a, μ_z, hc,
    Prod.ext hEmbed.symm (tendsto_nhds_unique hμa_lim hr_lim).symm⟩

/-- The projected time-varying primal cone `tvPrimalImageCone` is weak-star closed. -/
theorem isClosed_tvPrimalImageCone {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X) (hX₀ : IsCompact X₀)
    (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R) :
    IsClosed (tvPrimalImageCone R T X₀ K_xt hX hf A) := by
  classical
  rw [isClosed_iff_ultrafilter]; rintro ℓ u hu_le hSu
  let S := tvPrimalImageCone R T X₀ K_xt hX hf A
  have hex : ∀ φ ∈ S, ∃ p : Measure (StateSpace n) × Measure (ℝ × StateSpace n) ×
      Measure (ℝ × StateSpace n) × Measure (ℝ × StateSpace n) × Measure (ℝ × StateSpace n),
      ∃ hc : IsTVPrimalCone T X X₀ K_xt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
      φ = tvPrimalEmbed hX hf A hc := fun φ hφ ↦ by
    obtain ⟨d, hd, rfl⟩ := (mem_tvPrimalImageCone_iff).mp hφ
    obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hc, rfl⟩ := (mem_tvPrimalImageSet_iff).mp hd
    exact ⟨(μ₀, μ, μ_T, μ_a, μ_z), hc, rfl⟩
  let pick (φ : WeakDual ℝ (TVDualPredual n A R)) :=
    if hφ : φ ∈ S then (hex φ hφ).choose else 0
  have hspec : ∀ᶠ φ in (u : Filter _), ∃ hc : IsTVPrimalCone T X X₀ K_xt (pick φ).1 (pick φ).2.1
      (pick φ).2.2.1 (pick φ).2.2.2.1 (pick φ).2.2.2.2, φ = tvPrimalEmbed hX hf A hc := by
    filter_upwards [hSu] with φ hφ; dsimp only [pick]
    split_ifs with h'; exacts [(hex φ hφ).choose_spec, absurd hφ h']
  have hlim : ∀ e : TVDualPredual n A R, Tendsto (fun φ ↦ tvPrimalPairing f A (pick φ).1
      (pick φ).2.1 (pick φ).2.2.1 (pick φ).2.2.2.1 (pick φ).2.2.2.2 e) u (𝓝 (ℓ e)) := fun e ↦
    ((WeakDual.eval_continuous e).continuousAt.tendsto.mono_left hu_le).congr'
      (hspec.mono fun φ ⟨hc, hφ⟩ ↦ by conv_lhs => rw [hφ]; exact tvPrimalEmbed_apply hX hf A hc e)
  obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hc, hEmbed, _⟩ := exists_tvPrimalCone_of_tendsto hT hX hX₀ hX₀X
    hK hf A hRball (hspec.mono fun _ ⟨h, _⟩ ↦ h) hlim
  exact (mem_tvPrimalImageCone_iff).mpr ⟨(tvPrimalEmbed hX hf A hc, μ_a.real Set.univ),
    (mem_tvPrimalImageSet_iff).mpr ⟨μ₀, μ, μ_T, μ_a, μ_z, hc, rfl⟩, hEmbed⟩

/-! ### 4. Strong Duality -/

private lemma tv_cone_nonneg_of_strict_sep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] ℝ) (S : Set E) (hzero : (0 : E) ∈ S)
    (hcone : ∀ (t : ℝ) (x : E), 0 ≤ t → x ∈ S → t • x ∈ S)
    {u : ℝ} (hsep : ∀ x ∈ S, u < l x) : u < 0 ∧ ∀ x ∈ S, 0 ≤ l x := by
  have hu : u < 0 := by simpa using hsep 0 hzero
  refine ⟨hu, fun x hx ↦ ?_⟩; by_contra hneg; push Not at hneg
  let t : ℝ := (u - 1) / l x
  have hlt := hsep (t • x) (hcone t x (div_nonneg_of_nonpos (by linarith) hneg.le) hx)
  rw [map_smul, smul_eq_mul] at hlt
  have hval : t * l x = u - 1 := div_mul_cancel₀ _ hneg.ne; linarith

private lemma tv_dirac_bounds_of_nonneg {n : ℕ} {R T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) (e : TVDualPredual n A R)
    (lam : ℝ) (hnn : ∀ d ∈ tvPrimalImageSet R T X₀ K_xt hX hf A, 0 ≤ d.1 e + d.2 * lam) :
    (∀ x ∈ X₀, 0 ≤ -e.val (0, x) + e.ν + ∑ α : A, e.γ α * spaceMonomial α.1 x) ∧
      (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f e.val z.1 z.2 ≤ 0) ∧
      (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ e.val z + e.g z) ∧
      (∀ z ∈ K_xt, 0 ≤ -e.g z + lam) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ -e.g z) := by
  have hz := isTVPrimalCone_zero T X X₀ K_xt
  refine ⟨fun x hx ↦ ?_, fun z hzx ↦ ?_, fun z hzx ↦ ?_, fun z hzK ↦ ?_, fun z hzx ↦ ?_⟩
  · simpa [tvPrimalEmbed_apply, tvPrimalPairing_apply, Measure.real] using
      hnn _ ((mem_tvPrimalImageSet_iff).mpr ⟨Measure.dirac x, 0, 0, 0, 0,
        (isTVPrimalCone_iff T X X₀ K_xt _ _ _ _ _).mpr ⟨supportedOn_dirac hx, hz.2⟩, rfl⟩)
  · simpa [tvPrimalEmbed_apply, tvPrimalPairing_apply, Measure.real] using
      hnn _ ((mem_tvPrimalImageSet_iff).mpr ⟨0, Measure.dirac z, 0, 0, 0,
        (isTVPrimalCone_iff T X X₀ K_xt _ _ _ _ _).mpr ⟨hz.1, supportedOn_dirac hzx, hz.2.2⟩,
        rfl⟩)
  · simpa [tvPrimalEmbed_apply, tvPrimalPairing_apply, Measure.real] using
      hnn _ ((mem_tvPrimalImageSet_iff).mpr ⟨0, 0, Measure.dirac z, 0, 0,
        (isTVPrimalCone_iff T X X₀ K_xt _ _ _ _ _).mpr
          ⟨hz.1, hz.2.1, supportedOn_dirac hzx, hz.2.2.2⟩, rfl⟩)
  · simpa [tvPrimalEmbed_apply, tvPrimalPairing_apply, Measure.real] using
      hnn _ ((mem_tvPrimalImageSet_iff).mpr ⟨0, 0, 0, Measure.dirac z, 0,
        (isTVPrimalCone_iff T X X₀ K_xt _ _ _ _ _).mpr
          ⟨hz.1, hz.2.1, hz.2.2.1, supportedOn_dirac hzK, hz.2.2.2.2⟩, rfl⟩)
  · simpa [tvPrimalEmbed_apply, tvPrimalPairing_apply, Measure.real] using
      hnn _ ((mem_tvPrimalImageSet_iff).mpr ⟨0, 0, 0, 0, Measure.dirac z,
        (isTVPrimalCone_iff T X X₀ K_xt _ _ _ _ _).mpr
          ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, supportedOn_dirac hzx⟩, rfl⟩)

private lemma tv_sum_ite_mul {n : ℕ} (A : Finset (Fin n →₀ ℕ)) (s : ℝ) (γ : A → ℝ)
    (w : (Fin n →₀ ℕ) → ℝ) :
    ∑ β ∈ A, (if h : β ∈ A then -s * γ ⟨β, h⟩ else 0) * w β = -s * ∑ β : A, γ β * w β.1 := by
  rw [← Finset.sum_attach A (fun β ↦ (if h : β ∈ A then -s * γ ⟨β, h⟩ else 0) * w β),
    ← Finset.univ_eq_attach]
  simp only [Finset.coe_mem, ↓reduceDIte, mul_assoc, ← Finset.mul_sum]

/-- When the time-varying measure program is feasible, every `α` strictly above
`timeVaryingMeasureOpt` is strictly above some achievable objective value of the time-varying
functional program. -/
theorem tvStrongDuality_feasible_approx {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) {α : ℝ}
    (hα : timeVaryingMeasureOpt T X X₀ K_xt f A b < α) :
    ∃ c ∈ timeVaryingFunctionalSet T X X₀ K_xt f A b, c < α := by
  obtain ⟨R, _, hRball⟩ :=
    (isCompact_Icc.prod hX).isBounded.subset_ball_lt 0 (0 : ℝ × StateSpace n)
  let S := tvPrimalImageSet R T X₀ K_xt hX hf A
  have hnot : (tvBDual R A b, α) ∉ S := by
    rintro hmem; obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hc, heq⟩ := (mem_tvPrimalImageSet_iff).mp hmem
    obtain ⟨hmeas, _⟩ := (tvPrimalEmbed_eq_tvBDual_iff hT hX hX₀X hf hRball hc).mp
      (congrArg Prod.fst heq).symm
    have hle := le_csSup (timeVaryingMeasureSet_bddAbove T X X₀ K_xt f A b)
      ((mem_timeVaryingMeasureSet_iff).mpr ⟨μ₀, μ, μ_T, μ_a, hmeas, congrArg Prod.snd heq⟩)
    rw [timeVaryingMeasureOpt_def] at hα; linarith
  obtain ⟨L, u, hL_pt, hL_set⟩ := geometric_hahn_banach_point_closed
    (convex_tvPrimalImageSet R T X₀ K_xt hX hX₀X hf A)
    (isClosed_tvPrimalImageSet hT hX hX₀ hX₀X hK hf A hRball) hnot
  obtain ⟨hu, hL_nonneg⟩ := tv_cone_nonneg_of_strict_sep L.toLinearMap S
    (zero_mem_tvPrimalImageSet R T X₀ K_xt hX hf A)
    (fun t x ht hx ↦ smul_mem_tvPrimalImageSet hX hf A ht hx) hL_set
  have hL_neg : L (tvBDual R A b, α) < 0 := hL_pt.trans hu; let lam : ℝ := L (0, 1)
  obtain ⟨e, he⟩ := WeakDual.exists_forall_apply_eq_apply
    (L.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ (TVDualPredual n A R)) ℝ))
  have hL_eq : ∀ (φ : WeakDual ℝ (TVDualPredual n A R)) (c : ℝ), L (φ, c) = φ e + c * lam :=
    fun φ c ↦ by
      have hsplit : (φ, c) = ContinuousLinearMap.inl ℝ _ ℝ φ + c • ((0, 1)) := by ext <;> simp
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, smul_eq_mul]; exact congrArg (· + c * lam) (he φ)
  obtain ⟨_, hp₀⟩ := hne
  obtain ⟨μ₀p, μp, μTp, μap, hfeasp, rfl⟩ := (mem_timeVaryingMeasureSet_iff).mp hp₀
  obtain ⟨hi, hμp, hTp, hap, _, hlep⟩ :=
    (isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀p μp μTp μap).mp hfeasp
  obtain ⟨μzp, hμzp_supp, hμzp_sum⟩ := (measure_le_iff_exists_add_supportedOn hTp).mp hlep
  have hcone_p : IsTVPrimalCone T X X₀ K_xt μ₀p μp μTp μap μzp :=
    (isTVPrimalCone_iff T X X₀ K_xt _ _ _ _ _).mpr ⟨hi.1, hμp, hTp, hap, hμzp_supp⟩
  have hmem_p : (tvBDual R A b, μap.real Set.univ) ∈ S :=
    (mem_tvPrimalImageSet_iff).mpr ⟨μ₀p, μp, μTp, μap, μzp, hcone_p, Prod.ext
      ((tvPrimalEmbed_eq_tvBDual_iff hT hX hX₀X hf hRball hcone_p).mpr
        ⟨hfeasp, hμzp_sum⟩).symm rfl⟩
  have hp₀_ge : 0 ≤ tvBDual R A b e + μap.real Set.univ * lam := by
    simpa [hL_eq] using hL_nonneg _ hmem_p
  have hα_lt : tvBDual R A b e + α * lam < 0 := by simpa [hL_eq] using hL_neg
  have hp₀_le : μap.real Set.univ ≤ timeVaryingMeasureOpt T X X₀ K_xt f A b := by
    rw [timeVaryingMeasureOpt_def]
    exact le_csSup (timeVaryingMeasureSet_bddAbove T X X₀ K_xt f A b)
      ((mem_timeVaryingMeasureSet_iff).mpr ⟨μ₀p, μp, μTp, μap, hfeasp, rfl⟩)
  have hlam_neg : lam < 0 := by nlinarith
  obtain ⟨h_init, h_occ, h_term, h_aux, h_slack⟩ := tv_dirac_bounds_of_nonneg hX hf A e lam
    fun d hd ↦ by simpa [hL_eq] using hL_nonneg d hd
  let s := (-lam)⁻¹; have hs_pos : 0 < s := inv_pos.mpr (neg_pos.mpr hlam_neg)
  have hs_mul : s * (-lam) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr hlam_neg.ne)
  let ω := fun z ↦ s * e.val z; let ν' := -s * e.ν
  let γ' : (Fin n →₀ ℕ) → ℝ := fun β ↦ if h : β ∈ A then -s * e.γ ⟨β, h⟩ else 0
  refine ⟨functionalObj A b γ' ν', (mem_timeVaryingFunctionalSet_iff).mpr ⟨ω, γ', ν',
    (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A ω γ' ν').mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
    rfl⟩, ?_⟩
  · exact contDiff_const.mul (mem_C1CompactSubmodule_iff.mp e.mem).1
  · intro z hz; have h1 := h_term z (hKTX hz); have h2 := h_aux z hz
    simpa [ω, hs_mul] using mul_le_mul_of_nonneg_left (by linarith : -lam ≤ e.val z) hs_pos.le
  · intro z hz; exact mul_nonneg hs_pos.le (by linarith [h_term z hz, h_slack z hz])
  · intro z hz
    rw [show lieDeriv f ω z.1 z.2 = s * lieDeriv f e.val z.1 z.2 from
      lieDeriv_smul f s e.val z.1 z.2]
    exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le (h_occ z hz)
  · intro x hx; rw [tv_sum_ite_mul A s e.γ (fun β ↦ spaceMonomial β x)]
    have hmul := mul_nonneg hs_pos.le (h_init x hx); dsimp only [ω, ν']; linarith
  · simp only [functionalObj_apply]; rw [tv_sum_ite_mul A s e.γ b]
    have hmul := mul_lt_mul_of_pos_left (by linarith : tvBDual R A b e < (-lam) * α) hs_pos
    rw [← mul_assoc, hs_mul, one_mul, tvBDual_apply] at hmul; dsimp only [ν']; linarith

/-- When the time-varying measure program is infeasible, the time-varying functional dual program
is unbounded below. -/
theorem tvStrongDuality_infeasible_unbounded {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hnne : ¬(timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) (M : ℝ) :
    ∃ c ∈ timeVaryingFunctionalSet T X X₀ K_xt f A b, c < M := by
  obtain ⟨R, _, hRball⟩ :=
    (isCompact_Icc.prod hX).isBounded.subset_ball_lt 0 (0 : ℝ × StateSpace n)
  let S₀ := tvPrimalImageCone R T X₀ K_xt hX hf A
  have hnot : tvBDual R A b ∉ S₀ := by
    rintro ⟨d, hd, heq⟩
    obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hc, rfl⟩ := (mem_tvPrimalImageSet_iff).mp hd
    obtain ⟨hmeas, _⟩ := (tvPrimalEmbed_eq_tvBDual_iff hT hX hX₀X hf hRball hc).mp heq
    exact hnne ⟨μ_a.real Set.univ,
      (mem_timeVaryingMeasureSet_iff).mpr ⟨μ₀, μ, μ_T, μ_a, hmeas, rfl⟩⟩
  obtain ⟨l, u, hl_pt, hl_set⟩ := geometric_hahn_banach_point_closed
    ((convex_tvPrimalImageSet R T X₀ K_xt hX hX₀X hf A).linear_image
      (LinearMap.fst ℝ (WeakDual ℝ (TVDualPredual n A R)) ℝ))
    (isClosed_tvPrimalImageCone hT hX hX₀ hX₀X hK hf A hRball) hnot
  obtain ⟨hu, hl_nonneg⟩ := tv_cone_nonneg_of_strict_sep l.toLinearMap S₀
    ⟨0, zero_mem_tvPrimalImageSet R T X₀ K_xt hX hf A, rfl⟩ (fun t φ ht hφ ↦ by
      obtain ⟨d, hd, rfl⟩ := (mem_tvPrimalImageCone_iff).mp hφ
      exact (mem_tvPrimalImageCone_iff).mpr
        ⟨t • d, smul_mem_tvPrimalImageSet hX hf A ht hd, rfl⟩)
    hl_set
  obtain ⟨e, he⟩ := WeakDual.exists_forall_apply_eq_apply l
  have hb_neg : tvBDual R A b e < 0 := by simpa [he] using hl_pt.trans hu
  obtain ⟨h_init, h_occ, h_term, _, h_slack⟩ := tv_dirac_bounds_of_nonneg hX hf A e 0
    fun d hd ↦ by simpa [he] using hl_nonneg d.1 ((mem_tvPrimalImageCone_iff).mpr ⟨d, hd, rfl⟩)
  let δ := -(tvBDual R A b e); have hδ_pos : 0 < δ := neg_pos.mpr hb_neg
  let t := max 1 ((1 - M) / δ + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ω := fun z ↦ 1 + t * e.val z; let ν' := -t * e.ν - 1
  let γ' : (Fin n →₀ ℕ) → ℝ := fun β ↦ if h : β ∈ A then -t * e.γ ⟨β, h⟩ else 0
  refine ⟨functionalObj A b γ' ν', (mem_timeVaryingFunctionalSet_iff).mpr ⟨ω, γ', ν',
    (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A ω γ' ν').mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
    rfl⟩, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (mem_C1CompactSubmodule_iff.mp e.mem).1)
  · intro z hz; exact le_add_of_nonneg_right (mul_nonneg ht_pos.le
      (by linarith [h_term z (hKTX hz), h_slack z (hKTX hz)]))
  · intro z hz; exact add_nonneg zero_le_one (mul_nonneg ht_pos.le
      (by linarith [h_term z hz, h_slack z hz]))
  · intro z hz
    have hcdt : ContDiff ℝ 1 (t • e.val) := (mem_C1CompactSubmodule_iff.mp e.mem).1.const_smul t
    rw [show lieDeriv f ω z.1 z.2 = t * lieDeriv f e.val z.1 z.2 by
      change lieDeriv f ((fun _ ↦ (1 : ℝ)) + t • e.val) z.1 z.2 = _
      rw [lieDeriv_add f (contDiff_const.differentiable one_ne_zero z)
        (hcdt.differentiable one_ne_zero z), lieDeriv_const, zero_add, lieDeriv_smul]]
    exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (h_occ z hz)
  · intro x hx; rw [tv_sum_ite_mul A t e.γ (fun β ↦ spaceMonomial β x)]
    have hmul := mul_nonneg ht_pos.le (h_init x hx); dsimp only [ω, ν']; linarith
  · simp only [functionalObj_apply]; rw [tv_sum_ite_mul A t e.γ b]
    have hmul : 1 - M < t * δ :=
      (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    dsimp only [ν', δ] at hmul ⊢; rw [tvBDual_apply] at hmul; linarith

/-- Unconditional strong duality in `EReal` (`P* = D*`) for time-varying unsafe regions
`K_xt ⊆ [0, T] × X`. -/
theorem timeVaryingMeasureOptEReal_eq_timeVaryingFunctionalOptEReal {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOptEReal T X X₀ K_xt f A b =
      timeVaryingFunctionalOptEReal T X X₀ K_xt f A b := by
  refine le_antisymm
    (timeVaryingMeasureOptEReal_le_timeVaryingFunctionalOptEReal hX hX₀X hf A b) ?_
  by_cases hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty
  · rw [timeVaryingMeasureOptEReal_eq_coe hne,
      timeVaryingFunctionalOptEReal_eq_coe hX hX₀X hf hne, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨c, hc, hlt⟩ := tvStrongDuality_feasible_approx hT hX hX₀ hX₀X hK hKTX hf hne
      (α := timeVaryingMeasureOpt T X X₀ K_xt f A b + ε) (by linarith)
    rw [timeVaryingFunctionalOpt_def]
    exact (csInf_le (timeVaryingFunctionalSet_bddBelow_of_measure hX hX₀X hf hne) hc).trans_lt
      hlt
  · have hbot : timeVaryingFunctionalOptEReal T X X₀ K_xt f A b = ⊥ := by
      rw [eq_bot_iff, ← not_lt]; intro hgt
      obtain ⟨M, hM⟩ :
          ∃ M : ℝ, (M : EReal) < timeVaryingFunctionalOptEReal T X X₀ K_xt f A b := by
        rcases eq_or_ne (timeVaryingFunctionalOptEReal T X X₀ K_xt f A b) ⊤ with htop | hntop
        · exact ⟨0, by rw [htop]; exact EReal.coe_lt_top 0⟩
        · refine ⟨(timeVaryingFunctionalOptEReal T X X₀ K_xt f A b).toReal - 1, ?_⟩
          conv_rhs => rw [← EReal.coe_toReal hntop (ne_of_gt hgt)]
          exact EReal.coe_lt_coe_iff.mpr (sub_one_lt _)
      obtain ⟨c, hc, hlt⟩ :=
        tvStrongDuality_infeasible_unbounded hT hX hX₀ hX₀X hK hKTX hf hne M
      have hle : timeVaryingFunctionalOptEReal T X X₀ K_xt f A b ≤ (c : EReal) := by
        rw [timeVaryingFunctionalOptEReal_def]; exact sInf_le ⟨c, hc, rfl⟩
      exact (EReal.coe_lt_coe_iff.mp (hM.trans_le hle)).not_ge hlt.le
    rw [hbot]; exact bot_le

/-- Strong duality in `ℝ` (`P* = D*`) for time-varying unsafe regions `K_xt ⊆ [0, T] × X` when
the time-varying measure program is feasible. -/
theorem timeVaryingMeasureOpt_eq_timeVaryingFunctionalOpt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)} (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    timeVaryingMeasureOpt T X X₀ K_xt f A b = timeVaryingFunctionalOpt T X X₀ K_xt f A b := by
  have h := timeVaryingMeasureOptEReal_eq_timeVaryingFunctionalOptEReal
    hT hX hX₀ hX₀X hK hKTX hf A b
  rw [timeVaryingMeasureOptEReal_eq_coe hne,
    timeVaryingFunctionalOptEReal_eq_coe hX hX₀X hf hne] at h
  exact EReal.coe_injective h

end

end Papers.arxiv_2608_20121
