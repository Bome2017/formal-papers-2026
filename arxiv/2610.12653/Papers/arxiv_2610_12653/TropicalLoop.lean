module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.HeppBound
public import PaperLib.Combinatorics.Graph.HeppCycle
public import PaperLib.Combinatorics.Graph.HeppFactorization
public import PaperLib.Combinatorics.Graph.HeppTheta
public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_12653.ScaleInvariant2D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Tropical Loop Equation, Legendre Bridges, Schwinger Divergence, and Hepp Bounds

Formalization of Sections 2.1--2.4 and the opening of Section 2.5 of Borinsky, Radkovski, and
Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Graph

namespace Papers.arxiv_2610_12653

/-! ### Section 1: Formal potential, tropical loop operator, `ℏ`-scaling, and PDE predicates -/

/-- Classical coupling scaling weight `k - D * (k / 2 - 1)` for a `k`-valent vertex. -/
noncomputable def couplingWeight (D : ℝ) (k : ℕ) : ℝ := (k : ℝ) - D * ((k : ℝ) / 2 - 1)
/-- Unfolding equality for `couplingWeight`. -/
theorem couplingWeight_def (D : ℝ) :
    couplingWeight D = fun k : ℕ ↦ (k : ℝ) - D * ((k : ℝ) / 2 - 1) := by
  unfold couplingWeight; rfl
/-- Pointwise evaluation formula for `couplingWeight`. -/
@[simp, grind =] theorem couplingWeight_apply (D : ℝ) (k : ℕ) :
    couplingWeight D k = (k : ℝ) - D * ((k : ℝ) / 2 - 1) := by
  unfold couplingWeight; rfl
/-- At `D = 0`, `couplingWeight 0 k = k`. -/
theorem couplingWeight_zero_dim (k : ℕ) : couplingWeight 0 k = (k : ℝ) := by simp
/-- Quadratic coupling weight `2 - D * (2 / 2 - 1)` equals `2` in every dimension `D`. -/
theorem couplingWeight_two (D : ℝ) : couplingWeight D 2 = 2 := by simp

/-- Formal scalar potential `V[φ] = ∑_{k ≥ 2} λ_k φ^k / k!` in `MvPowerSeries (Option ℕ) ℝ`,
where `none` represents `φ` and `some k` represents `λ_{k+2}`. -/
noncomputable def formalPotential : MvPowerSeries (Option ℕ) ℝ := fun d ↦
  if 2 ≤ d none ∧ d = Finsupp.single (some (d none - 2)) 1 + Finsupp.single none (d none) then
    ((Nat.factorial (d none) : ℝ))⁻¹ else 0
/-- Unfolding equality for `formalPotential`. -/
theorem formalPotential_def : formalPotential = fun d : Option ℕ →₀ ℕ ↦
    if 2 ≤ d none ∧ d = Finsupp.single (some (d none - 2)) 1 + Finsupp.single none (d none)
    then ((Nat.factorial (d none) : ℝ))⁻¹ else 0 := by
  unfold formalPotential; rfl
/-- Coefficient formula for `formalPotential`. -/
@[simp, grind =] theorem coeff_formalPotential (d : Option ℕ →₀ ℕ) :
    MvPowerSeries.coeff d formalPotential =
      if 2 ≤ d none ∧ d = Finsupp.single (some (d none - 2)) 1 + Finsupp.single none (d none)
      then ((Nat.factorial (d none) : ℝ))⁻¹ else 0 := by
  unfold formalPotential; rfl
/-- Coefficient of `λ_{k+2} φ^{k+2}` in `formalPotential` is `1 / (k + 2)!`. -/
theorem coeff_formalPotential_single (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (some k) 1 + Finsupp.single none (k + 2))
      formalPotential = ((Nat.factorial (k + 2) : ℝ))⁻¹ := by
  have hnone : (Finsupp.single (some k) 1 + Finsupp.single none (k + 2) :
      Option ℕ →₀ ℕ) none = k + 2 := by simp
  rw [coeff_formalPotential, hnone, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by simp⟩ h]

private lemma potential_support_and_val {d : Option ℕ →₀ ℕ} (h2 : 2 ≤ d none)
    (heq : d = Finsupp.single (some (d none - 2)) 1 + Finsupp.single none (d none)) :
    d.support = {some (d none - 2), none} ∧ d (some (d none - 2)) = 1 := by
  refine ⟨?_, by rw [heq]; simp⟩
  rw [heq]; ext (rfl | m)
  · simp; omega
  · by_cases hm : m = d none - 2 <;> simp [hm]

/-- Multi-index scaling eigenvalue of the tropical loop operator `P_D`. -/
noncomputable def tropicalLoopCoeff (D : ℝ) (d : Option ℕ →₀ ℕ) : ℝ :=
  -D - (1 - D / 2) * (d none : ℝ) +
    ∑ i ∈ d.support, Option.elim i 0 (fun k ↦ couplingWeight D (k + 2) * (d (some k) : ℝ))
/-- Unfolding equality for `tropicalLoopCoeff`. -/
theorem tropicalLoopCoeff_def (D : ℝ) : tropicalLoopCoeff D = fun d : Option ℕ →₀ ℕ ↦
    -D - (1 - D / 2) * (d none : ℝ) + ∑ i ∈ d.support,
      Option.elim i 0 (fun k ↦ couplingWeight D (k + 2) * (d (some k) : ℝ)) := by
  unfold tropicalLoopCoeff; rfl
/-- Pointwise evaluation formula for `tropicalLoopCoeff`. -/
@[simp, grind =] theorem tropicalLoopCoeff_apply (D : ℝ) (d : Option ℕ →₀ ℕ) :
    tropicalLoopCoeff D d = -D - (1 - D / 2) * (d none : ℝ) + ∑ i ∈ d.support,
      Option.elim i 0 (fun k ↦ couplingWeight D (k + 2) * (d (some k) : ℝ)) := by
  unfold tropicalLoopCoeff; rfl

/-- Formal Callan--Symanzik scaling operator `P_D`. -/
noncomputable def tropicalLoopOp (D : ℝ) :
    MvPowerSeries (Option ℕ) ℝ →ₗ[ℝ] MvPowerSeries (Option ℕ) ℝ where
  toFun f d := tropicalLoopCoeff D d * MvPowerSeries.coeff d f
  map_add' f g := MvPowerSeries.ext fun d ↦ by
    change tropicalLoopCoeff D d * MvPowerSeries.coeff d (f + g) = _
    rw [map_add, mul_add]; rfl
  map_smul' r f := MvPowerSeries.ext fun d ↦ by
    change tropicalLoopCoeff D d * MvPowerSeries.coeff d (r • f) = _
    rw [MvPowerSeries.coeff_smul]; change _ = r * (_ * _); ring
/-- Unfolding equality for `tropicalLoopOp`. -/
theorem tropicalLoopOp_def (D : ℝ) (f : MvPowerSeries (Option ℕ) ℝ) :
    (tropicalLoopOp D f : (Option ℕ →₀ ℕ) → ℝ) =
      fun d ↦ tropicalLoopCoeff D d * MvPowerSeries.coeff d f := by
  unfold tropicalLoopOp; rfl
/-- Coefficient formula for `tropicalLoopOp`. -/
@[simp, grind =] theorem coeff_tropicalLoopOp (D : ℝ) (d : Option ℕ →₀ ℕ)
    (f : MvPowerSeries (Option ℕ) ℝ) : MvPowerSeries.coeff d (tropicalLoopOp D f) =
      tropicalLoopCoeff D d * MvPowerSeries.coeff d f := by
  unfold tropicalLoopOp; rfl
/-- Action of `tropicalLoopOp D` on any monomial `monomial d a`. -/
@[simp] theorem tropicalLoopOp_monomial (D : ℝ) (d : Option ℕ →₀ ℕ) (a : ℝ) :
    tropicalLoopOp D (MvPowerSeries.monomial d a) =
      MvPowerSeries.monomial d (tropicalLoopCoeff D d * a) := by
  ext e; simp only [coeff_tropicalLoopOp, MvPowerSeries.coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma coeff_X_mul_pderiv (i : Option ℕ) (f : MvPowerSeries (Option ℕ) ℝ)
    (d : Option ℕ →₀ ℕ) : MvPowerSeries.coeff d (MvPowerSeries.X i * MvPowerSeries.pderiv i f) =
      (d i : ℝ) * MvPowerSeries.coeff d f := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]; split_ifs with h
  · have hpos : 1 ≤ d i := by simpa using h i
    rw [one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le h, Finsupp.coe_tsub,
      Pi.sub_apply, Finsupp.single_eq_same, Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel,
      mul_comm]
  · have h0 : d i = 0 := by_contra fun hne ↦ h fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr hne
      · simp [hj]
    simp [h0]

private lemma sum_support_elim_subset (D : ℝ) (f : Option ℕ →₀ ℕ) {S : Finset (Option ℕ)}
    (hS : f.support ⊆ S) :
    ∑ i ∈ f.support, Option.elim i 0 (fun k ↦ couplingWeight D (k + 2) * (f (some k) : ℝ)) =
      ∑ i ∈ S, Option.elim i 0 (fun k ↦ couplingWeight D (k + 2) * (f (some k) : ℝ)) :=
  Finset.sum_subset hS fun i _ hi ↦ by
    rcases i with _ | k <;> simp [Finsupp.notMem_support_iff.mp hi]

/-- Coefficientwise agreement of `tropicalLoopOp D` with finite partial-derivative truncation. -/
theorem coeff_tropicalLoopOp_eq_pderiv (D : ℝ) (f : MvPowerSeries (Option ℕ) ℝ)
    (d : Option ℕ →₀ ℕ) {N : ℕ} (hN : ∀ k, N ≤ k → d (some k) = 0) :
    MvPowerSeries.coeff d (tropicalLoopOp D f) =
      MvPowerSeries.coeff d
        (-D • f - (1 - D / 2) • (MvPowerSeries.X none * MvPowerSeries.pderiv none f) +
          ∑ k ∈ Finset.range N, couplingWeight D (k + 2) •
            (MvPowerSeries.X (some k) * MvPowerSeries.pderiv (some k) f)) := by
  rw [coeff_tropicalLoopOp, tropicalLoopCoeff_apply, map_add, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, coeff_X_mul_pderiv]
  simp only [map_sum, map_smul, smul_eq_mul, coeff_X_mul_pderiv, ← mul_assoc]
  have hsub : d.support ⊆ insert none ((Finset.range N).image some) := fun i hi ↦ by
    rcases i with _ | k
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
        (not_le.mp fun hge ↦ Finsupp.mem_support_iff.mp hi (hN k hge)), rfl⟩)
  rw [sum_support_elim_subset D d hsub, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp only [Option.elim_none, Option.elim_some, zero_add, ← Finset.sum_mul]; ring

/-- `tropicalLoopOp D` vanishes identically on `formalPotential`. -/
theorem tropicalLoopOp_formalPotential (D : ℝ) : tropicalLoopOp D formalPotential = 0 := by
  ext d; rw [coeff_tropicalLoopOp, coeff_formalPotential, MvPowerSeries.coeff_zero]
  split_ifs with hd
  · obtain ⟨hsupp, hdk⟩ := potential_support_and_val hd.1 hd.2
    have hsub : ((d none - 2 : ℕ) : ℝ) = (d none : ℝ) - 2 := by
      rw [Nat.cast_sub hd.1, Nat.cast_ofNat]
    rw [tropicalLoopCoeff_apply, hsupp, Finset.sum_pair (by simp)]
    simp only [Option.elim_some, Option.elim_none, add_zero, couplingWeight_apply]
    rw [hdk, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_ofNat, hsub]; ring
  · simp

/-- Callan--Symanzik Leibniz identity for `tropicalLoopOp D`. -/
theorem tropicalLoopOp_mul (D : ℝ) (f g : MvPowerSeries (Option ℕ) ℝ) :
    tropicalLoopOp D (f * g) =
      f * tropicalLoopOp D g + g * tropicalLoopOp D f + D • (f * g) := by
  ext d; rw [map_add, map_add, map_smul, coeff_tropicalLoopOp, mul_comm g (tropicalLoopOp D f)]
  simp only [MvPowerSeries.coeff_mul, smul_eq_mul, coeff_tropicalLoopOp, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_; rw [Finset.mem_antidiagonal] at huv
  let S := d.support ∪ uv.1.support ∪ uv.2.support
  have hsum : ∑ i ∈ d.support, Option.elim i 0
        (fun k ↦ couplingWeight D (k + 2) * (d (some k) : ℝ)) =
      ∑ i ∈ uv.1.support, Option.elim i 0
        (fun k ↦ couplingWeight D (k + 2) * (uv.1 (some k) : ℝ)) +
      ∑ i ∈ uv.2.support, Option.elim i 0
        (fun k ↦ couplingWeight D (k + 2) * (uv.2 (some k) : ℝ)) := by
    rw [sum_support_elim_subset D d (Finset.subset_union_left.trans Finset.subset_union_left),
      sum_support_elim_subset D uv.1 (Finset.subset_union_right.trans Finset.subset_union_left),
      sum_support_elim_subset D uv.2 Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases i with _ | k
    · simp
    · have hk : (d (some k) : ℝ) = uv.1 (some k) + uv.2 (some k) := by rw [← huv]; simp
      simp [hk, mul_add]
  have hnone : (d none : ℝ) = uv.1 none + uv.2 none := by rw [← huv]; simp
  have hadd : tropicalLoopCoeff D d =
      tropicalLoopCoeff D uv.1 + tropicalLoopCoeff D uv.2 + D := by
    simp only [tropicalLoopCoeff_apply]; rw [hsum, hnone]; ring
  rw [hadd]; ring

/-- Loop-expansion `t = ℏ^{1/2}` exponent `2 - d(φ) + ∑_{k ≥ 2} (k - 2) d(λ_k)`. -/
def hbarHalfExponent (d : Option ℕ →₀ ℕ) : ℤ :=
  2 - (d none : ℤ) + ∑ i ∈ d.support, Option.elim i 0 (fun k ↦ (k : ℤ) * (d (some k) : ℤ))
/-- Unfolding equality for `hbarHalfExponent`. -/
theorem hbarHalfExponent_def : hbarHalfExponent = fun d : Option ℕ →₀ ℕ ↦ 2 - (d none : ℤ) +
    ∑ i ∈ d.support, Option.elim i 0 (fun k ↦ (k : ℤ) * (d (some k) : ℤ)) := by
  unfold hbarHalfExponent; rfl
/-- Pointwise evaluation formula for `hbarHalfExponent`. -/
@[simp, grind =] theorem hbarHalfExponent_apply (d : Option ℕ →₀ ℕ) :
    hbarHalfExponent d = 2 - (d none : ℤ) +
      ∑ i ∈ d.support, Option.elim i 0 (fun k ↦ (k : ℤ) * (d (some k) : ℤ)) := by
  unfold hbarHalfExponent; rfl

/-- Formal classical `ℏ`-rescaling `t^2 * Γ(φ / t, λ_2, t λ_3, ...)` with `t = ℏ^{1/2}`. -/
noncomputable def hbarRescale (t : ℝ) (f : MvPowerSeries (Option ℕ) ℝ) :
    MvPowerSeries (Option ℕ) ℝ := fun d ↦ t ^ (hbarHalfExponent d) * MvPowerSeries.coeff d f
/-- Unfolding equality for `hbarRescale`. -/
theorem hbarRescale_def (t : ℝ) (f : MvPowerSeries (Option ℕ) ℝ) :
    hbarRescale t f = fun d ↦ t ^ (hbarHalfExponent d) * MvPowerSeries.coeff d f := by
  unfold hbarRescale; rfl
/-- Coefficient formula for `hbarRescale`. -/
@[simp, grind =] theorem coeff_hbarRescale (t : ℝ) (d : Option ℕ →₀ ℕ)
    (f : MvPowerSeries (Option ℕ) ℝ) : MvPowerSeries.coeff d (hbarRescale t f) =
      t ^ (hbarHalfExponent d) * MvPowerSeries.coeff d f := by
  unfold hbarRescale; rfl

/-- Explicit monomial rescaling matching `φ ↦ t⁻¹ φ`, `λ_{k+2} ↦ t^k λ_{k+2}`, and `× t^2`. -/
theorem hbarRescale_monomial_factor {t : ℝ} (ht : t ≠ 0) (d : Option ℕ →₀ ℕ) (a : ℝ) :
    (t ^ (2 : ℤ) * (t⁻¹) ^ (d none) *
        ∏ i ∈ d.support, Option.elim i 1 (fun k ↦ (t ^ k) ^ (d (some k)))) * a =
      MvPowerSeries.coeff d (hbarRescale t (MvPowerSeries.monomial d a)) := by
  rw [coeff_hbarRescale, MvPowerSeries.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    hbarHalfExponent_apply]
  have hprod : ∏ i ∈ d.support, Option.elim i (1 : ℝ) (fun k ↦ (t ^ k) ^ (d (some k))) =
      t ^ (∑ i ∈ d.support, Option.elim i (0 : ℤ) (fun k ↦ (k : ℤ) * (d (some k) : ℤ))) := by
    induction d.support using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ ht, ih]
      rcases x with _ | k
      · simp
      · dsimp; rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]
  rw [hprod, inv_pow, ← zpow_natCast t (d none), ← zpow_neg, ← zpow_add₀ ht, ← zpow_add₀ ht,
    sub_eq_add_neg]

/-- Every monomial appearing in `formalPotential` has `hbarHalfExponent d = 0`. -/
theorem hbarHalfExponent_eq_zero_of_coeff_formalPotential_ne_zero {d : Option ℕ →₀ ℕ}
    (hd : MvPowerSeries.coeff d formalPotential ≠ 0) : hbarHalfExponent d = 0 := by
  rw [coeff_formalPotential] at hd; split_ifs at hd with h
  · obtain ⟨hsupp, hdk⟩ := potential_support_and_val h.1 h.2
    have hnone : (d none : ℤ) = ((d none - 2 : ℕ) : ℤ) + 2 := by
      exact_mod_cast (by omega : d none = (d none - 2) + 2)
    rw [hbarHalfExponent_apply, hsupp, Finset.sum_pair (by simp)]; simp [hnone, hdk]
  · exact (hd rfl).elim

/-- `formalPotential` is invariant under `hbarRescale t` for every `t : ℝ`. -/
@[simp] theorem hbarRescale_formalPotential (t : ℝ) :
    hbarRescale t formalPotential = formalPotential := by
  ext d; rw [coeff_hbarRescale]; by_cases h : MvPowerSeries.coeff d formalPotential = 0
  · rw [h, mul_zero]
  · rw [hbarHalfExponent_eq_zero_of_coeff_formalPotential_ne_zero h, zpow_zero, one_mul]

/-- Formal boundary condition `\eqref{eq:boundary_condition_general}` as `ℏ → 0⁺`. -/
theorem tendsto_coeff_hbarRescale_formalPotential {Γ : MvPowerSeries (Option ℕ) ℝ}
    (hnonneg : ∀ d, MvPowerSeries.coeff d Γ ≠ 0 → 0 ≤ hbarHalfExponent d)
    (htree : ∀ d, hbarHalfExponent d = 0 →
      MvPowerSeries.coeff d Γ = MvPowerSeries.coeff d formalPotential)
    (d : Option ℕ →₀ ℕ) :
    Tendsto (fun ℏ : ℝ ↦ MvPowerSeries.coeff d (hbarRescale (Real.sqrt ℏ) Γ))
      (𝓝[>] 0) (𝓝 (MvPowerSeries.coeff d formalPotential)) := by
  by_cases hzero : MvPowerSeries.coeff d Γ = 0
  · have hfp : MvPowerSeries.coeff d formalPotential = 0 := by_contra fun hne ↦ hne
      ((htree d (hbarHalfExponent_eq_zero_of_coeff_formalPotential_ne_zero hne)).symm.trans hzero)
    simp [hzero, hfp]
  · rcases eq_or_lt_of_le (hnonneg d hzero) with heq | hlt
    · rw [← htree d heq.symm]
      exact tendsto_const_nhds.congr fun ℏ ↦ by rw [coeff_hbarRescale, ← heq, zpow_zero, one_mul]
    · have hfp : MvPowerSeries.coeff d formalPotential = 0 := by_contra fun hne ↦ by
        have := hbarHalfExponent_eq_zero_of_coeff_formalPotential_ne_zero hne; omega
      rw [hfp]; obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hlt.le; have hm0 : m ≠ 0 := by omega
      have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp)
      have hlim : Tendsto (fun ℏ : ℝ ↦ Real.sqrt ℏ ^ m * MvPowerSeries.coeff d Γ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [zero_pow hm0] using Tendsto.mul_const (MvPowerSeries.coeff d Γ) (hsqrt.pow m)
      exact hlim.congr fun ℏ ↦ by rw [coeff_hbarRescale, hm, zpow_natCast]

section PDEPredicates
variable {ι : Type*} [Fintype ι]

/-- Linear functional `gradForm dx dlam (w, v) = dx * w + ∑ k, dlam k * v k` on `ℝ × (ι → ℝ)`. -/
noncomputable def gradForm (dx : ℝ) (dlam : ι → ℝ) : (ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
  dx • ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) +
    ∑ k : ι, dlam k • (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))
/-- Unfolding equality for `gradForm`. -/
theorem gradForm_def (dx : ℝ) (dlam : ι → ℝ) :
    gradForm dx dlam = dx • ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) + ∑ k : ι,
      dlam k • (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) := by
  unfold gradForm; rfl
/-- Pointwise evaluation formula for `gradForm`. -/
@[simp, grind =] theorem gradForm_apply (dx : ℝ) (dlam : ι → ℝ) (v : ℝ × (ι → ℝ)) :
    gradForm dx dlam v = dx * v.1 + ∑ k : ι, dlam k * v.2 k := by
  rw [gradForm_def]; simp [sum_apply, smul_eq_mul]

/-- Smooth multivariable predicate for `\eqref{eq:Tr_Loop_Eq}` on `U`. -/
def SolvesTropicalLoopEq (D : ℝ) (deg : ι → ℕ) (Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ)
    (Γ_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) : Prop :=
  ∀ p ∈ U, HasFDerivAt Γ (gradForm (Γ_φ p) (fun k ↦ Γ_lam k p)) p ∧
    HasDerivAt (fun t ↦ Γ_φ (t, p.2)) (Γ_φφ p) p.1 ∧ Γ_φφ p ≠ 1 ∧
    -D * Γ p - (1 - D / 2) * p.1 * Γ_φ p +
      ∑ k : ι, couplingWeight D (deg k) * p.2 k * Γ_lam k p = (1 - Γ_φφ p)⁻¹ - 1
/-- Unfolding characterization of `SolvesTropicalLoopEq`. -/
theorem SolvesTropicalLoopEq_def (D : ℝ) (deg : ι → ℕ) (Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ)
    (Γ_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) :
    SolvesTropicalLoopEq D deg Γ Γ_φ Γ_φφ Γ_lam U ↔ ∀ p ∈ U,
      HasFDerivAt Γ (gradForm (Γ_φ p) (fun k ↦ Γ_lam k p)) p ∧
      HasDerivAt (fun t ↦ Γ_φ (t, p.2)) (Γ_φφ p) p.1 ∧ Γ_φφ p ≠ 1 ∧
      -D * Γ p - (1 - D / 2) * p.1 * Γ_φ p + ∑ k : ι,
        couplingWeight D (deg k) * p.2 k * Γ_lam k p = (1 - Γ_φφ p)⁻¹ - 1 := Iff.rfl
/-- `@[simp]` characterization of `SolvesTropicalLoopEq`. -/
@[simp, grind =] theorem SolvesTropicalLoopEq_iff (D : ℝ) (deg : ι → ℕ)
    (Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ) (Γ_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) :
    SolvesTropicalLoopEq D deg Γ Γ_φ Γ_φφ Γ_lam U ↔ ∀ p ∈ U,
      HasFDerivAt Γ (gradForm (Γ_φ p) (fun k ↦ Γ_lam k p)) p ∧
      HasDerivAt (fun t ↦ Γ_φ (t, p.2)) (Γ_φφ p) p.1 ∧ Γ_φφ p ≠ 1 ∧
      -D * Γ p - (1 - D / 2) * p.1 * Γ_φ p + ∑ k : ι,
        couplingWeight D (deg k) * p.2 k * Γ_lam k p = (1 - Γ_φφ p)⁻¹ - 1 := Iff.rfl

/-- Smooth multivariable predicate for the tropical free-energy PDE `\eqref{eq:Tr_Loop_Eq_W}`. -/
def SolvesTropicalFreeEnergyEq (D : ℝ) (deg : ι → ℕ) (W W_j W_jj : ℝ × (ι → ℝ) → ℝ)
    (W_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) : Prop :=
  ∀ p ∈ U, HasFDerivAt W (gradForm (W_j p) (fun k ↦ W_lam k p)) p ∧
    HasDerivAt (fun t ↦ W_j (t, p.2)) (W_jj p) p.1 ∧
    ∑ k : ι, couplingWeight D (deg k) * p.2 k * W_lam k p -
      D * W p - (W_j p) ^ 2 + ((D - 2) / 2) * p.1 * W_j p = W_jj p
/-- Unfolding characterization of `SolvesTropicalFreeEnergyEq`. -/
theorem SolvesTropicalFreeEnergyEq_def (D : ℝ) (deg : ι → ℕ) (W W_j W_jj : ℝ × (ι → ℝ) → ℝ)
    (W_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) :
    SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam U ↔ ∀ p ∈ U,
      HasFDerivAt W (gradForm (W_j p) (fun k ↦ W_lam k p)) p ∧
      HasDerivAt (fun t ↦ W_j (t, p.2)) (W_jj p) p.1 ∧ ∑ k : ι,
        couplingWeight D (deg k) * p.2 k * W_lam k p - D * W p - (W_j p) ^ 2 +
        ((D - 2) / 2) * p.1 * W_j p = W_jj p := Iff.rfl
/-- `@[simp]` characterization of `SolvesTropicalFreeEnergyEq`. -/
@[simp, grind =] theorem SolvesTropicalFreeEnergyEq_iff (D : ℝ) (deg : ι → ℕ)
    (W W_j W_jj : ℝ × (ι → ℝ) → ℝ) (W_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) :
    SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam U ↔ ∀ p ∈ U,
      HasFDerivAt W (gradForm (W_j p) (fun k ↦ W_lam k p)) p ∧
      HasDerivAt (fun t ↦ W_j (t, p.2)) (W_jj p) p.1 ∧ ∑ k : ι,
        couplingWeight D (deg k) * p.2 k * W_lam k p - D * W p - (W_j p) ^ 2 +
        ((D - 2) / 2) * p.1 * W_j p = W_jj p := Iff.rfl

/-- Smooth multivariable predicate for the tropical partition-function PDE. -/
def SolvesTropicalPartitionEq (D : ℝ) (deg : ι → ℕ) (Z Z_j Z_jj : ℝ × (ι → ℝ) → ℝ)
    (Z_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) : Prop :=
  ∀ p ∈ U, HasFDerivAt Z (gradForm (Z_j p) (fun k ↦ Z_lam k p)) p ∧
    HasDerivAt (fun t ↦ Z_j (t, p.2)) (Z_jj p) p.1 ∧
    ∑ k : ι, couplingWeight D (deg k) * p.2 k * Z_lam k p -
      D * Z p * Real.log (Z p) + ((D - 2) / 2) * p.1 * Z_j p = Z_jj p
/-- Unfolding characterization of `SolvesTropicalPartitionEq`. -/
theorem SolvesTropicalPartitionEq_def (D : ℝ) (deg : ι → ℕ) (Z Z_j Z_jj : ℝ × (ι → ℝ) → ℝ)
    (Z_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) :
    SolvesTropicalPartitionEq D deg Z Z_j Z_jj Z_lam U ↔ ∀ p ∈ U,
      HasFDerivAt Z (gradForm (Z_j p) (fun k ↦ Z_lam k p)) p ∧
      HasDerivAt (fun t ↦ Z_j (t, p.2)) (Z_jj p) p.1 ∧ ∑ k : ι,
        couplingWeight D (deg k) * p.2 k * Z_lam k p - D * Z p * Real.log (Z p) +
        ((D - 2) / 2) * p.1 * Z_j p = Z_jj p := Iff.rfl
/-- `@[simp]` characterization of `SolvesTropicalPartitionEq`. -/
@[simp, grind =] theorem SolvesTropicalPartitionEq_iff (D : ℝ) (deg : ι → ℕ)
    (Z Z_j Z_jj : ℝ × (ι → ℝ) → ℝ) (Z_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) :
    SolvesTropicalPartitionEq D deg Z Z_j Z_jj Z_lam U ↔ ∀ p ∈ U,
      HasFDerivAt Z (gradForm (Z_j p) (fun k ↦ Z_lam k p)) p ∧
      HasDerivAt (fun t ↦ Z_j (t, p.2)) (Z_jj p) p.1 ∧ ∑ k : ι,
        couplingWeight D (deg k) * p.2 k * Z_lam k p - D * Z p * Real.log (Z p) +
        ((D - 2) / 2) * p.1 * Z_j p = Z_jj p := Iff.rfl

/-! ### Section 2: Legendre transform bridges, `Z = exp W`, and `D = 0` linearization -/

private lemma hasDerivAt_fst_slice {f : ℝ × (ι → ℝ) → ℝ} {dx : ℝ} {dlam : ι → ℝ}
    {p : ℝ × (ι → ℝ)} (hf : HasFDerivAt f (gradForm dx dlam) p) :
    HasDerivAt (fun t ↦ f (t, p.2)) dx p.1 :=
  (hf.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id p.1)
    (hasDerivAt_const p.1 p.2))).congr_deriv (show gradForm dx dlam (1, 0) = dx by simp)

private lemma hasFDerivAt_comp_gradForm {f : ℝ × (ι → ℝ) → ℝ} {g : ℝ → ℝ} {dx dg : ℝ}
    {dlam : ι → ℝ} {p : ℝ × (ι → ℝ)} (hg : HasDerivAt g dg (f p))
    (hf : HasFDerivAt f (gradForm dx dlam) p) :
    HasFDerivAt (fun q ↦ g (f q)) (gradForm (dg * dx) (fun k ↦ dg * dlam k)) p :=
  (hg.comp_hasFDerivAt p hf).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
    simp only [smul_apply, smul_eq_mul, gradForm_apply, mul_add, Finset.mul_sum, mul_assoc])

private noncomputable def legendreJacobianEquiv (L : (ℝ × (ι → ℝ)) →L[ℝ] ℝ) {c : ℝ}
    (hc_eq : 1 + L (1, 0) = c) (hc : c ≠ 0) : (ℝ × (ι → ℝ)) ≃L[ℝ] (ℝ × (ι → ℝ)) :=
  let f₁ := (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) + L).prod (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))
  let f₂ := (c⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) - L.comp
    ((ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))))).prod
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))
  have hsplit (u : ℝ) (v : ι → ℝ) : L (u, v) = u * L (1, 0) + L (0, v) := by
    rw [show (u, v) = u • (1, (0 : ι → ℝ)) + (0, v) by ext <;> simp, map_add, map_smul,
      smul_eq_mul]
  ContinuousLinearEquiv.equivOfInverse f₁ f₂
    (fun ⟨u, v⟩ ↦ Prod.ext (by
      change c⁻¹ * (u + L (u, v) - L (0, v)) = u; rw [hsplit u v]
      rw [show u + (u * L (1, 0) + L (0, v)) - L (0, v) = c * u by rw [← hc_eq]; ring,
        inv_mul_cancel_left₀ hc]) rfl)
    (fun ⟨w, v⟩ ↦ Prod.ext (by
      change c⁻¹ * (w - L (0, v)) + L (c⁻¹ * (w - L (0, v)), v) = w
      set u := c⁻¹ * (w - L (0, v)); rw [hsplit u v, ← add_assoc]
      rw [show u + u * L (1, 0) = c * u by rw [← hc_eq]; ring, mul_inv_cancel_left₀ hc,
        sub_add_cancel]) rfl)

/-- Multivariable Legendre transform derivative identities (`∂_φ Γ = ∂_j W`,
`∂_φ^2 Γ = 1 - (1 + ∂_j^2 W)⁻¹`, and the implicit coupling identity `∂_{λ_k} Γ = ∂_{λ_k} W`). -/
theorem legendreTransform_derivatives [DecidableEq ι]
    {W W_j W_jj Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ} {W_lam Γ_lam : ι → ℝ × (ι → ℝ) → ℝ}
    {J : ℝ × (ι → ℝ) → ℝ} {U V : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hJ_cont : ContinuousOn J U) (hJ_mem : ∀ p ∈ U, (J p, p.2) ∈ V)
    (hJ_inv : ∀ p ∈ U, J p + W_j (J p, p.2) = p.1)
    (hW_fderiv : ∀ q ∈ V, HasFDerivAt W (gradForm (W_j q) (fun k ↦ W_lam k q)) q)
    (hW_deriv2 : ∀ q ∈ V, HasDerivAt (fun t ↦ W_j (t, q.2)) (W_jj q) q.1)
    (hWj_diff : ∀ p ∈ U, DifferentiableAt ℝ W_j (J p, p.2))
    (hWjj_ne : ∀ p ∈ U, 1 + W_jj (J p, p.2) ≠ 0)
    (hΓ_eq : ∀ p ∈ U, Γ p = W (J p, p.2) + (1 / 2 : ℝ) * (W_j (J p, p.2)) ^ 2)
    (hΓ_φ_eq : ∀ p ∈ U, Γ_φ p = W_j (J p, p.2))
    (hΓ_φφ_eq : ∀ p ∈ U, Γ_φφ p = 1 - (1 + W_jj (J p, p.2))⁻¹)
    (hΓ_lam_eq : ∀ k, ∀ p ∈ U, Γ_lam k p = W_lam k (J p, p.2))
    {p : ℝ × (ι → ℝ)} (hp : p ∈ U) :
    HasFDerivAt Γ (gradForm (Γ_φ p) (fun k ↦ Γ_lam k p)) p ∧
    HasDerivAt (fun t ↦ Γ (t, p.2)) (W_j (J p, p.2)) p.1 ∧
    (∀ k, HasDerivAt (fun r ↦ Γ (p.1, Function.update p.2 k r)) (W_lam k (J p, p.2)) (p.2 k)) ∧
    HasDerivAt (fun t ↦ Γ_φ (t, p.2)) (Γ_φφ p) p.1 ∧ Γ_φφ p ≠ 1 := by
  let Ψ : (ℝ × (ι → ℝ)) → (ℝ × (ι → ℝ)) := fun q ↦ (J q, q.2); let q := Ψ p
  have hq : q ∈ V := hJ_mem p hp; have hL := (hWj_diff p hp).hasFDerivAt
  have hL10 : fderiv ℝ W_j q (1, 0) = W_jj q := (hL.comp_hasDerivAt q.1
    (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))).unique (hW_deriv2 q hq)
  let E := legendreJacobianEquiv (fderiv ℝ W_j q) (by rw [hL10]) (hWjj_ne p hp)
  have hΨ_fderiv : HasFDerivAt Ψ (E.symm : (ℝ × (ι → ℝ)) →L[ℝ] (ℝ × (ι → ℝ))) p :=
    (HasFDerivAt.prodMk (hasFDerivAt_fst.add hL) hasFDerivAt_snd).of_local_left_inverse
      ((hJ_cont.continuousAt (hU.mem_nhds hp)).prodMk continuousAt_snd)
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun y hy ↦ Prod.ext (hJ_inv y hy) rfl)
  have hWj_comp := hL.comp p hΨ_fderiv
  have hWj2 : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (W_j (Ψ y)) ^ 2)
      (W_j q • ((fderiv ℝ W_j q).comp (E.symm : _ →L[ℝ] _))) p :=
    ((hWj_comp.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [two_smul]; ring)
  have hder_eq : (gradForm (W_j q) (fun k ↦ W_lam k q)).comp (E.symm : _ →L[ℝ] _) +
      W_j q • ((fderiv ℝ W_j q).comp (E.symm : _ →L[ℝ] _)) =
      gradForm (Γ_φ p) (fun k ↦ Γ_lam k p) := ContinuousLinearMap.ext fun v ↦ by
    have h1 : (E.symm v).1 + fderiv ℝ W_j q (E.symm v) = v.1 :=
      congrArg Prod.fst (E.apply_symm_apply v)
    have h2 : (E.symm v).2 = v.2 := by
      have hs := congrArg Prod.snd (E.apply_symm_apply v); exact hs
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_apply, smul_eq_mul, gradForm_apply, show q = (J p, p.2) from rfl, hΓ_φ_eq p hp,
      hΓ_lam_eq _ p hp]
    rw [h2]; linear_combination (W_j (J p, p.2)) * h1
  have hΓ_fderiv : HasFDerivAt Γ (gradForm (Γ_φ p) (fun k ↦ Γ_lam k p)) p :=
    ((((hW_fderiv q hq).comp p hΨ_fderiv).add hWj2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun y hy ↦ hΓ_eq y hy)).congr_fderiv hder_eq
  have hslice_lam (k : ι) :
      HasDerivAt (fun r ↦ Γ (p.1, Function.update p.2 k r)) (W_lam k q) (p.2 k) := by
    have hpi : HasDerivAt (fun r ↦ Function.update p.2 k r) (Pi.single k 1) (p.2 k) :=
      hasDerivAt_pi.mpr fun j ↦ by
        by_cases hj : j = k
        · subst hj; convert hasDerivAt_id (p.2 j) <;> simp
        · simpa [hj] using hasDerivAt_const (p.2 k) (p.2 j)
    refine ((by simpa [Function.update_eq_self] using hΓ_fderiv :
        HasFDerivAt Γ _ (p.1, Function.update p.2 k (p.2 k))).comp_hasDerivAt (p.2 k)
      (HasDerivAt.prodMk (hasDerivAt_const _ _) hpi)).congr_deriv ?_
    simp [gradForm_apply, hΓ_lam_eq k p hp, Pi.single_apply, q, Ψ]
  have hval : (fderiv ℝ W_j q) (E.symm (1, 0)) = Γ_φφ p := by
    have hsym := E.apply_symm_apply ((1 : ℝ), (0 : ι → ℝ))
    have h1 : (E.symm (1, 0)).1 + fderiv ℝ W_j q (E.symm (1, 0)) = 1 := congrArg Prod.fst hsym
    have h2 : (E.symm (1, 0)).2 = 0 := congrArg Prod.snd hsym
    have hLval : fderiv ℝ W_j q (E.symm (1, 0)) = (E.symm (1, 0)).1 * W_jj q := by
      conv_lhs => rw [show E.symm (1, 0) = (E.symm (1, 0)).1 • ((1 : ℝ), (0 : ι → ℝ)) by
        ext <;> simp [h2]]
      rw [map_smul, smul_eq_mul, hL10]
    have hinv : (E.symm (1, 0)).1 = (1 + W_jj q)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
    rw [eq_sub_of_add_eq' h1, hinv, hΓ_φφ_eq p hp]
  refine ⟨hΓ_fderiv, hΓ_φ_eq p hp ▸ hasDerivAt_fst_slice hΓ_fderiv, hslice_lam, ?_,
    fun h1 ↦ inv_ne_zero (hWjj_ne p hp) (by rw [hΓ_φφ_eq p hp] at h1; linarith)⟩
  refine ((hWj_comp.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id p.1)
    (hasDerivAt_const p.1 p.2))).congr_deriv (by simpa using hval)).congr_of_eventuallyEq ?_
  exact (((continuousAt_id (x := p.1)).prodMk continuousAt_const).eventually
    (hU.mem_nhds hp)).mono fun t ht ↦ hΓ_φ_eq (t, p.2) ht

/-- Pointwise Legendre-transform PDE equivalence between `\eqref{eq:Tr_Loop_Eq}` and
`\eqref{eq:Tr_Loop_Eq_W}`. -/
theorem tropicalLoopEq_iff_tropicalFreeEnergyEq_at (D : ℝ) (deg : ι → ℕ)
    {W W_j W_jj Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ} {W_lam Γ_lam : ι → ℝ × (ι → ℝ) → ℝ}
    {J : ℝ × (ι → ℝ) → ℝ} {p : ℝ × (ι → ℝ)}
    (hJ_inv : J p + W_j (J p, p.2) = p.1)
    (hΓ_eq : Γ p = W (J p, p.2) + (1 / 2 : ℝ) * (W_j (J p, p.2)) ^ 2)
    (hΓ_φ_eq : Γ_φ p = W_j (J p, p.2)) (hΓ_φφ_eq : Γ_φφ p = 1 - (1 + W_jj (J p, p.2))⁻¹)
    (hΓ_lam_eq : ∀ k, Γ_lam k p = W_lam k (J p, p.2)) :
    (-D * Γ p - (1 - D / 2) * p.1 * Γ_φ p +
        ∑ k : ι, couplingWeight D (deg k) * p.2 k * Γ_lam k p = (1 - Γ_φφ p)⁻¹ - 1) ↔
      (∑ k : ι, couplingWeight D (deg k) * p.2 k * W_lam k (J p, p.2) -
        D * W (J p, p.2) - (W_j (J p, p.2)) ^ 2 +
        ((D - 2) / 2) * J p * W_j (J p, p.2) = W_jj (J p, p.2)) := by
  rw [hΓ_eq, hΓ_φ_eq, hΓ_φφ_eq, show 1 - (1 - (1 + W_jj (J p, p.2))⁻¹) =
    (1 + W_jj (J p, p.2))⁻¹ by ring, inv_inv]
  simp_rw [hΓ_lam_eq]; rw [← hJ_inv]; constructor <;> intro h <;> linear_combination h

/-- Full Legendre bridge from `SolvesTropicalFreeEnergyEq` to `SolvesTropicalLoopEq`. -/
theorem tropicalLoopEq_of_tropicalFreeEnergyEq (D : ℝ) (deg : ι → ℕ)
    {W W_j W_jj Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ} {W_lam Γ_lam : ι → ℝ × (ι → ℝ) → ℝ}
    {J : ℝ × (ι → ℝ) → ℝ} {U V : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hW : SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam V)
    (hJ_cont : ContinuousOn J U) (hJ_mem : ∀ p ∈ U, (J p, p.2) ∈ V)
    (hJ_inv : ∀ p ∈ U, J p + W_j (J p, p.2) = p.1)
    (hWj_diff : ∀ p ∈ U, DifferentiableAt ℝ W_j (J p, p.2))
    (hWjj_ne : ∀ p ∈ U, 1 + W_jj (J p, p.2) ≠ 0)
    (hΓ_eq : ∀ p ∈ U, Γ p = W (J p, p.2) + (1 / 2 : ℝ) * (W_j (J p, p.2)) ^ 2)
    (hΓ_φ_eq : ∀ p ∈ U, Γ_φ p = W_j (J p, p.2))
    (hΓ_φφ_eq : ∀ p ∈ U, Γ_φφ p = 1 - (1 + W_jj (J p, p.2))⁻¹)
    (hΓ_lam_eq : ∀ k, ∀ p ∈ U, Γ_lam k p = W_lam k (J p, p.2)) :
    SolvesTropicalLoopEq D deg Γ Γ_φ Γ_φφ Γ_lam U := by
  rw [SolvesTropicalLoopEq_iff]; intro p hp
  have hder := @legendreTransform_derivatives ι _ (Classical.decEq ι) W W_j W_jj Γ Γ_φ Γ_φφ
    W_lam Γ_lam J U V hU hJ_cont hJ_mem hJ_inv (fun q hq ↦ (hW q hq).1)
    (fun q hq ↦ (hW q hq).2.1) hWj_diff hWjj_ne hΓ_eq hΓ_φ_eq hΓ_φφ_eq hΓ_lam_eq p hp
  exact ⟨hder.1, hder.2.2.2.1, hder.2.2.2.2, (tropicalLoopEq_iff_tropicalFreeEnergyEq_at D deg
    (hJ_inv p hp) (hΓ_eq p hp) (hΓ_φ_eq p hp) (hΓ_φφ_eq p hp) (fun k ↦ hΓ_lam_eq k p hp)).mpr
    (hW (J p, p.2) (hJ_mem p hp)).2.2⟩

/-- Domain-level Legendre equivalence between `SolvesTropicalLoopEq` and
`SolvesTropicalFreeEnergyEq` when the forward and inverse Legendre maps invert between `U`/`V`. -/
theorem tropicalLoopEq_iff_tropicalFreeEnergyEq (D : ℝ) (deg : ι → ℕ)
    {W W_j W_jj Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ} {W_lam Γ_lam : ι → ℝ × (ι → ℝ) → ℝ}
    {J : ℝ × (ι → ℝ) → ℝ} {U V : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hJ_cont : ContinuousOn J U) (hJ_mem : ∀ p ∈ U, (J p, p.2) ∈ V)
    (hJ_inv : ∀ p ∈ U, J p + W_j (J p, p.2) = p.1)
    (hΦ_mem : ∀ q ∈ V, (q.1 + W_j q, q.2) ∈ U) (hΦ_inv : ∀ q ∈ V, J (q.1 + W_j q, q.2) = q.1)
    (hW_fderiv : ∀ q ∈ V, HasFDerivAt W (gradForm (W_j q) (fun k ↦ W_lam k q)) q)
    (hW_deriv2 : ∀ q ∈ V, HasDerivAt (fun t ↦ W_j (t, q.2)) (W_jj q) q.1)
    (hWj_diff : ∀ p ∈ U, DifferentiableAt ℝ W_j (J p, p.2))
    (hWjj_ne : ∀ p ∈ U, 1 + W_jj (J p, p.2) ≠ 0)
    (hΓ_eq : ∀ p ∈ U, Γ p = W (J p, p.2) + (1 / 2 : ℝ) * (W_j (J p, p.2)) ^ 2)
    (hΓ_φ_eq : ∀ p ∈ U, Γ_φ p = W_j (J p, p.2))
    (hΓ_φφ_eq : ∀ p ∈ U, Γ_φφ p = 1 - (1 + W_jj (J p, p.2))⁻¹)
    (hΓ_lam_eq : ∀ k, ∀ p ∈ U, Γ_lam k p = W_lam k (J p, p.2)) :
    SolvesTropicalLoopEq D deg Γ Γ_φ Γ_φφ Γ_lam U ↔
      SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam V := by
  refine ⟨fun hΓ ↦ ?_, fun hW ↦ tropicalLoopEq_of_tropicalFreeEnergyEq D deg hU hW hJ_cont
    hJ_mem hJ_inv hWj_diff hWjj_ne hΓ_eq hΓ_φ_eq hΓ_φφ_eq hΓ_lam_eq⟩
  rw [SolvesTropicalFreeEnergyEq_iff]; intro q hq
  let p := (q.1 + W_j q, q.2); have hp : p ∈ U := hΦ_mem q hq
  have hiff := (tropicalLoopEq_iff_tropicalFreeEnergyEq_at D deg (hJ_inv p hp) (hΓ_eq p hp)
    (hΓ_φ_eq p hp) (hΓ_φφ_eq p hp) (fun k ↦ hΓ_lam_eq k p hp)).mp (hΓ p hp).2.2.2
  rw [hΦ_inv q hq] at hiff; exact ⟨hW_fderiv q hq, hW_deriv2 q hq, hiff⟩

/-- Passing from `W` to `Z = exp W` maps `SolvesTropicalFreeEnergyEq` to
`SolvesTropicalPartitionEq`. -/
theorem tropicalPartitionEq_of_tropicalFreeEnergyEq (D : ℝ) (deg : ι → ℕ)
    {W W_j W_jj Z Z_j Z_jj : ℝ × (ι → ℝ) → ℝ} {W_lam Z_lam : ι → ℝ × (ι → ℝ) → ℝ}
    {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hW : SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam U)
    (hZ_eq : ∀ p ∈ U, Z p = Real.exp (W p)) (hZ_j_eq : ∀ p ∈ U, Z_j p = Z p * W_j p)
    (hZ_jj_eq : ∀ p ∈ U, Z_jj p = Z p * (W_jj p + (W_j p) ^ 2))
    (hZ_lam_eq : ∀ k, ∀ p ∈ U, Z_lam k p = Z p * W_lam k p) :
    SolvesTropicalPartitionEq D deg Z Z_j Z_jj Z_lam U := by
  rw [SolvesTropicalPartitionEq_iff]; intro p hp; obtain ⟨hWf, hWd2, hpde⟩ := hW p hp
  have hZ_exp : HasFDerivAt (fun q ↦ Real.exp (W q))
      (gradForm (Z_j p) (fun k ↦ Z_lam k p)) p := by
    convert hasFDerivAt_comp_gradForm (Real.hasDerivAt_exp (W p)) hWf using 2 <;>
      simp [hZ_eq p hp, hZ_j_eq p hp, hZ_lam_eq _ p hp]
  have hZ_fderiv := hZ_exp.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hZ_eq q hq)
  have hZj_ev := (((continuousAt_id (x := p.1)).prodMk continuousAt_const).eventually
    (hU.mem_nhds hp)).mono fun t ht ↦ hZ_j_eq (t, p.2) ht
  refine ⟨hZ_fderiv, (((hasDerivAt_fst_slice hZ_fderiv).mul hWd2).congr_of_eventuallyEq
    hZj_ev).congr_deriv (by rw [hZ_jj_eq p hp, hZ_j_eq p hp]; ring), ?_⟩
  simp_rw [hZ_lam_eq _ p hp, hZ_j_eq p hp, hZ_jj_eq p hp]; rw [hZ_eq p hp, Real.log_exp]
  have hsum : ∑ k : ι, couplingWeight D (deg k) * p.2 k * (Real.exp (W p) * W_lam k p) =
      Real.exp (W p) * ∑ k : ι, couplingWeight D (deg k) * p.2 k * W_lam k p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; linear_combination Real.exp (W p) * hpde

/-- Conversely, for positive `Z`, passing to `W = log Z` recovers `SolvesTropicalFreeEnergyEq`. -/
theorem tropicalFreeEnergyEq_of_tropicalPartitionEq (D : ℝ) (deg : ι → ℕ)
    {Z Z_j Z_jj W W_j W_jj : ℝ × (ι → ℝ) → ℝ} {Z_lam W_lam : ι → ℝ × (ι → ℝ) → ℝ}
    {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hZ : SolvesTropicalPartitionEq D deg Z Z_j Z_jj Z_lam U) (hZ_pos : ∀ p ∈ U, 0 < Z p)
    (hW_eq : ∀ p ∈ U, W p = Real.log (Z p)) (hW_j_eq : ∀ p ∈ U, W_j p = Z_j p / Z p)
    (hW_jj_eq : ∀ p ∈ U, W_jj p = Z_jj p / Z p - (Z_j p / Z p) ^ 2)
    (hW_lam_eq : ∀ k, ∀ p ∈ U, W_lam k p = Z_lam k p / Z p) :
    SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam U := by
  rw [SolvesTropicalFreeEnergyEq_iff]; intro p hp
  obtain ⟨hZf, hZd2, hpde⟩ := hZ p hp; have hZp := hZ_pos p hp
  have hW_log : HasFDerivAt (fun q ↦ Real.log (Z q))
      (gradForm (W_j p) (fun k ↦ W_lam k p)) p := by
    convert hasFDerivAt_comp_gradForm (Real.hasDerivAt_log hZp.ne') hZf using 2 <;>
      simp [hW_j_eq p hp, hW_lam_eq _ p hp, div_eq_inv_mul]
  have hW_fderiv := hW_log.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hW_eq q hq)
  have hWj_ev := (((continuousAt_id (x := p.1)).prodMk continuousAt_const).eventually
    (hU.mem_nhds hp)).mono fun t ht ↦ hW_j_eq (t, p.2) ht
  refine ⟨hW_fderiv, ((hZd2.div (hasDerivAt_fst_slice hZf) hZp.ne').congr_of_eventuallyEq
    hWj_ev).congr_deriv (by rw [hW_jj_eq p hp]; field_simp [hZp.ne']), ?_⟩
  simp_rw [hW_lam_eq _ p hp]; rw [hW_eq p hp, hW_j_eq p hp, hW_jj_eq p hp]
  have hsum : ∑ k : ι, couplingWeight D (deg k) * p.2 k * (Z_lam k p / Z p) =
      (∑ k : ι, couplingWeight D (deg k) * p.2 k * Z_lam k p) / Z p := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; have hdiv := congrArg (· / Z p) hpde
  field_simp [hZp.ne'] at hdiv ⊢; linear_combination Z p * hdiv

/-- Equivalence between `SolvesTropicalPartitionEq` and `SolvesTropicalFreeEnergyEq` under
`Z = exp W`. -/
theorem tropicalPartitionEq_iff_tropicalFreeEnergyEq (D : ℝ) (deg : ι → ℕ)
    {W W_j W_jj Z Z_j Z_jj : ℝ × (ι → ℝ) → ℝ} {W_lam Z_lam : ι → ℝ × (ι → ℝ) → ℝ}
    {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hZ_eq : ∀ p ∈ U, Z p = Real.exp (W p)) (hZ_j_eq : ∀ p ∈ U, Z_j p = Z p * W_j p)
    (hZ_jj_eq : ∀ p ∈ U, Z_jj p = Z p * (W_jj p + (W_j p) ^ 2))
    (hZ_lam_eq : ∀ k, ∀ p ∈ U, Z_lam k p = Z p * W_lam k p) :
    SolvesTropicalPartitionEq D deg Z Z_j Z_jj Z_lam U ↔
      SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam U := by
  refine ⟨fun hZ ↦ ?_, fun hW ↦
    tropicalPartitionEq_of_tropicalFreeEnergyEq D deg hU hW hZ_eq hZ_j_eq hZ_jj_eq hZ_lam_eq⟩
  have hpos : ∀ p ∈ U, 0 < Z p := fun p hp ↦ by rw [hZ_eq p hp]; exact Real.exp_pos _
  exact tropicalFreeEnergyEq_of_tropicalPartitionEq D deg hU hZ hpos
    (fun p hp ↦ by rw [hZ_eq p hp, Real.log_exp])
    (fun p hp ↦ by rw [hZ_j_eq p hp]; field_simp [(hpos p hp).ne'])
    (fun p hp ↦ by rw [hZ_jj_eq p hp, hZ_j_eq p hp]; field_simp [(hpos p hp).ne']; ring)
    (fun k p hp ↦ by rw [hZ_lam_eq k p hp]; field_simp [(hpos p hp).ne'])

/-- `D = 0` linearization: `SolvesTropicalPartitionEq 0` reduces to the linear `0`-D QFT PDE. -/
theorem SolvesTropicalPartitionEq_zero_iff (deg : ι → ℕ)
    (Z Z_j Z_jj : ℝ × (ι → ℝ) → ℝ) (Z_lam : ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) :
    SolvesTropicalPartitionEq 0 deg Z Z_j Z_jj Z_lam U ↔
      ∀ p ∈ U, HasFDerivAt Z (gradForm (Z_j p) (fun k ↦ Z_lam k p)) p ∧
        HasDerivAt (fun t ↦ Z_j (t, p.2)) (Z_jj p) p.1 ∧
        ∑ k : ι, (deg k : ℝ) * p.2 k * Z_lam k p - p.1 * Z_j p = Z_jj p := by
  rw [SolvesTropicalPartitionEq_iff]
  refine forall₂_congr fun p _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [couplingWeight_zero_dim, zero_mul, sub_zero]; norm_num [sub_eq_add_neg]

end PDEPredicates

/-- Nontrivial witness for `D = 0`: `Z(j, λ) = λ_0 (j^2 + 1)` with `deg 0 = 2`. -/
theorem tropicalPartitionEq_zero_witness :
    let deg : Fin 1 → ℕ := fun _ ↦ 2
    let Z : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ p.2 0 * (p.1 ^ 2 + 1)
    let Z_j : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ 2 * p.2 0 * p.1
    let Z_jj : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ 2 * p.2 0
    let Z_lam : Fin 1 → ℝ × (Fin 1 → ℝ) → ℝ := fun _ p ↦ p.1 ^ 2 + 1
    SolvesTropicalPartitionEq 0 deg Z Z_j Z_jj Z_lam Set.univ := by
  rw [SolvesTropicalPartitionEq_zero_iff]; intro ⟨j, lam⟩ _
  refine ⟨?_, by simpa using ((hasDerivAt_id j).const_mul (2 * lam 0)).congr_deriv (by ring),
    by simp; ring⟩
  have hf1 : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))) (j, lam) :=
    ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))).hasFDerivAt
  have hf2 : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ p.1 ^ 2 + 1)
      ((2 * j) • ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)) (j, lam) :=
    ((((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Fin 1 → ℝ) (p := (j, lam))).pow 2).add_const
      (1 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  exact (hf1.mul hf2).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
    simp [gradForm_apply]; ring)

/-- Open-domain `D = 2` witnesses (`0 < λ_0 < 1`, `deg 0 = 4`) for `SolvesTropicalLoopEq 2`,
`SolvesTropicalFreeEnergyEq 2`, and `SolvesTropicalPartitionEq 2`. -/
theorem tropicalLoopEq_two_witnesses :
    let deg : Fin 1 → ℕ := fun _ ↦ 4
    let U : Set (ℝ × (Fin 1 → ℝ)) := {p | 0 < p.2 0 ∧ p.2 0 < 1}
    let Γ : ℝ × (Fin 1 → ℝ) → ℝ :=
      fun p ↦ p.2 0 * p.1 ^ 2 / 2 + (p.2 0 / 2) * Real.log (p.2 0 / (1 - p.2 0))
    let Γ_φ : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ p.2 0 * p.1
    let Γ_φφ : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ p.2 0
    let Γ_lam : Fin 1 → ℝ × (Fin 1 → ℝ) → ℝ :=
      fun _ p ↦ p.1 ^ 2 / 2 + (1 / 2 : ℝ) * Real.log (p.2 0 / (1 - p.2 0)) +
        1 / (2 * (1 - p.2 0))
    let W : ℝ × (Fin 1 → ℝ) → ℝ :=
      fun p ↦ (p.2 0 / (2 * (1 - p.2 0))) * p.1 ^ 2 +
        (p.2 0 / 2) * Real.log (p.2 0 / (1 - p.2 0))
    let W_j : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ (p.2 0 / (1 - p.2 0)) * p.1
    let W_jj : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ p.2 0 / (1 - p.2 0)
    let W_lam : Fin 1 → ℝ × (Fin 1 → ℝ) → ℝ :=
      fun _ p ↦ p.1 ^ 2 / (2 * (1 - p.2 0) ^ 2) +
        (1 / 2 : ℝ) * Real.log (p.2 0 / (1 - p.2 0)) + 1 / (2 * (1 - p.2 0))
    let Z : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ Real.exp (W p)
    let Z_j : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ Z p * W_j p
    let Z_jj : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ Z p * (W_jj p + (W_j p) ^ 2)
    let Z_lam : Fin 1 → ℝ × (Fin 1 → ℝ) → ℝ := fun k p ↦ Z p * W_lam k p
    IsOpen U ∧
      SolvesTropicalLoopEq 2 deg Γ Γ_φ Γ_φφ Γ_lam U ∧
      SolvesTropicalFreeEnergyEq 2 deg W W_j W_jj W_lam U ∧
      SolvesTropicalPartitionEq 2 deg Z Z_j Z_jj Z_lam U := by
  intro deg U Γ Γ_φ Γ_φφ Γ_lam W W_j W_jj W_lam Z Z_j Z_jj Z_lam
  have hU : IsOpen U := by
    have hcont : Continuous fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0 :=
      (continuous_apply 0).comp continuous_snd
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hlog : ∀ l : ℝ, 0 < l → l < 1 →
      HasDerivAt (fun x : ℝ ↦ (x / 2) * Real.log (x / (1 - x)))
        ((1 / 2 : ℝ) * Real.log (l / (1 - l)) + 1 / (2 * (1 - l))) l := by
    intro l hl0 hl1
    have h1l : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.ne'
    have hdiv_ne : l / (1 - l) ≠ 0 := div_ne_zero hl0.ne' h1l
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - l) ^ 2) l := by
      refine ((hasDerivAt_id l).div ((hasDerivAt_const l (1 : ℝ)).sub (hasDerivAt_id l))
        h1l).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]; field_simp [h1l]; ring
    have hln : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (1 / (l * (1 - l))) l := by
      refine (hdiv.log hdiv_ne).congr_deriv ?_
      field_simp [hl0.ne', h1l]
    refine (((hasDerivAt_id l).div_const 2).mul hln).congr_deriv ?_
    simp only [id_eq]; field_simp [hl0.ne', h1l]
  have hW : SolvesTropicalFreeEnergyEq 2 deg W W_j W_jj W_lam U := by
    rw [SolvesTropicalFreeEnergyEq_iff]; intro ⟨j, lam⟩ ⟨hl0, hl1⟩
    have h1l : 1 - lam 0 ≠ 0 := sub_ne_zero.mpr hl1.ne'
    have hf_j : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ p.1)
        (ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)) (j, lam) := hasFDerivAt_fst
    have hf_l : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0)
        ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))) (j, lam) :=
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))).hasFDerivAt
    have hc : HasDerivAt (fun x : ℝ ↦ x / (2 * (1 - x))) (1 / (2 * (1 - lam 0) ^ 2)) (lam 0) := by
      refine ((hasDerivAt_id (lam 0)).div ((hasDerivAt_const (lam 0) (1 : ℝ)).sub
        (hasDerivAt_id (lam 0)) |>.const_mul 2) (mul_ne_zero two_ne_zero h1l)).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]; field_simp [h1l]; ring
    have hterm1 : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ (p.2 0 / (2 * (1 - p.2 0))) * p.1 ^ 2)
        ((lam 0 / (1 - lam 0) * j) • ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ) +
          (j ^ 2 / (2 * (1 - lam 0) ^ 2)) •
            ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))))
        (j, lam) := by
      refine ((hc.comp_hasFDerivAt (j, lam) hf_l).mul (hf_j.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
      simp [smul_eq_mul]; field_simp [h1l]
    have hterm2 : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦
          (p.2 0 / 2) * Real.log (p.2 0 / (1 - p.2 0)))
        (((1 / 2 : ℝ) * Real.log (lam 0 / (1 - lam 0)) + 1 / (2 * (1 - lam 0))) •
          ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))))
        (j, lam) :=
      ((hlog (lam 0) hl0 hl1).comp_hasFDerivAt (j, lam) hf_l).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [smul_eq_mul])
    refine ⟨(hterm1.add hterm2).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_),
      by simpa using ((hasDerivAt_id j).const_mul (lam 0 / (1 - lam 0))).congr_deriv (by ring),
      ?_⟩
    · simp [gradForm_apply, W_j, W_lam]; ring
    · simp only [Fin.sum_univ_one, couplingWeight_apply, deg, W, W_j, W_jj, W_lam]
      field_simp [h1l]; ring
  refine ⟨hU, ?_, hW, ?_⟩
  · rw [SolvesTropicalLoopEq_iff]; intro ⟨j, lam⟩ ⟨hl0, hl1⟩
    have h1l : 1 - lam 0 ≠ 0 := sub_ne_zero.mpr hl1.ne'
    have hf_j : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ p.1)
        (ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)) (j, lam) := hasFDerivAt_fst
    have hf_l : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0)
        ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))) (j, lam) :=
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))).hasFDerivAt
    have hterm1 : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0 * p.1 ^ 2 / 2)
        ((lam 0 * j) • ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ) +
          (j ^ 2 / 2) •
            ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))))
        (j, lam) := by
      refine (((hf_l.mul (hf_j.pow 2)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ by dsimp; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
      simp [smul_eq_mul]; ring
    have hterm2 : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) ↦
          (p.2 0 / 2) * Real.log (p.2 0 / (1 - p.2 0)))
        (((1 / 2 : ℝ) * Real.log (lam 0 / (1 - lam 0)) + 1 / (2 * (1 - lam 0))) •
          ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))))
        (j, lam) :=
      ((hlog (lam 0) hl0 hl1).comp_hasFDerivAt (j, lam) hf_l).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [smul_eq_mul])
    refine ⟨(hterm1.add hterm2).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_),
      by simpa using ((hasDerivAt_id j).const_mul (lam 0)).congr_deriv (by ring),
      hl1.ne, ?_⟩
    · simp [gradForm_apply, Γ_φ, Γ_lam]; ring
    · simp only [Fin.sum_univ_one, couplingWeight_apply, deg, Γ, Γ_φ, Γ_φφ, Γ_lam]
      field_simp [h1l]; ring
  · exact tropicalPartitionEq_of_tropicalFreeEnergyEq 2 deg hU hW (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-! ### Section 3: Schwinger parametric IR divergence and massive convergence -/

/-- Schwinger-parametric propagator integrand `α^{ξ(1 - D/2) - 1} exp(-x^2/(4α) - α m_0^2)`. -/
noncomputable def schwingerIntegrand (D ξ m0sq xsq α : ℝ) : ℝ :=
  α ^ (ξ * (1 - D / 2) - 1) * Real.exp (-xsq / (4 * α) - α * m0sq)
/-- Unfolding equality for `schwingerIntegrand`. -/
theorem schwingerIntegrand_def (D ξ m0sq xsq : ℝ) : schwingerIntegrand D ξ m0sq xsq =
    fun α ↦ α ^ (ξ * (1 - D / 2) - 1) * Real.exp (-xsq / (4 * α) - α * m0sq) := by
  unfold schwingerIntegrand; rfl
/-- Pointwise evaluation formula for `schwingerIntegrand`. -/
@[simp, grind =] theorem schwingerIntegrand_apply (D ξ m0sq xsq α : ℝ) :
    schwingerIntegrand D ξ m0sq xsq α =
      α ^ (ξ * (1 - D / 2) - 1) * Real.exp (-xsq / (4 * α) - α * m0sq) := by
  unfold schwingerIntegrand; rfl
/-- At `D = 2`, `schwingerIntegrand 2 ξ m0sq xsq α` loses all `ξ`-dependence. -/
theorem schwingerIntegrand_two (ξ m0sq xsq α : ℝ) :
    schwingerIntegrand 2 ξ m0sq xsq α = α ^ (-1 : ℝ) * Real.exp (-xsq / (4 * α) - α * m0sq) := by
  rw [schwingerIntegrand_apply, show ξ * (1 - (2 : ℝ) / 2) - 1 = -1 by ring]

/-- Massless IR divergence on `[1, ∞)` for `m0sq = 0`, `D ≤ 2`, `0 < ξ`, and `0 ≤ xsq`. -/
theorem not_integrableOn_schwinger_Ici_one {D ξ xsq : ℝ} (hD : D ≤ 2) (hξ : 0 < ξ)
    (hx : 0 ≤ xsq) : ¬ IntegrableOn (schwingerIntegrand D ξ 0 xsq) (Ici 1) := by
  intro hint
  have hpow : IntegrableOn (fun α : ℝ ↦ Real.exp (-xsq / 4) * α ^ (-1 : ℝ)) (Ioi 1) := by
    refine (hint.mono_set Ioi_subset_Ici_self).mono'
      ((measurable_const.mul (measurable_id.pow_const (-1))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 1 < α)
    have hα0 : 0 < α := zero_lt_one.trans hα
    have hexp_le : -xsq / 4 ≤ -xsq / (4 * α) - α * 0 := by
      rw [mul_zero, sub_zero, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hx (by positivity) (by nlinarith)
    rw [Real.norm_of_nonneg (by positivity), schwingerIntegrand_apply, mul_comm (Real.exp _)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hα.le (by nlinarith))
      (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ)) (IntegrableOn.congr_fun
    (hpow.const_mul (Real.exp (xsq / 4))) (fun α _ ↦ by
      rw [← mul_assoc, ← Real.exp_add, show xsq / 4 + -xsq / 4 = 0 by ring, Real.exp_zero,
        one_mul]) measurableSet_Ioi)

/-- Massless IR divergence on `(0, ∞)` for `m0sq = 0`, `D ≤ 2`, `0 < ξ`, `0 ≤ xsq`. -/
theorem not_integrableOn_schwinger_Ioi_zero {D ξ xsq : ℝ} (hD : D ≤ 2) (hξ : 0 < ξ)
    (hx : 0 ≤ xsq) : ¬ IntegrableOn (schwingerIntegrand D ξ 0 xsq) (Ioi 0) :=
  fun h ↦ not_integrableOn_schwinger_Ici_one hD hξ hx (h.mono_set (Set.Ici_subset_Ioi.mpr one_pos))

/-- Massless position-space IR divergence at `xsq = x ^ 2`. -/
theorem not_integrableOn_schwinger_sq_Ioi_zero {D ξ : ℝ} (hD : D ≤ 2) (hξ : 0 < ξ) (x : ℝ) :
    ¬ IntegrableOn (schwingerIntegrand D ξ 0 (x ^ 2)) (Ioi 0) :=
  not_integrableOn_schwinger_Ioi_zero hD hξ (sq_nonneg x)

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul_pos {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun α : ℝ ↦ α ^ (s - 1) * Real.exp (-(c * α))) (Ioi 0) := by
  have hind : Integrable ((Ioi (0 : ℝ)).indicator fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (Real.GammaIntegral_convergent hs)
  have hscaled : IntegrableOn (fun α : ℝ ↦ Real.exp (-(c * α)) * (c * α) ^ (s - 1)) (Ioi 0) :=
    (hind.comp_mul_left' hc.ne').integrableOn.congr_fun
      (fun α (hα : 0 < α) ↦ by simp [mul_pos hc hα]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscaled.const_mul (c ^ (-(s - 1)))) (fun α (hα : 0 < α) ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow hc.le hα.le, show c ^ (-(s - 1)) * (Real.exp (-(c * α)) *
    (c ^ (s - 1) * α ^ (s - 1))) = (c ^ (-(s - 1)) * c ^ (s - 1)) *
    (α ^ (s - 1) * Real.exp (-(c * α))) by ring, ← Real.rpow_add hc, neg_add_cancel,
    Real.rpow_zero, one_mul]

/-- Massive UV/IR convergence when `0 < m0sq` and `0 < xsq`: `schwingerIntegrand` is integrable
on `(0, ∞)` for every dimension `D : ℝ`. -/
theorem integrableOn_schwinger_pos_xsq {D ξ m0sq xsq : ℝ} (hm0 : 0 < m0sq) (hx : 0 < xsq) :
    IntegrableOn (schwingerIntegrand D ξ m0sq xsq) (Ioi 0) := by
  let p : ℝ := ξ * (1 - D / 2) - 1
  have hm : AEStronglyMeasurable (schwingerIntegrand D ξ m0sq xsq) (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const p).mul (Real.continuous_exp.measurable.comp
      ((measurable_const.div (measurable_const.mul measurable_id)).sub
        (measurable_id.mul measurable_const)))).aestronglyMeasurable
  let k : ℕ := Nat.ceil (max 0 (-p)); let c : ℝ := xsq / 4
  let B : ℝ := (Nat.factorial k : ℝ) / c ^ k; have hc : 0 < c := by positivity
  have h1 : IntegrableOn (schwingerIntegrand D ξ m0sq xsq) (Ioc 0 1) := by
    refine (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      (hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α ⟨hα0, hα1⟩
    rw [schwingerIntegrand_apply, Real.norm_of_nonneg (by positivity)]
    have hexp_inv : Real.exp (-(c / α)) ≤ B * α ^ (k : ℝ) := by
      rw [Real.exp_neg, Real.rpow_natCast]
      refine (inv_anti₀ (by positivity)
        (Real.pow_div_factorial_le_exp (c / α) (by positivity) k)).trans_eq ?_
      rw [div_pow]; simp only [B]; field_simp
    have hexp_eq : Real.exp (-xsq / (4 * α) - α * m0sq) ≤ Real.exp (-(c / α)) :=
      Real.exp_le_exp.mpr (by linarith [mul_pos hα0 hm0,
        show -xsq / (4 * α) = -(c / α) by simp only [c]; ring])
    have hpk : 0 ≤ p + (k : ℝ) := by linarith [le_max_right 0 (-p), Nat.le_ceil (max 0 (-p))]
    calc α ^ p * Real.exp (-xsq / (4 * α) - α * m0sq)
        ≤ α ^ p * (B * α ^ (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (hexp_eq.trans hexp_inv) (by positivity)
      _ = B * α ^ (p + (k : ℝ)) := by rw [mul_left_comm, ← Real.rpow_add hα0]
      _ ≤ B * (1 : ℝ) ^ (p + (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hα0.le hα1 hpk) (by positivity)
      _ = B := by simp
  have h2 : IntegrableOn (schwingerIntegrand D ξ m0sq xsq) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_mul_exp_neg_mul_pos (hs := show (0 : ℝ) < max 0 p + 1 by
      positivity) hm0).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      (hm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 1 < α)
    have hα0 : 0 < α := zero_lt_one.trans hα
    rw [schwingerIntegrand_apply, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hα.le
        (by linarith [le_max_right 0 (ξ * (1 - D / 2) - 1)]))
      (Real.exp_le_exp.mpr (by linarith [show 0 ≤ xsq / (4 * α) by positivity,
        show -xsq / (4 * α) = -(xsq / (4 * α)) by ring])) (by positivity) (by positivity)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2

/-- Massive UV/IR convergence at coincident points `xsq = 0` for `0 < m0sq`, `0 < ξ`, `D < 2`. -/
theorem integrableOn_schwinger_zero_xsq_of_lt_two {D ξ m0sq : ℝ} (hm0 : 0 < m0sq) (hξ : 0 < ξ)
    (hD : D < 2) : IntegrableOn (schwingerIntegrand D ξ m0sq 0) (Ioi 0) :=
  (integrableOn_Ioi_rpow_mul_exp_neg_mul_pos (s := ξ * (1 - D / 2))
    (mul_pos hξ (by linarith)) hm0).congr_fun
    (fun α _ ↦ by simp [schwingerIntegrand_apply, mul_comm α m0sq]) measurableSet_Ioi

/-! ### Section 4: Tropical Feynman rules and Hepp bound evaluations -/

/-- Single propagator graph with two vertices `0, 1 : Fin 2` and one edge `0 : Fin 1`. -/
def singlePropGraph : Graph (Fin 2) (Fin 1) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink _ x y := (x = 0 ∧ y = 1) ∨ (y = 0 ∧ x = 1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _
/-- Vertex set of `singlePropGraph` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_singlePropGraph : V(singlePropGraph) = Set.univ := by
  unfold singlePropGraph; rfl
/-- Edge set of `singlePropGraph` is `Set.univ`. -/
@[simp, grind =] theorem edgeSet_singlePropGraph : E(singlePropGraph) = Set.univ := by
  unfold singlePropGraph; rfl
/-- Link characterization of `singlePropGraph`. -/
@[simp, grind =] theorem singlePropGraph_isLink (e : Fin 1) (x y : Fin 2) :
    singlePropGraph.IsLink e x y ↔ (x = 0 ∧ y = 1) ∨ (y = 0 ∧ x = 1) := by
  unfold singlePropGraph; rfl
/-- Unfolding characterization of `singlePropGraph`. -/
theorem singlePropGraph_def : V(singlePropGraph) = Set.univ ∧ E(singlePropGraph) = Set.univ ∧
    ∀ e x y, singlePropGraph.IsLink e x y ↔ (x = 0 ∧ y = 1) ∨ (y = 0 ∧ x = 1) :=
  ⟨vertexSet_singlePropGraph, edgeSet_singlePropGraph, singlePropGraph_isLink⟩
/-- `singlePropGraph` is connected. -/
theorem singlePropGraph_connected : singlePropGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have h01 : singlePropGraph.IsLink 0 0 1 := by simp
  fin_cases x <;> fin_cases y
  exacts [Graph.Reachable.refl (Set.mem_univ _), h01.reachable, h01.reachable.symm,
    Graph.Reachable.refl (Set.mem_univ _)]
/-- `singlePropGraph` is a tree. -/
theorem singlePropGraph_isTree : singlePropGraph.IsTree :=
  Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr
    ⟨singlePropGraph_connected, by simp [Set.ncard_univ]⟩
/-- `singlePropGraph` has cyclomatic number `0`. -/
@[simp] theorem singlePropGraph_cyclomaticNumber : singlePropGraph.cyclomaticNumber = 0 :=
  Graph.cyclomaticNumber_eq_zero_iff_isForest.mpr singlePropGraph_isTree.isForest
/-- Superficial degree `heppOmega` of `singlePropGraph` equals `1`. -/
theorem singlePropGraph_heppOmega : singlePropGraph.heppOmega = 1 := by
  rw [Graph.heppOmega_eq, edgeSet_singlePropGraph, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin, singlePropGraph_cyclomaticNumber]; simp
/-- Hepp bound of `singlePropGraph` equals `1`, computed directly via `heppBound_rec`. -/
theorem heppBound_singlePropGraph : singlePropGraph.heppBound = 1 := by
  rw [Graph.heppBound_rec_finset (G := singlePropGraph) Finset.univ
      (by ext x; simp [Fin.eq_zero x]) Finset.univ_nonempty,
    singlePropGraph_heppOmega, Finset.univ_unique, Finset.sum_singleton,
    Graph.heppBound_of_edgeSet_eq_empty (by ext x; simp [Fin.eq_zero x])]; norm_num
/-- Real evaluation of `singlePropGraph.heppBound` is `1` for every `D : ℝ`. -/
theorem heppBoundEval_singlePropGraph (D : ℝ) : singlePropGraph.heppBoundEval D = 1 := by
  rw [Graph.heppBoundEval_apply, heppBound_singlePropGraph, RatFunc.eval_one]

private def embedGraph {α₁ α₂ β₁ β₂ : Type*} (fV : α₁ → α₂) (fE : β₁ → β₂)
    (hfE : Function.Injective fE) (G : Graph α₁ β₁) : Graph α₂ β₂ where
  vertexSet := fV '' V(G)
  edgeSet := fE '' E(G)
  IsLink e x y := ∃ e' x' y', e = fE e' ∧ x = fV x' ∧ y = fV y' ∧ G.IsLink e' x' y'
  isLink_symm _ _ := ⟨fun _ _ ⟨e', x', y', he, hx, hy, h⟩ ↦ ⟨e', y', x', he, hy, hx, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _
    ⟨e₁, x₁, y₁, he₁, hx₁, hy₁, h₁⟩ ⟨e₂, x₂, y₂, he₂, hx₂, hy₂, h₂⟩ ↦ by
      subst he₁ hx₁ hy₁; cases hfE he₂; subst hx₂ hy₂
      rcases G.eq_or_eq_of_isLink_of_isLink h₁ h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun ⟨e', he', hee⟩ ↦ let ⟨x', y', h⟩ := (G.edge_mem_iff_exists_isLink e').mp he'
      ⟨fV x', fV y', e', x', y', hee.symm, rfl, rfl, h⟩,
    fun ⟨_, _, e', _, _, he, _, _, h⟩ ↦
      ⟨e', (G.edge_mem_iff_exists_isLink e').mpr ⟨_, _, h⟩, he.symm⟩⟩
  left_mem_of_isLink := fun _ _ _ ⟨_, x', _, _, hx, _, h⟩ ↦ ⟨x', G.left_mem_of_isLink h, hx.symm⟩

private noncomputable def embedGraph_iso {α₁ α₂ β₁ β₂ : Type*} (fV : α₁ → α₂) (fE : β₁ → β₂)
    (hfV : Function.Injective fV) (hfE : Function.Injective fE) (G : Graph α₁ β₁) :
    Graph.Iso (embedGraph fV fE hfE G) G where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
      invFun := fun y ↦ ⟨fV y.1, y.1, y.2, rfl⟩
      left_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2).2
      right_inv := fun y ↦ Subtype.ext
        (hfV (Classical.choose_spec (⟨y.1, y.2, rfl⟩ : fV y.1 ∈ fV '' V(G))).2) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨Classical.choose e.2, (Classical.choose_spec e.2).1⟩
      invFun := fun e' ↦ ⟨fE e'.1, e'.1, e'.2, rfl⟩
      left_inv := fun e ↦ Subtype.ext (Classical.choose_spec e.2).2
      right_inv := fun e' ↦ Subtype.ext
        (hfE (Classical.choose_spec (⟨e'.1, e'.2, rfl⟩ : fE e'.1 ∈ fE '' E(G))).2) }
  map_isLink_iff := fun ⟨_, he⟩ ⟨_, hx⟩ ⟨_, hy⟩ ↦ by
    have he' := (Classical.choose_spec he).2
    have hx' := (Classical.choose_spec hx).2; have hy' := (Classical.choose_spec hy).2
    refine ⟨fun h ↦ ⟨_, _, _, he'.symm, hx'.symm, hy'.symm, h⟩, ?_⟩
    rintro ⟨_, _, _, heq, hxq, hyq, h⟩
    cases hfE (he'.trans heq); cases hfV (hx'.trans hxq); cases hfV (hy'.trans hyq); exact h

/-- Deleting any edge from `C_4` yields `singlePropGraph.heppBound ^ 3` via factorization. -/
theorem heppBound_box_deleteEdge (e : Fin 4) :
    ((Graph.cyclicMultigraph 4).deleteEdges {e}).heppBound = singlePropGraph.heppBound ^ 3 := by
  let seg (u v f : Fin 4) : Graph (Fin 4) (Fin 4) :=
    embedGraph (fun k : Fin 2 ↦ if k = 0 then u else v) (fun _ : Fin 1 ↦ f)
      (fun a b _ ↦ Subsingleton.elim a b) singlePropGraph
  have hV {u v f z : Fin 4} : z ∈ V(seg u v f) ↔ z = u ∨ z = v :=
    ⟨fun ⟨k, _, hk⟩ ↦ by fin_cases k <;> simp_all,
      fun hz ↦ hz.elim (fun h ↦ ⟨0, Set.mem_univ _, by simp [h]⟩)
        (fun h ↦ ⟨1, Set.mem_univ _, by simp [h]⟩)⟩
  have hE {u v f g : Fin 4} : g ∈ E(seg u v f) ↔ g = f :=
    ⟨fun ⟨_, _, hg⟩ ↦ hg.symm, fun hg ↦ ⟨0, Set.mem_univ _, hg.symm⟩⟩
  have hL {u v f g x y : Fin 4} : (seg u v f).IsLink g x y ↔
      g = f ∧ ((x = u ∧ y = v) ∨ (y = u ∧ x = v)) :=
    ⟨fun ⟨_, _, _, hg, hx, hy, h⟩ ↦
        ⟨hg, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hy]⟩,
      fun ⟨hg, h⟩ ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨0, 0, 1, hg, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩,
          ⟨0, 1, 0, hg, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩]⟩
  have hiso {u v f : Fin 4} (huv : u ≠ v) : (seg u v f).heppBound = singlePropGraph.heppBound :=
    (embedGraph_iso _ _ (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      (fun a b _ ↦ Subsingleton.elim a b) singlePropGraph).heppBound_eq
  have hne {a b : Fin 4} (h : a ≠ b) : e + a ≠ e + b := fun heq ↦ h (add_left_cancel heq)
  have hne0 {a : Fin 4} (h : a ≠ 0) : e + a ≠ e := fun he ↦ hne h (by simpa using he)
  let G₁ := seg (e + 1) (e + 2) (e + 1); let G₂ := seg (e + 2) (e + 3) (e + 2)
  let G₃ := seg (e + 3) e (e + 3)
  have hdisj12 : Disjoint E(G₁) E(G₂) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (by decide : (1 : Fin 4) ≠ 2) ((hE.mp h1).symm.trans (hE.mp h2))
  have hsub12 : (V(G₁) ∩ V(G₂)).Subsingleton := by
    have hpt {z} : z ∈ V(G₁) ∩ V(G₂) → z = e + 2 := fun ⟨h1, h2⟩ ↦ by
      rcases hV.mp h1 with rfl | rfl <;> rcases hV.mp h2 with h | h <;>
        first | rfl | exact (hne (by decide) h).elim
    exact fun _ hx _ hy ↦ (hpt hx).trans (hpt hy).symm
  let G₁₂ := (Graph.Compatible.of_disjoint_edgeSet hdisj12).union
  have hdisj123 : Disjoint E(G₁₂) E(G₃) := by
    rw [Graph.Compatible.edgeSet_union, Set.disjoint_union_left]
    exact ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (by decide : (1 : Fin 4) ≠ 3) ((hE.mp h1).symm.trans (hE.mp h2)),
      Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (by decide : (2 : Fin 4) ≠ 3) ((hE.mp h1).symm.trans (hE.mp h2))⟩
  have hsub123 : (V(G₁₂) ∩ V(G₃)).Subsingleton := by
    have hpt {z} : z ∈ V(G₁₂) ∩ V(G₃) → z = e + 3 := fun ⟨h12, h3⟩ ↦ by
      rw [Graph.Compatible.vertexSet_union] at h12; rcases hV.mp h3 with rfl | rfl
      · rfl
      · rcases h12 with h1 | h2 <;> rcases hV.mp ‹_› with h | h <;>
          exact (hne0 (by decide) h.symm).elim
    exact fun _ hx _ hy ↦ (hpt hx).trans (hpt hy).symm
  have hEq : (Graph.cyclicMultigraph 4).deleteEdges {e} =
      (Graph.Compatible.of_disjoint_edgeSet hdisj123).union := by
    refine Graph.ext ?_ fun f x y ↦ ?_
    · rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_cyclicMultigraph,
        Graph.Compatible.vertexSet_union, Graph.Compatible.vertexSet_union]
      ext z; simp only [Set.mem_univ, Set.mem_union, G₁, G₂, G₃, hV, true_iff]
      have hz : z = e ∨ z = e + 1 ∨ z = e + 2 ∨ z = e + 3 := by
        fin_cases e <;> fin_cases z <;> decide
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    · simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff, Graph.cyclicMultigraph_isLink,
        Graph.Compatible.union_isLink, G₁₂, G₁, G₂, G₃, hL]
      have hf : f = e ∨ f = e + 1 ∨ f = e + 2 ∨ f = e + 3 := by
        fin_cases e <;> fin_cases f <;> decide
      rcases hf with rfl | rfl | rfl | rfl
      · simp [(hne0 (by decide : (1 : Fin 4) ≠ 0)).symm,
          (hne0 (by decide : (2 : Fin 4) ≠ 0)).symm, (hne0 (by decide : (3 : Fin 4) ≠ 0)).symm]
      · simp [hne0 (by decide : (1 : Fin 4) ≠ 0), hne (by decide : (1 : Fin 4) ≠ 2),
          hne (by decide : (1 : Fin 4) ≠ 3), add_assoc]
      · simp [hne0 (by decide : (2 : Fin 4) ≠ 0), hne (by decide : (2 : Fin 4) ≠ 1),
          hne (by decide : (2 : Fin 4) ≠ 3), add_assoc]
      · simp [hne0 (by decide : (3 : Fin 4) ≠ 0), hne (by decide : (3 : Fin 4) ≠ 1),
          hne (by decide : (3 : Fin 4) ≠ 2), show e + 3 + 1 = e by rw [add_assoc]; simp]
  rw [hEq, Graph.heppBound_union_of_disjoint_subsingleton hdisj123 hsub123,
    Graph.heppBound_union_of_disjoint_subsingleton hdisj12 hsub12,
    hiso (hne (by decide : (1 : Fin 4) ≠ 2)), hiso (hne (by decide : (2 : Fin 4) ≠ 3)),
    hiso (hne0 (by decide : (3 : Fin 4) ≠ 0))]; ring

/-- Box graph `C_4` Hepp-bound step via `heppBound_rec` and `singlePropGraph`. -/
theorem heppBound_box :
    (Graph.cyclicMultigraph 4).heppBound =
      (4 / (4 - RatFunc.X / 2)) * singlePropGraph.heppBound ^ 3 := by
  have hOm : (Graph.cyclicMultigraph 4).heppOmega = 4 - RatFunc.X / 2 := by
    rw [Graph.heppOmega_eq, Graph.edgeSet_cyclicMultigraph, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, Graph.cyclicMultigraph_cyclomaticNumber]
    norm_num; ring
  rw [Graph.heppBound_rec_finset (G := Graph.cyclicMultigraph 4) Finset.univ (by simp)
    Finset.univ_nonempty, hOm]
  simp_rw [heppBound_box_deleteEdge]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_eq_div]; ring

/-- Real evaluation of the box graph `C_4` Hepp bound for `D ≠ 8`. -/
theorem heppBoundEval_box {D : ℝ} (hD : D ≠ 8) :
    (Graph.cyclicMultigraph 4).heppBoundEval D = 4 / (4 - D / 2) := by
  simpa using Graph.heppBoundEval_cyclicMultigraph 4 (by norm_num; exact hD)

/-- Exact rational Hepp bound formula `\eqref{eq:HeppCycle}` for `C_n` (`n ≥ 1`). -/
theorem heppBound_cycle (n : ℕ) [NeZero n] : (Graph.cyclicMultigraph n).heppBound =
    RatFunc.C (n : ℚ) / (RatFunc.C (n : ℚ) - RatFunc.X / 2) := Graph.heppBound_cyclicMultigraph n

/-- Real evaluation of `\eqref{eq:HeppCycle}` for `C_n` at `D ≠ 2 * n`. -/
theorem heppBoundEval_cycle (n : ℕ) [NeZero n] {D : ℝ} (hD : D ≠ 2 * n) :
    (Graph.cyclicMultigraph n).heppBoundEval D = (n : ℝ) / ((n : ℝ) - D / 2) :=
  Graph.heppBoundEval_cyclicMultigraph n hD

private def tadpoleV₁ (a b : ℕ) (x : Fin a) : Unit ⊕ (Fin (a - 1) ⊕ Fin (b - 1)) :=
  if h : x.1 = 0 then .inl () else .inr (.inl ⟨x.1 - 1, by omega⟩)
private def tadpoleV₂ (a b : ℕ) (x : Fin b) : Unit ⊕ (Fin (a - 1) ⊕ Fin (b - 1)) :=
  if h : x.1 = 0 then .inl () else .inr (.inr ⟨x.1 - 1, by omega⟩)
private def tadpoleL (a b : ℕ) [NeZero a] :
    Graph (Unit ⊕ (Fin (a - 1) ⊕ Fin (b - 1))) (Fin a ⊕ Fin b) :=
  embedGraph (tadpoleV₁ a b) Sum.inl Sum.inl_injective (Graph.cyclicMultigraph a)
private def tadpoleR (a b : ℕ) [NeZero b] :
    Graph (Unit ⊕ (Fin (a - 1) ⊕ Fin (b - 1))) (Fin a ⊕ Fin b) :=
  embedGraph (tadpoleV₂ a b) Sum.inr Sum.inr_injective (Graph.cyclicMultigraph b)
private lemma tadpole_disjoint (a b : ℕ) [NeZero a] [NeZero b] :
    Disjoint E(tadpoleL a b) E(tadpoleR a b) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, hx⟩ ⟨_, _, hy⟩ ↦ Sum.inl_ne_inr (hx.trans hy.symm)
private lemma tadpole_subsingleton (a b : ℕ) [NeZero a] [NeZero b] :
    (V(tadpoleL a b) ∩ V(tadpoleR a b)).Subsingleton := by
  have hpt : ∀ {z}, z ∈ V(tadpoleL a b) ∩ V(tadpoleR a b) → z = .inl () := by
    rintro z ⟨⟨x, _, hx₁⟩, ⟨y, _, hx₂⟩⟩; dsimp [tadpoleV₁] at hx₁; dsimp [tadpoleV₂] at hx₂
    split_ifs at hx₁ hx₂ with h1 h2
    · exact hx₁.symm
    all_goals cases (hx₁.trans hx₂.symm)
  exact fun _ hx _ hy ↦ (hpt hx).trans (hpt hy).symm

/-- Two-loop tadpole multigraph obtained by joining `C_a` and `C_b` at one shared vertex. -/
noncomputable def twoLoopTadpole (a b : ℕ) [NeZero a] [NeZero b] :
    Graph (Unit ⊕ (Fin (a - 1) ⊕ Fin (b - 1))) (Fin a ⊕ Fin b) :=
  (Graph.Compatible.of_disjoint_edgeSet (tadpole_disjoint a b)).union
/-- Vertex set of `twoLoopTadpole a b` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_twoLoopTadpole (a b : ℕ) [NeZero a] [NeZero b] :
    V(twoLoopTadpole a b) = Set.univ := by
  rw [twoLoopTadpole, Graph.Compatible.vertexSet_union]
  ext z; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩; rcases z with _ | (k | k)
  · exact Or.inl ⟨⟨0, NeZero.pos a⟩,
      by simp [Graph.vertexSet_cyclicMultigraph], by simp [tadpoleV₁]⟩
  · exact Or.inl ⟨⟨k.1 + 1, by have := k.2; have := NeZero.pos a; omega⟩,
      by simp [Graph.vertexSet_cyclicMultigraph], by simp [tadpoleV₁]⟩
  · exact Or.inr ⟨⟨k.1 + 1, by have := k.2; have := NeZero.pos b; omega⟩,
      by simp [Graph.vertexSet_cyclicMultigraph], by simp [tadpoleV₂]⟩
/-- Edge set of `twoLoopTadpole a b` is `Set.univ`. -/
@[simp, grind =] theorem edgeSet_twoLoopTadpole (a b : ℕ) [NeZero a] [NeZero b] :
    E(twoLoopTadpole a b) = Set.univ := by
  rw [twoLoopTadpole, Graph.Compatible.edgeSet_union]
  ext e; rcases e with e | e <;>
    [exact iff_of_true (Or.inl ⟨e, by simp [Graph.edgeSet_cyclicMultigraph], rfl⟩) trivial;
     exact iff_of_true (Or.inr ⟨e, by simp [Graph.edgeSet_cyclicMultigraph], rfl⟩) trivial]
/-- Unfolding characterization of `twoLoopTadpole`. -/
theorem twoLoopTadpole_def (a b : ℕ) [NeZero a] [NeZero b] :
    V(twoLoopTadpole a b) = Set.univ ∧ E(twoLoopTadpole a b) = Set.univ :=
  ⟨vertexSet_twoLoopTadpole a b, edgeSet_twoLoopTadpole a b⟩

private lemma eval_ratFunc_div (D : ℝ) {p q : Polynomial ℚ}
    (hq : q.eval₂ (algebraMap ℚ ℝ) D ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℝ) D
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q) =
      p.eval₂ (algebraMap ℚ ℝ) D / q.eval₂ (algebraMap ℚ ℝ) D := by
  let r := algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q
  have hev := congrArg (Polynomial.eval₂ (algebraMap ℚ ℝ) D)
    ((RatFunc.num_mul_eq_mul_denom_iff (x := r) (fun h ↦ hq (by simp [h]))).mpr rfl)
  simp only [Polynomial.eval₂_mul] at hev
  exact (div_eq_div_iff (fun h0 ↦ hq (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
    (algebraMap ℚ ℝ) D (RatFunc.denom_div_dvd p q) h0)) hq).mpr hev

private lemma ratFunc_half_X : RatFunc.C (1 / 2 : ℚ) * RatFunc.X = RatFunc.X / 2 := by
  rw [map_div₀, map_one, map_ofNat]; ring

/-- Two-loop tadpole Hepp bound factorization `\eqref{eq:heppfactor}`. -/
theorem heppBound_twoLoopTadpole (a b : ℕ) [NeZero a] [NeZero b] :
    (twoLoopTadpole a b).heppBound =
      (Graph.cyclicMultigraph a).heppBound * (Graph.cyclicMultigraph b).heppBound := by
  have hinj1 : Function.Injective (tadpoleV₁ a b) := fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ by
    dsimp [tadpoleV₁] at heq; split_ifs at heq <;> simp_all [Fin.ext_iff]; omega
  have hinj2 : Function.Injective (tadpoleV₂ a b) := fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ by
    dsimp [tadpoleV₂] at heq; split_ifs at heq <;> simp_all [Fin.ext_iff]; omega
  rw [twoLoopTadpole, Graph.heppBound_union_of_disjoint_subsingleton
    (tadpole_disjoint a b) (tadpole_subsingleton a b), tadpoleL, tadpoleR,
    (embedGraph_iso (tadpoleV₁ a b) Sum.inl hinj1 Sum.inl_injective _).heppBound_eq,
    (embedGraph_iso (tadpoleV₂ a b) Sum.inr hinj2 Sum.inr_injective _).heppBound_eq]

/-- Real evaluation of the two-loop tadpole Hepp bound for `D ≠ 2 * a` and `D ≠ 2 * b`. -/
theorem heppBoundEval_twoLoopTadpole (a b : ℕ) [NeZero a] [NeZero b] {D : ℝ}
    (ha : D ≠ 2 * a) (hb : D ≠ 2 * b) :
    (twoLoopTadpole a b).heppBoundEval D =
      ((a : ℝ) / ((a : ℝ) - D / 2)) * ((b : ℝ) / ((b : ℝ) - D / 2)) := by
  let q₁ := Polynomial.C (a : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X
  let q₂ := Polynomial.C (b : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X
  have hq {n : ℕ} (hn : D ≠ 2 * n) :
      (Polynomial.C (n : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X).eval₂
        (algebraMap ℚ ℝ) D ≠ 0 := fun h ↦ by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      eq_ratCast] at h; norm_num at h; apply hn; linarith
  have hrat : (twoLoopTadpole a b).heppBound =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (a : ℚ) * Polynomial.C (b : ℚ)) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (q₁ * q₂) := by
    rw [heppBound_twoLoopTadpole, Graph.heppBound_cyclicMultigraph a,
      Graph.heppBound_cyclicMultigraph b, div_mul_div_comm]
    simp only [q₁, q₂, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      ratFunc_half_X]
  rw [Graph.heppBoundEval_apply, hrat,
    eval_ratFunc_div D (by rw [Polynomial.eval₂_mul]; exact mul_ne_zero (hq ha) (hq hb))]
  simp only [q₁, q₂, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C,
    Polynomial.eval₂_X, eq_ratCast, div_mul_div_comm]; norm_num; ring

/-- Recursive theta-graph Hepp bound `\eqref{eq:HeppTheta}` in `RatFunc ℚ`. -/
theorem heppBound_theta (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    (Graph.thetaGraph a b c).heppBound =
      (RatFunc.C (a : ℚ) * (Graph.cyclicMultigraph (b + c)).heppBound +
        RatFunc.C (b : ℚ) * (Graph.cyclicMultigraph (a + c)).heppBound +
        RatFunc.C (c : ℚ) * (Graph.cyclicMultigraph (a + b)).heppBound) /
      (RatFunc.C ((a + b + c : ℕ) : ℚ) - RatFunc.X) := Graph.heppBound_thetaGraph a b c

/-- Real evaluation of the theta-graph Hepp bound `\eqref{eq:HeppTheta}`. -/
theorem heppBoundEval_theta (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {D : ℝ}
    (hS : D ≠ a + b + c) (hbc : D ≠ 2 * (b + c)) (hac : D ≠ 2 * (a + c))
    (hab : D ≠ 2 * (a + b)) :
    (Graph.thetaGraph a b c).heppBoundEval D =
      (((a : ℝ) * b + b * c + c * a) * ((a : ℝ) + b + c - D / 2) * ((a : ℝ) + b + c - D) -
        (a : ℝ) * b * c * ((a : ℝ) + b + c - 3 * D / 2)) /
      (((a : ℝ) + b - D / 2) * ((b : ℝ) + c - D / 2) * ((a : ℝ) + c - D / 2) *
        ((a : ℝ) + b + c - D)) := by
  let P : Polynomial ℚ :=
    Polynomial.C (((b + c) * (a + c) * (a + b) : ℕ) : ℚ) *
      (Polynomial.C ((a + b + c : ℕ) : ℚ) - Polynomial.C (3 / 2 : ℚ) * Polynomial.X) +
    Polynomial.C (((a * b + b * c + c * a : ℕ) : ℚ) / 2) * Polynomial.X ^ 2
  let Q : Polynomial ℚ :=
    (Polynomial.C ((a + b + c : ℕ) : ℚ) - Polynomial.X) *
    (Polynomial.C ((b + c : ℕ) : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) *
    (Polynomial.C ((a + c : ℕ) : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) *
    (Polynomial.C ((a + b : ℕ) : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X)
  have hQ : Q.eval₂ (algebraMap ℚ ℝ) D ≠ 0 := by
    simp only [Q, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_X, eq_ratCast]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      intro h <;> [apply hS; apply hbc; apply hac; apply hab] <;> norm_num at h <;> linarith
  have hrat : (Graph.thetaGraph a b c).heppBound =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q := by
    rw [Graph.heppBound_thetaGraph_poly a b c]
    simp only [P, Q, map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, ratFunc_half_X]
  rw [Graph.heppBoundEval_apply, hrat, eval_ratFunc_div D hQ]
  simp only [P, Q, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, eq_ratCast]; norm_num; ring

/-- Recursive real evaluation of `\eqref{eq:HeppTheta}` in terms of `heppBoundEval_cycle`. -/
theorem heppBoundEval_theta_rec (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {D : ℝ}
    (hS : D ≠ a + b + c) (hbc : D ≠ 2 * (b + c)) (hac : D ≠ 2 * (a + c))
    (hab : D ≠ 2 * (a + b)) :
    (Graph.thetaGraph a b c).heppBoundEval D =
      ((a : ℝ) * (Graph.cyclicMultigraph (b + c)).heppBoundEval D +
        (b : ℝ) * (Graph.cyclicMultigraph (a + c)).heppBoundEval D +
        (c : ℝ) * (Graph.cyclicMultigraph (a + b)).heppBoundEval D) /
      ((a : ℝ) + b + c - D) := by
  rw [heppBoundEval_theta a b c hS hbc hac hab,
    heppBoundEval_cycle (b + c) (by push_cast; exact hbc),
    heppBoundEval_cycle (a + c) (by push_cast; exact hac),
    heppBoundEval_cycle (a + b) (by push_cast; exact hab)]
  push_cast
  have hd1 : (b : ℝ) + c - D / 2 ≠ 0 := fun h ↦ hbc (by linarith)
  have hd2 : (a : ℝ) + c - D / 2 ≠ 0 := fun h ↦ hac (by linarith)
  have hd3 : (a : ℝ) + b - D / 2 ≠ 0 := fun h ↦ hab (by linarith)
  have hd4 : (a : ℝ) + b + c - D ≠ 0 := fun h ↦ hS (by linarith)
  set d1 := (b : ℝ) + c - D / 2; set d2 := (a : ℝ) + c - D / 2
  set d3 := (a : ℝ) + b - D / 2; set d4 := (a : ℝ) + b + c - D
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hd3 hd1) hd2) hd4) hd4]
  linear_combination -((a : ℝ) * d3 * d2 * d4) * (div_mul_cancel₀ ((b : ℝ) + c) hd1) -
    ((b : ℝ) * d3 * d1 * d4) * (div_mul_cancel₀ ((a : ℝ) + c) hd2) -
    ((c : ℝ) * d1 * d2 * d4) * (div_mul_cancel₀ ((a : ℝ) + b) hd3)

/-- Exact 3-edge banana Hepp bound evaluation `\eqref{eq:HeppBananaThree}` for `D ≠ 3, D ≠ 4`. -/
theorem heppBoundEval_banana_three {D : ℝ} (hD3 : D ≠ 3) (hD4 : D ≠ 4) :
    (Graph.thetaGraph 1 1 1).heppBoundEval D = (3 / (3 - D)) * (2 / (2 - D / 2)) ∧
      (Graph.banana false true (Set.univ : Set (Fin 3))).heppBoundEval D =
        (3 / (3 - D)) * (2 / (2 - D / 2)) := by
  have ht : (Graph.thetaGraph 1 1 1).heppBoundEval D = (3 / (3 - D)) * (2 / (2 - D / 2)) := by
    have h3 : (3 : ℝ) - D ≠ 0 := sub_ne_zero.mpr hD3.symm
    have h2 : (2 : ℝ) - D / 2 ≠ 0 := fun h ↦ hD4 (by linarith)
    rw [heppBoundEval_theta 1 1 1 (by norm_num; exact hD3) (by norm_num; exact hD4)
      (by norm_num; exact hD4) (by norm_num; exact hD4), div_mul_div_comm]
    push_cast; norm_num
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3)
      (mul_ne_zero h3 h2)]
    ring
  exact ⟨ht, by
    rw [Graph.heppBoundEval_apply, Graph.heppBound_banana_three_witness.2,
      ← Graph.heppBound_banana_three_witness.1, ← Graph.heppBoundEval_apply, ht]⟩

/-! ### Section 5: Scale-invariant reduction (`∂_{λ_k} = 0`) -/

section ScaleInvariantReduction
variable {ι : Type*} [Fintype ι]

/-- Setting `λ_k ∂_{λ_k} W = 0` reduces `SolvesTropicalFreeEnergyEq` to `IsScaleInvFreeEnergy`. -/
theorem scaleInvFreeEnergy_of_tropicalFreeEnergyEq (D : ℝ) (deg : ι → ℕ)
    {W W_j W_jj : ℝ × (ι → ℝ) → ℝ} {W_lam : ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))}
    (hW : SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam U) (lam : ι → ℝ)
    (hU : ∀ j, (j, lam) ∈ U) (hzero : ∀ k j, lam k * W_lam k (j, lam) = 0) :
    IsScaleInvFreeEnergy D (fun j ↦ W (j, lam)) (fun j ↦ W_j (j, lam))
      (fun j ↦ W_jj (j, lam)) := by
  rw [IsScaleInvFreeEnergy_iff]; intro j; obtain ⟨hWf, hWd2, hpde⟩ := hW (j, lam) (hU j)
  have hsum : ∑ k : ι, couplingWeight D (deg k) * lam k * W_lam k (j, lam) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [mul_assoc, hzero k j, mul_zero]
  rw [hsum, zero_sub] at hpde; exact ⟨hasDerivAt_fst_slice hWf, hWd2, by linarith⟩

/-- Variant assuming `∂_{λ_k} W = 0` directly for all `k` and `j`. -/
theorem scaleInvFreeEnergy_of_tropicalFreeEnergyEq_pderiv_zero (D : ℝ) (deg : ι → ℕ)
    {W W_j W_jj : ℝ × (ι → ℝ) → ℝ} {W_lam : ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))}
    (hW : SolvesTropicalFreeEnergyEq D deg W W_j W_jj W_lam U) (lam : ι → ℝ)
    (hU : ∀ j, (j, lam) ∈ U) (hzero : ∀ k j, W_lam k (j, lam) = 0) :
    IsScaleInvFreeEnergy D (fun j ↦ W (j, lam)) (fun j ↦ W_j (j, lam))
      (fun j ↦ W_jj (j, lam)) :=
  scaleInvFreeEnergy_of_tropicalFreeEnergyEq D deg hW lam hU fun k j ↦ by rw [hzero k j, mul_zero]

/-- Setting `λ_k ∂_{λ_k} Γ = 0` reduces `SolvesTropicalLoopEq` to `IsScaleInvEffectiveAction`. -/
theorem scaleInvEffectiveAction_of_tropicalLoopEq (D : ℝ) (deg : ι → ℕ)
    {Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ} {Γ_lam : ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))}
    (hΓ : SolvesTropicalLoopEq D deg Γ Γ_φ Γ_φφ Γ_lam U) (lam : ι → ℝ) (I : Set ℝ)
    (hU : ∀ φ ∈ I, (φ, lam) ∈ U) (hzero : ∀ k, ∀ φ ∈ I, lam k * Γ_lam k (φ, lam) = 0) :
    IsScaleInvEffectiveAction D (fun φ ↦ Γ (φ, lam)) (fun φ ↦ Γ_φ (φ, lam))
      (fun φ ↦ Γ_φφ (φ, lam)) I := by
  rw [IsScaleInvEffectiveAction_iff]; intro φ hφ
  obtain ⟨hΓf, hΓd2, hne, hpde⟩ := hΓ (φ, lam) (hU φ hφ)
  have hsum : ∑ k : ι, couplingWeight D (deg k) * lam k * Γ_lam k (φ, lam) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [mul_assoc, hzero k φ hφ, mul_zero]
  rw [hsum, add_zero] at hpde; exact ⟨hasDerivAt_fst_slice hΓf, hΓd2, hne, hpde⟩

/-- Variant assuming `∂_{λ_k} Γ = 0` directly for all `k` and `φ ∈ I`. -/
theorem scaleInvEffectiveAction_of_tropicalLoopEq_pderiv_zero (D : ℝ) (deg : ι → ℕ)
    {Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ} {Γ_lam : ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))}
    (hΓ : SolvesTropicalLoopEq D deg Γ Γ_φ Γ_φφ Γ_lam U) (lam : ι → ℝ) (I : Set ℝ)
    (hU : ∀ φ ∈ I, (φ, lam) ∈ U) (hzero : ∀ k, ∀ φ ∈ I, Γ_lam k (φ, lam) = 0) :
    IsScaleInvEffectiveAction D (fun φ ↦ Γ (φ, lam)) (fun φ ↦ Γ_φ (φ, lam))
      (fun φ ↦ Γ_φφ (φ, lam)) I :=
  scaleInvEffectiveAction_of_tropicalLoopEq D deg hΓ lam I hU
    fun k φ hφ ↦ by rw [hzero k φ hφ, mul_zero]

end ScaleInvariantReduction

end Papers.arxiv_2610_12653
