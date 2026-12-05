module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Papers.arxiv_2601_17030.HydraDefs
public import Papers.arxiv_2601_17030.NumenExtension
public import Papers.arxiv_2601_17030.PAdicRing

import all Papers.arxiv_2601_17030.NumenExtension
import all Papers.arxiv_2601_17030.PAdicRing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Discrete
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Section 7a: `p`-Adic Fourier Analysis, Decomposition Formula, and Characteristic Function

Formalizes `Hydra_Map_Formalism.tex:1585-1923` of Maxwell C. Siegel (`arXiv:2601.17030v4`):
Schwartz–Bruhat functions on `PAdicBase p`, $L^r$ monotonicity, Riemann sums, `prop:decomposition`,
Pontryagin characters (`padicAddChar`, `pAdicBaseChar`, `pAdicFourierCoeff`, `realAddChar`,
`complexAddChar`, `localAddChar`), `charFunc`, Proposition L1918–1923 (scalar and adjoint forms),
and a non-scalar counterexample (`charFunc_functionalEq_nonscalar_counterexample`) for eq. (1921).
-/
public section
namespace Papers.arxiv_2601_17030
open Filter MeasureTheory Set
open PAdicBase (apprPow cosetBall pAdicHaar toZModPow)
open scoped ENNReal Real ValuativeRel
/-! ### 1. Schwartz–Bruhat Functions, `L^r` Monotonicity, and `prop:decomposition` -/
section SchwartzBruhatAndDecomposition
/-- Indicator function `[z ≡ k mod p^n]` of the clopen coset ball `k + p^n ℤ_p` (eq. 1624). -/
noncomputable def cosetIndicator {p : ℕ} (n k : ℕ) : PAdicBase p → ℂ := (cosetBall n k).indicator 1
/-- Predicate that `f : ℤ_p → E` depends only on `z` modulo `p^n` (locally constant mod `p^n`). -/
def IsLocallyConstantMod {p : ℕ} {E : Type*} (n : ℕ) (f : PAdicBase p → E) : Prop :=
  ∀ x y : PAdicBase p, apprPow n x = apprPow n y → f x = f y
/-- A complex-valued function on `ℤ_p` is Schwartz–Bruhat iff it is locally constant mod `p^n`. -/
def IsSchwartzBruhat {p : ℕ} (f : PAdicBase p → ℂ) : Prop := ∃ n : ℕ, IsLocallyConstantMod n f
lemma isLocallyConstantMod_cosetIndicator {p : ℕ} (n k : ℕ) :
    IsLocallyConstantMod n (cosetIndicator (p := p) n k) := fun x y hxy ↦ by
  have hmem : x ∈ cosetBall n k ↔ y ∈ cosetBall n k := by simp [PAdicBase.mem_cosetBall_iff, hxy]
  classical simp only [cosetIndicator, Set.indicator, Pi.one_apply, hmem]
lemma IsLocallyConstantMod.mono {p : ℕ} {E : Type*} (hp : 2 ≤ p) {m n : ℕ} (hmn : m ≤ n)
    {f : PAdicBase p → E} (hf : IsLocallyConstantMod m f) : IsLocallyConstantMod n f :=
  fun x y hxy ↦ hf x y (by
    rw [← PAdicBase.apprPow_mod_eq hp hmn x, ← PAdicBase.apprPow_mod_eq hp hmn y, hxy])
lemma IsLocallyConstantMod.continuous {p : ℕ} {E : Type*} [TopologicalSpace E] (hp : 2 ≤ p)
    {n : ℕ} {f : PAdicBase p → E} (hf : IsLocallyConstantMod n f) : Continuous f := by
  let _ : TopologicalSpace (ZMod (p ^ n)) := ⊥; have : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt (pow_pos (by omega) n)⟩
  rw [show f = (fun a : ZMod (p ^ n) ↦ f (a.val : PAdicBase p)) ∘ toZModPow p n from funext fun z ↦
    hf _ _ (by simp only [PAdicBase.apprPow_natCast hp, Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl)]
  exact continuous_of_discreteTopology.comp (PAdicBase.continuous_toZModPow p n)
/-- `f : ℤ_p → ℂ` is Schwartz–Bruhat iff it is a finite linear combination of coset indicators. -/
theorem isSchwartzBruhat_iff_finset_sum_cosetIndicator {p : ℕ} (hp : 2 ≤ p) (f : PAdicBase p → ℂ) :
    IsSchwartzBruhat f ↔ ∃ (n : ℕ) (c : Fin (p ^ n) → ℂ),
      f = fun z ↦ ∑ k : Fin (p ^ n), c k * cosetIndicator n k.val z := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun k ↦ f (k.val : PAdicBase p), funext fun z ↦ ?_⟩,
    fun ⟨n, _, h⟩ ↦ h ▸ ⟨n, fun x y hxy ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [isLocallyConstantMod_cosetIndicator n k.val x y hxy]⟩⟩
  let k₀ : Fin (p ^ n) := ⟨apprPow n z, PAdicBase.apprPow_lt hp n z⟩
  rw [Finset.sum_eq_single k₀]
  · simp [cosetIndicator, show z ∈ cosetBall n k₀.val by
        rw [PAdicBase.mem_cosetBall_iff, Nat.mod_eq_of_lt k₀.isLt],
      hn z (k₀.val : PAdicBase p) (by rw [PAdicBase.apprPow_natCast hp, Nat.mod_eq_of_lt k₀.isLt])]
  · exact fun k _ hk ↦ by simp [cosetIndicator, PAdicBase.mem_cosetBall_iff,
      Nat.mod_eq_of_lt k.isLt, show apprPow n z ≠ k.val from fun h ↦ hk (Fin.ext h.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ k₀) h
lemma IsSchwartzBruhat.continuous {p : ℕ} (hp : 2 ≤ p) {f : PAdicBase p → ℂ}
    (hf : IsSchwartzBruhat f) : Continuous f := let ⟨_, hn⟩ := hf; hn.continuous hp
lemma IsSchwartzBruhat.integrable {p : ℕ} (hp : 2 ≤ p) {f : PAdicBase p → ℂ}
    (hf : IsSchwartzBruhat f) : Integrable f (pAdicHaar hp) := by
  have : CompactSpace (PAdicBase p) := PAdicBase.compactSpace_of_two_le hp
  exact (hf.continuous hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
/-- The `ℂ`-algebra `𝒮(ℤ_p, ℂ)` of Schwartz–Bruhat functions on `PAdicBase p` (L1638–1640). -/
def schwartzBruhatSubalgebra {p : ℕ} (hp : 2 ≤ p) : Subalgebra ℂ (PAdicBase p → ℂ) where
  carrier := {f | IsSchwartzBruhat f}
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨max m n, fun x y hxy ↦ by
    simp [hm.mono hp (le_max_left m n) x y hxy, hn.mono hp (le_max_right m n) x y hxy]⟩
  one_mem' := ⟨0, fun _ _ _ ↦ rfl⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨max m n, fun x y hxy ↦ by
    simp [hm.mono hp (le_max_left m n) x y hxy, hn.mono hp (le_max_right m n) x y hxy]⟩
  zero_mem' := ⟨0, fun _ _ _ ↦ rfl⟩
  algebraMap_mem' _ := ⟨0, fun _ _ _ ↦ rfl⟩
/-- Remark L1677–1688: `L^{r₁} ⊆ L^{r₂}` on `(ℤ_p, μ)` for `r₂ ≤ r₁`. -/
theorem memLp_mono_exponent_pAdicHaar {p : ℕ} (hp : 2 ≤ p) {E : Type*} [NormedAddCommGroup E]
    {f : PAdicBase p → E} {r₁ r₂ : ℝ≥0∞} (hf : MemLp f r₁ (pAdicHaar hp)) (hr : r₂ ≤ r₁) :
    MemLp f r₂ (pAdicHaar hp) := hf.mono_exponent hr
/-- Proposition `prop:decomposition` (eq. 1694): coset-ball decomposition of the Haar integral. -/
theorem integral_pAdicHaar_eq_sum_cosetBall {p : ℕ} (hp : 2 ≤ p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : PAdicBase p → E}
    (hf : Integrable f (pAdicHaar hp)) (n : ℕ) :
    ∫ z, f z ∂(pAdicHaar hp) =
      ∑ k ∈ Finset.range (p ^ n), ∫ z in cosetBall n k, f z ∂(pAdicHaar hp) := by
  rw [← setIntegral_univ, ← show (⋃ k ∈ Finset.range (p ^ n), cosetBall (p := p) n k) = Set.univ by
    ext z; simp only [Set.mem_iUnion, Finset.mem_range, PAdicBase.mem_cosetBall_iff, Set.mem_univ,
      iff_true]
    exact ⟨_, PAdicBase.apprPow_lt hp n z, (Nat.mod_eq_of_lt (PAdicBase.apprPow_lt hp n z)).symm⟩]
  exact integral_biUnion_finset _ (fun k _ ↦ PAdicBase.measurableSet_cosetBall hp n k)
    (fun i hi j hj hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ hij <| by
      simp only [PAdicBase.mem_cosetBall_iff, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hzi hzj; exact hzi.symm.trans hzj)
    (fun _ _ ↦ hf.integrableOn)
/-- Indicator-function form of eq. (1694) in Proposition `prop:decomposition`. -/
theorem integral_pAdicHaar_eq_sum_indicator_cosetBall {p : ℕ} (hp : 2 ≤ p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : PAdicBase p → E}
    (hf : Integrable f (pAdicHaar hp)) (n : ℕ) :
    ∫ z, f z ∂(pAdicHaar hp) =
      ∑ k ∈ Finset.range (p ^ n), ∫ z, (cosetBall n k).indicator f z ∂(pAdicHaar hp) := by
  rw [integral_pAdicHaar_eq_sum_cosetBall hp hf n]
  exact Finset.sum_congr rfl fun k _ ↦
    (integral_indicator (PAdicBase.measurableSet_cosetBall hp n k)).symm
private lemma toZModPow_mul_pow {p : ℕ} (hp : 2 ≤ p) (n m : ℕ) (z : PAdicBase p) :
    toZModPow p (n + m) ((p : PAdicBase p) ^ n * z) =
      ((p ^ n * apprPow m z : ℕ) : ZMod (p ^ (n + m))) := by
  have : NeZero (p ^ (n + m)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
  rw [map_mul, map_pow, PAdicBase.toZModPow_natCast, Nat.cast_mul, Nat.cast_pow]
  have hdiv := Nat.div_add_mod (apprPow (n + m) z) (p ^ m)
  rw [PAdicBase.apprPow_mod_eq hp (Nat.le_add_left m n) z] at hdiv
  rw [← PAdicBase.toZModPow_apprPow hp (n + m) z, ← hdiv, Nat.cast_add, Nat.cast_mul, mul_add,
    ← mul_assoc, show (p : ZMod (p ^ (n + m))) ^ n * ((p ^ m : ℕ) : ZMod (p ^ (n + m))) = 0 by
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, ZMod.natCast_self], zero_mul, zero_add]
private lemma mul_pow_add_injective {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    Function.Injective (fun z : PAdicBase p ↦ (p : PAdicBase p) ^ n * z + (k : PAdicBase p)) := by
  intro x y hxy; apply PAdicBase.ext_toZModPow; intro m
  have : NeZero (p ^ (n + m)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
  have h1 := congr_arg (toZModPow p (n + m)) hxy
  rw [map_add, map_add, toZModPow_mul_pow hp n m x, toZModPow_mul_pow hp n m y] at h1
  have hv := congr_arg ZMod.val (add_right_cancel h1)
  have hlt : ∀ z, p ^ n * apprPow m z < p ^ (n + m) := fun z ↦
    pow_add p n m ▸ Nat.mul_lt_mul_of_pos_left (PAdicBase.apprPow_lt hp m z) (pow_pos (by omega) n)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at hv
  rw [← PAdicBase.toZModPow_apprPow hp m x, ← PAdicBase.toZModPow_apprPow hp m y,
    Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) n) hv]
/-- Affine pushforward formula for `pAdicHaar` (measure-level form of eq. 1698). -/
theorem map_mul_pow_add_pAdicHaar {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    (pAdicHaar hp).map (fun z : PAdicBase p ↦ (p : PAdicBase p) ^ n * z + (k : PAdicBase p)) =
      ((p : ENNReal) ^ n) • (pAdicHaar hp).restrict (cosetBall n k) := by
  let φ : PAdicBase p → PAdicBase p := fun z ↦ (p : PAdicBase p) ^ n * z + (k : PAdicBase p)
  have hφ_meas : Measurable φ :=
    ((continuous_const.mul continuous_id).add continuous_const).measurable
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := {U : Set (PAdicBase p) | ∃ m r, U = cosetBall m r}) (B := fun _ : ℕ ↦ cosetBall 0 0)
    (PAdicBase.borel_eq_generateFrom_cosetBall hp) (PAdicBase.isPiSystem_cosetBall hp)
    (by ext z; simp [PAdicBase.mem_cosetBall_iff, PAdicBase.apprPow_zero hp]) (fun _ ↦ ⟨0, 0, rfl⟩)
    (fun _ ↦ by rw [Measure.map_apply hφ_meas (PAdicBase.measurableSet_cosetBall hp 0 0)]
                exact measure_ne_top _ _) ?_
  rintro _ ⟨m, r, rfl⟩
  rw [Measure.map_apply hφ_meas (PAdicBase.measurableSet_cosetBall hp m r), smul_apply, smul_eq_mul,
    Measure.restrict_apply (PAdicBase.measurableSet_cosetBall hp m r)]
  have hp0 : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hptop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hinv := ENNReal.mul_inv_cancel (pow_ne_zero n hp0) (ENNReal.pow_ne_top hptop)
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt (pow_pos (by omega) n)⟩
  have hφ_zmod : ∀ z, toZModPow p n (φ z) = (k : ZMod (p ^ n)) := fun z ↦ by
    rw [map_add, map_mul, map_pow, PAdicBase.toZModPow_natCast, PAdicBase.toZModPow_natCast,
      ← Nat.cast_pow, ZMod.natCast_self, zero_mul, zero_add]
  have hsub : ∀ {a b r₁ r₂ : ℕ}, (hab : a ≤ b) → (r₁ : ZMod (p ^ a)) = (r₂ : ZMod (p ^ a)) →
      cosetBall (p := p) b r₂ ⊆ cosetBall a r₁ := fun hab h z hz ↦ by
    rw [PAdicBase.mem_cosetBall_iff_toZModPow hp] at hz ⊢
    rw [← PAdicBase.castHom_toZModPow hab, hz, map_natCast, h]
  have hdisj : ∀ {a b r₁ r₂ : ℕ}, (hab : a ≤ b) → (r₁ : ZMod (p ^ a)) ≠ (r₂ : ZMod (p ^ a)) →
      cosetBall (p := p) a r₁ ∩ cosetBall b r₂ = ∅ := fun hab h ↦ by
    ext z; simp only [Set.mem_inter_iff, PAdicBase.mem_cosetBall_iff_toZModPow hp,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ↦ h (by rw [← h1, ← PAdicBase.castHom_toZModPow hab, h2, map_natCast])
  rcases le_total m n with hmn | hnm
  · have : NeZero (p ^ m) := ⟨Nat.ne_of_gt (pow_pos (by omega) m)⟩
    have hφ_m : ∀ z, toZModPow p m (φ z) = (k : ZMod (p ^ m)) := fun z ↦ by
      rw [← PAdicBase.castHom_toZModPow hmn, hφ_zmod z, map_natCast]
    by_cases hcong : (r : ZMod (p ^ m)) = (k : ZMod (p ^ m))
    · rw [show φ ⁻¹' cosetBall m r = Set.univ by
        ext z; simp [PAdicBase.mem_cosetBall_iff_toZModPow hp, hφ_m z, hcong],
        Set.inter_eq_right.mpr (hsub hmn hcong), measure_univ, PAdicBase.pAdicHaar_cosetBall, hinv]
    · rw [show φ ⁻¹' cosetBall m r = ∅ by
        ext z; simp [PAdicBase.mem_cosetBall_iff_toZModPow hp, hφ_m z, Ne.symm hcong],
        hdisj hmn hcong, measure_empty, mul_zero]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have : NeZero (p ^ (n + d)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
    have : NeZero (p ^ d) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
    by_cases hcong : (r : ZMod (p ^ n)) = (k : ZMod (p ^ n))
    · let diff : ℕ := ((r : ZMod (p ^ (n + d))) - (k : ZMod (p ^ (n + d)))).val
      let q₀ : ℕ := diff / p ^ n
      have hdiff_eq : p ^ n * q₀ = diff := by
        have hc := congr_arg (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right n d)) (ZMod (p ^ n)))
          (ZMod.natCast_zmod_val ((r : ZMod (p ^ (n + d))) - (k : ZMod (p ^ (n + d)))))
        rw [map_natCast, map_sub, map_natCast, map_natCast, hcong, sub_self] at hc
        have hv := congr_arg ZMod.val hc; rw [ZMod.val_natCast, ZMod.val_zero] at hv
        have hdm := Nat.div_add_mod diff (p ^ n); rwa [hv, add_zero] at hdm
      have hq₀_lt : q₀ < p ^ d := Nat.lt_of_mul_lt_mul_left (a := p ^ n)
        (pow_add p n d ▸ lt_of_le_of_lt (Nat.mul_div_le diff (p ^ n)) (ZMod.val_lt _))
      rw [show φ ⁻¹' cosetBall (n + d) r = cosetBall d q₀ by
        ext z; simp only [Set.mem_preimage, PAdicBase.mem_cosetBall_iff_toZModPow hp, φ, map_add,
          toZModPow_mul_pow hp n d z, PAdicBase.toZModPow_natCast, eq_sub_iff_add_eq.symm]
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · have hval := congr_arg ZMod.val hz
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (pow_add p n d ▸ Nat.mul_lt_mul_of_pos_left
            (PAdicBase.apprPow_lt hp d z) (pow_pos (by omega) n))] at hval
          rw [← PAdicBase.toZModPow_apprPow hp d z,
            Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) n) (hval.trans hdiff_eq.symm)]
        · rw [show apprPow d z = q₀ from by
            change (toZModPow p d z).val = q₀; rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt hq₀_lt],
            hdiff_eq]; exact ZMod.natCast_zmod_val _,
        Set.inter_eq_left.mpr (hsub (Nat.le_add_right n d) hcong.symm),
        PAdicBase.pAdicHaar_cosetBall, PAdicBase.pAdicHaar_cosetBall, pow_add,
        ENNReal.mul_inv (Or.inl (pow_ne_zero n hp0)) (Or.inl (ENNReal.pow_ne_top hptop)),
        ← mul_assoc, hinv, one_mul]
    · rw [show φ ⁻¹' cosetBall (n + d) r = ∅ by
        ext z; simp only [Set.mem_preimage, PAdicBase.mem_cosetBall_iff_toZModPow hp,
          Set.mem_empty_iff_false, iff_false]
        exact fun h1 ↦ hcong (by
          rw [← hφ_zmod z, ← PAdicBase.castHom_toZModPow (Nat.le_add_right n d), h1, map_natCast]),
        Set.inter_comm, hdisj (Nat.le_add_right n d) (Ne.symm hcong), measure_empty, mul_zero]
/-- Unit-scaling invariance of `pAdicHaar`: multiplication by any unit `u ∈ (ℤ_p)ˣ` preserves Haar
measure on `PAdicBase p` for any integer base `p ≥ 2`. -/
theorem map_mul_unit_pAdicHaar {p : ℕ} (hp : 2 ≤ p) (u : (PAdicBase p)ˣ) :
    (pAdicHaar hp).map (fun z : PAdicBase p ↦ (u : PAdicBase p) * z) = pAdicHaar hp := by
  let φ : PAdicBase p → PAdicBase p := fun z ↦ (u : PAdicBase p) * z
  have hφ_meas : Measurable φ := (continuous_const.mul continuous_id).measurable
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := {U : Set (PAdicBase p) | ∃ n k, U = cosetBall n k}) (B := fun _ : ℕ ↦ cosetBall 0 0)
    (PAdicBase.borel_eq_generateFrom_cosetBall hp) (PAdicBase.isPiSystem_cosetBall hp)
    (by ext z; simp [PAdicBase.mem_cosetBall_iff, PAdicBase.apprPow_zero hp]) (fun _ ↦ ⟨0, 0, rfl⟩)
    (fun _ ↦ by
      rw [Measure.map_apply hφ_meas (PAdicBase.measurableSet_cosetBall hp 0 0)]
      exact measure_ne_top _ _) ?_
  rintro _ ⟨n, k, rfl⟩
  rw [Measure.map_apply hφ_meas (PAdicBase.measurableSet_cosetBall hp n k)]
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt (pow_pos (by omega) n)⟩
  let k' : ℕ := (toZModPow p n (↑u⁻¹ : PAdicBase p) * (k : ZMod (p ^ n))).val
  have hu_mul : toZModPow p n (u : PAdicBase p) * toZModPow p n (↑u⁻¹ : PAdicBase p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hinv_mul : toZModPow p n (↑u⁻¹ : PAdicBase p) * toZModPow p n (u : PAdicBase p) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hpre : φ ⁻¹' cosetBall n k = cosetBall n k' := by
    ext z
    simp only [Set.mem_preimage, PAdicBase.mem_cosetBall_iff_toZModPow hp, φ, map_mul, k',
      ZMod.natCast_zmod_val]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, ← mul_assoc, hinv_mul, one_mul]
    · rw [h, ← mul_assoc, hu_mul, one_mul]
  rw [hpre, PAdicBase.pAdicHaar_cosetBall, PAdicBase.pAdicHaar_cosetBall]
private lemma range_mul_pow_eq_cosetBall_zero {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    Set.range (fun z : PAdicBase p ↦ (p : PAdicBase p) ^ n * z) = cosetBall n 0 := by
  induction n with
  | zero =>
    ext z
    simp [PAdicBase.mem_cosetBall_iff, PAdicBase.apprPow_zero hp]
  | succ n ih =>
    ext w
    simp only [Set.mem_range, PAdicBase.mem_cosetBall_iff, Nat.zero_mod]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨z, rfl⟩
      have : NeZero (p ^ (n + 1)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
      have hmem : (p : PAdicBase p) ^ (n + 1) * z ∈ cosetBall (n + 1) 0 := by
        rw [PAdicBase.mem_cosetBall_iff_toZModPow hp, map_mul, map_pow,
          PAdicBase.toZModPow_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, Nat.cast_zero]
      simpa [PAdicBase.mem_cosetBall_iff] using hmem
    · have hd0 : PAdicBase.digit hp 0 w = ⟨0, by omega⟩ := by
        apply Fin.ext
        change apprPow 1 w / p ^ 0 = 0
        rw [← PAdicBase.apprPow_mod_eq hp (Nat.succ_le_succ (Nat.zero_le n)) w, hw,
          Nat.zero_mod, Nat.zero_div]
      have hw' : (p : PAdicBase p) * PAdicBase.shift hp w = w := by
        have h := PAdicBase.mul_p_add_digit_zero hp w
        rw [hd0] at h
        simpa using h
      have hsh : PAdicBase.shift hp w ∈ cosetBall n 0 := by
        rw [PAdicBase.mem_cosetBall_iff, Nat.zero_mod]
        have h1 := PAdicBase.apprPow_mul_p_add hp (PAdicBase.shift hp w) ⟨0, by omega⟩ n
        simp only [Nat.cast_zero, add_zero, hw', hw] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (by omega)
      rw [← ih] at hsh
      rcases hsh with ⟨z, hz⟩
      dsimp only at hz
      exact ⟨z, by rw [pow_succ', mul_assoc, hz, hw']⟩
/-- General affine pushforward of `pAdicHaar` under `z ↦ u * p^n * z + b` for any integer base
`p ≥ 2`, unit `u ∈ (ℤ_p)ˣ`, exponent `n : ℕ`, and shift `b ∈ ℤ_p`. -/
theorem map_mul_unit_pow_add_pAdicHaar {p : ℕ} (hp : 2 ≤ p) (u : (PAdicBase p)ˣ)
    (n : ℕ) (b : PAdicBase p) :
    (pAdicHaar hp).map
        (fun z : PAdicBase p ↦ (u : PAdicBase p) * (p : PAdicBase p) ^ n * z + b) =
      ((p : ENNReal) ^ n) • (pAdicHaar hp).restrict
        (Set.range (fun z : PAdicBase p ↦ (u : PAdicBase p) * (p : PAdicBase p) ^ n * z + b)) := by
  let f₁ : PAdicBase p → PAdicBase p := fun z ↦ (u : PAdicBase p) * z
  let f₂ : PAdicBase p → PAdicBase p := fun z ↦ (p : PAdicBase p) ^ n * z + ((0 : ℕ) : PAdicBase p)
  let f₃ : PAdicBase p → PAdicBase p := fun z ↦ b + z
  have hf₁ : Measurable f₁ := (continuous_const.mul continuous_id).measurable
  have hf₂ : Measurable f₂ := ((continuous_const.mul continuous_id).add continuous_const).measurable
  have hf₃ : Measurable f₃ := (continuous_const.add continuous_id).measurable
  have hcomp : (fun z : PAdicBase p ↦ (u : PAdicBase p) * (p : PAdicBase p) ^ n * z + b) =
      f₃ ∘ (f₂ ∘ f₁) := funext fun z ↦ by simp only [Function.comp_apply, f₁, f₂, f₃]; ring
  have hrange : Set.range (fun z : PAdicBase p ↦
      (u : PAdicBase p) * (p : PAdicBase p) ^ n * z + b) = f₃ '' cosetBall n 0 := by
    rw [← range_mul_pow_eq_cosetBall_zero hp n]
    ext w
    simp only [Set.mem_range, Set.mem_image, f₃]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(p : PAdicBase p) ^ n * ((u : PAdicBase p) * z), ⟨(u : PAdicBase p) * z, rfl⟩,
        by ring⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨(↑u⁻¹ : PAdicBase p) * z, ?_⟩
      rw [mul_comm (u : PAdicBase p), mul_assoc, ← mul_assoc (u : PAdicBase p), Units.mul_inv,
        one_mul, add_comm]
  have hmap_restrict : ((pAdicHaar hp).restrict (cosetBall n 0)).map f₃ =
      (pAdicHaar hp).restrict (f₃ '' cosetBall n 0) := by
    have himg_eq : f₃ '' cosetBall n 0 = (fun z : PAdicBase p ↦ -b + z) ⁻¹' cosetBall n 0 := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, f₃]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by simpa [← h] using hw, fun hz ↦ ⟨-b + z, hz, by ring⟩⟩
    have himg_meas : MeasurableSet (f₃ '' cosetBall n 0) := by
      rw [himg_eq]
      exact (PAdicBase.measurableSet_cosetBall hp n 0).preimage
        (continuous_const.add continuous_id).measurable
    ext A hA
    rw [Measure.map_apply hf₃ hA, Measure.restrict_apply (hA.preimage hf₃),
      Measure.restrict_apply hA]
    have hinv : (pAdicHaar hp).map f₃ = pAdicHaar hp := map_add_left_eq_self _ b
    conv_rhs => rw [← hinv, Measure.map_apply hf₃ (hA.inter himg_meas)]
    rw [Set.preimage_inter, Set.preimage_image_eq _ (fun _ _ h ↦ add_left_cancel h)]
  rw [hrange]
  conv_lhs => rw [hcomp]
  rw [← Measure.map_map hf₃ (hf₂.comp hf₁), ← Measure.map_map hf₂ hf₁,
    map_mul_unit_pAdicHaar hp u, map_mul_pow_add_pAdicHaar hp n 0, Measure.map_smul, hmap_restrict]
  exact hf₃.aemeasurable
/-- Affine change-of-variables formula on `PAdicBase p` (`2 ≤ p`) for any unit `u ∈ (ℤ_p)ˣ`,
exponent `n : ℕ`, and shift `b ∈ ℤ_p` (general-base form of eq. 1698 in `prop:decomposition`). -/
theorem setIntegral_affine_unit_pow_pAdicHaar {p : ℕ} (hp : 2 ≤ p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : PAdicBase p → E) (u : (PAdicBase p)ˣ)
    (n : ℕ) (b : PAdicBase p) :
    ∫ z in Set.range (fun w : PAdicBase p ↦ (u : PAdicBase p) * (p : PAdicBase p) ^ n * w + b),
        f z ∂(pAdicHaar hp) =
      ((p : ℝ) ^ n)⁻¹ •
        ∫ z, f ((u : PAdicBase p) * (p : PAdicBase p) ^ n * z + b) ∂(pAdicHaar hp) := by
  have : CompactSpace (PAdicBase p) := PAdicBase.compactSpace_of_two_le hp
  let φ : PAdicBase p → PAdicBase p :=
    fun z ↦ (u : PAdicBase p) * (p : PAdicBase p) ^ n * z + b
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have h1 : (u : PAdicBase p) * ((p : PAdicBase p) ^ n * x) =
        (u : PAdicBase p) * ((p : PAdicBase p) ^ n * y) := by
      simpa [φ, mul_assoc] using add_right_cancel hxy
    have h2 : (p : PAdicBase p) ^ n * x + ((0 : ℕ) : PAdicBase p) =
        (p : PAdicBase p) ^ n * y + ((0 : ℕ) : PAdicBase p) := by
      simpa [← mul_assoc] using congr_arg ((↑u⁻¹ : PAdicBase p) * ·) h1
    exact mul_pow_add_injective hp n 0 h2
  have h1 := (hφ_cont.isClosedEmbedding hφ_inj).integral_map (μ := pAdicHaar hp) f
  rw [map_mul_unit_pow_add_pAdicHaar hp u n b, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] at h1
  rw [← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))), one_smul]
/-- Atomlessness of `pAdicHaar`: every singleton has Haar measure zero for `2 ≤ p`. -/
theorem pAdicHaar_singleton {p : ℕ} (hp : 2 ≤ p) (b : PAdicBase p) :
    pAdicHaar hp {b} = 0 := by
  have hle : ∀ n : ℕ, (pAdicHaar hp {b}).toReal ≤ ((p : ℝ)⁻¹) ^ n := fun n ↦ by
    have hsub : ({b} : Set (PAdicBase p)) ⊆ cosetBall n (apprPow n b) :=
      Set.singleton_subset_iff.mpr (by
        rw [PAdicBase.mem_cosetBall_iff, Nat.mod_eq_of_lt (PAdicBase.apprPow_lt hp n b)])
    have hm : pAdicHaar hp {b} ≤ ((p : ENNReal) ^ n)⁻¹ :=
      (measure_mono hsub).trans_eq (PAdicBase.pAdicHaar_cosetBall hp n _)
    have hne : ((p : ENNReal) ^ n)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
    simpa [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, inv_pow] using
      ENNReal.toReal_mono hne hm
  have htend : Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p)))
  have h0 : (pAdicHaar hp {b}).toReal = 0 :=
    le_antisymm (ge_of_tendsto' htend hle) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
/-- Proposition `prop:decomposition` (eq. 1698): general affine change-of-variables formula on
`PAdicBase p` for prime `p` and all `a, b ∈ ℤ_p` (including `a = 0`). -/
theorem setIntegral_affine_pAdicHaar {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : PAdicBase p → E) (a b : PAdicBase p) :
    ∫ z in Set.range (fun w : PAdicBase p ↦ a * w + b),
        f z ∂(pAdicHaar (Fact.out : p.Prime).two_le) =
      ‖PAdicBase.padicIntRingEquiv p a‖ •
        ∫ z, f (a * z + b) ∂(pAdicHaar (Fact.out : p.Prime).two_le) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases ha : a = 0
  · subst ha
    have hrange : Set.range (fun w : PAdicBase p ↦ (0 : PAdicBase p) * w + b) = {b} := by
      ext z
      simp only [zero_mul, zero_add, Set.mem_range, Set.mem_singleton_iff, exists_const, eq_comm]
    rw [hrange, Measure.restrict_eq_zero.mpr (pAdicHaar_singleton hp b), integral_zero_measure,
      map_zero, norm_zero, zero_smul]
  · let e := PAdicBase.padicIntRingEquiv p
    have hea : e a ≠ 0 := fun h ↦ ha (e.injective (by simpa using h))
    let n : ℕ := (e a).valuation
    let u : (PAdicBase p)ˣ := Units.map e.symm.toMonoidHom (PadicInt.unitCoeff hea)
    have ha_eq : a = (u : PAdicBase p) * (p : PAdicBase p) ^ n := by
      have hspec := congr_arg e.symm (PadicInt.unitCoeff_spec hea)
      simpa [e, u, n] using hspec
    have hnorm : ‖e a‖ = ((p : ℝ) ^ n)⁻¹ := by
      rw [PadicInt.norm_eq_zpow_neg_valuation hea, zpow_neg, zpow_natCast]
    rw [hnorm]
    simpa [ha_eq] using setIntegral_affine_unit_pow_pAdicHaar hp f u n b
/-- Change of variables on a coset ball `k + p^n ℤ_p`: the `a = p^n, b = k` specialization of
`setIntegral_affine_unit_pow_pAdicHaar` and `setIntegral_affine_pAdicHaar` (eq. 1698 of
`prop:decomposition`). -/
theorem setIntegral_cosetBall_eq_smul_integral {p : ℕ} (hp : 2 ≤ p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : PAdicBase p → E) (n k : ℕ) :
    ∫ z in cosetBall n k, f z ∂(pAdicHaar hp) =
      ((p : ℝ) ^ n)⁻¹ •
        ∫ z, f ((p : PAdicBase p) ^ n * z + (k : PAdicBase p)) ∂(pAdicHaar hp) := by
  have : CompactSpace (PAdicBase p) := PAdicBase.compactSpace_of_two_le hp
  let φ : PAdicBase p → PAdicBase p := fun z ↦ (p : PAdicBase p) ^ n * z + (k : PAdicBase p)
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
  have h1 := (hφ_cont.isClosedEmbedding (mul_pow_add_injective hp n k)).integral_map
    (μ := pAdicHaar hp) f
  rw [map_mul_pow_add_pAdicHaar hp n k, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] at h1
  rw [← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))), one_smul]
/-- Proposition `prop:decomposition` (eq. 1702): averaging decomposition of the Haar integral. -/
theorem integral_pAdicHaar_eq_avg_sum {p : ℕ} (hp : 2 ≤ p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : PAdicBase p → E}
    (hf : Integrable f (pAdicHaar hp)) (n : ℕ) :
    ∫ z, f z ∂(pAdicHaar hp) = ((p : ℝ) ^ n)⁻¹ • ∑ k ∈ Finset.range (p ^ n),
      ∫ z, f ((p : PAdicBase p) ^ n * z + (k : PAdicBase p)) ∂(pAdicHaar hp) := by
  rw [integral_pAdicHaar_eq_sum_cosetBall hp hf n, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ setIntegral_cosetBall_eq_smul_integral hp f n k
/-- Specialization of eq. (1702) to `n = 1` indexed by `Fin p`. -/
theorem integral_pAdicHaar_eq_avg_sum_fin {p : ℕ} (hp : 2 ≤ p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : PAdicBase p → E}
    (hf : Integrable f (pAdicHaar hp)) :
    ∫ z, f z ∂(pAdicHaar hp) = ((p : ℝ)⁻¹) • ∑ j : Fin p,
      ∫ z, f ((p : PAdicBase p) * z + (j.val : PAdicBase p)) ∂(pAdicHaar hp) := by
  have h := integral_pAdicHaar_eq_avg_sum hp hf 1
  simp only [pow_one] at h; rw [h, ← Fin.sum_univ_eq_sum_range]
private lemma integral_of_isLocallyConstantMod {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {f : PAdicBase p → ℂ} (hf : IsLocallyConstantMod n f) :
    ∫ z, f z ∂(pAdicHaar hp) =
      ((p : ℂ) ^ n)⁻¹ * ∑ k ∈ Finset.range (p ^ n), f (k : PAdicBase p) := by
  have : CompactSpace (PAdicBase p) := PAdicBase.compactSpace_of_two_le hp
  rw [integral_pAdicHaar_eq_sum_cosetBall hp
    ((hf.continuous hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_congr_fun (g := fun _ ↦ f (k : PAdicBase p))
      (PAdicBase.measurableSet_cosetBall hp n k) (fun z hz ↦
        hf z _ (by rw [PAdicBase.mem_cosetBall_iff] at hz; rw [PAdicBase.apprPow_natCast hp, hz])),
    setIntegral_const, Measure.real_def, PAdicBase.pAdicHaar_cosetBall, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, Complex.real_smul]; push_cast; rfl
/-- Remark L1665–1675 (eq. 1669): Haar integral as limit of base-`p` Riemann sums. -/
theorem tendsto_riemannSum_pAdicHaar {p : ℕ} (hp : 2 ≤ p) {f : PAdicBase p → ℂ}
    (hf : Continuous f) :
    Tendsto (fun N : ℕ ↦ ((p : ℂ) ^ N)⁻¹ * ∑ k ∈ Finset.range (p ^ N), f (k : PAdicBase p))
      atTop (nhds (∫ z, f z ∂(pAdicHaar hp))) := by
  have : CompactSpace (PAdicBase p) := PAdicBase.compactSpace_of_two_le hp
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let g : ℕ → PAdicBase p → ℂ := fun N z ↦ f (apprPow N z : PAdicBase p)
  have hlc : ∀ N, IsLocallyConstantMod N (g N) := fun N _ _ hxy ↦ by simp [g, hxy]
  simp_rw [← show ∀ N, ∫ z, g N z ∂(pAdicHaar hp) =
      ((p : ℂ) ^ N)⁻¹ * ∑ k ∈ Finset.range (p ^ N), f (k : PAdicBase p) from fun N ↦ by
    rw [integral_of_isLocallyConstantMod hp (hlc N)]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [g, PAdicBase.apprPow_natCast hp, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun N ↦ ((hlc N).continuous hp).aestronglyMeasurable) (integrable_const M)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hM _ (Set.mem_univ _))
    (Eventually.of_forall fun z ↦ (hf.tendsto z).comp (tendsto_apprPow_natCast hp z))
end SchwartzBruhatAndDecomposition
/-! ### 2. Pontryagin Duality, `q`-Adic Fractional Part, and Local Additive Characters -/
section PadicCharactersAndFourier
private noncomputable def exp2pi (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
private lemma exp2pi_int (k : ℤ) : exp2pi (k : ℂ) = 1 := by
  rw [exp2pi, mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I k
private lemma norm_exp2pi_real (r : ℝ) : ‖exp2pi (r : ℂ)‖ = 1 := by
  rw [exp2pi, show 2 * Real.pi * Complex.I * (r : ℂ) = (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)
    by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
private lemma exp2pi_div_eq_one_iff {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k : ℤ) :
    exp2pi ((k : ℂ) / (p : ℂ) ^ n) = 1 ↔ ((p ^ n : ℕ) : ℤ) ∣ k := by
  have hp_c : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨fun h1 ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
    have hkc : (k : ℂ) / (p : ℂ) ^ n = (q : ℂ) := mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (by linear_combination hq)
    exact ⟨q, by exact_mod_cast (show (k : ℂ) = (p : ℂ) ^ n * (q : ℂ) by
      rw [mul_comm]; exact (div_eq_iff hp_c).mp hkc)⟩
  · rw [show (k : ℂ) / (p : ℂ) ^ n = (q : ℂ) by
      rw [show (k : ℂ) = (p : ℂ) ^ n * (q : ℂ) by exact_mod_cast hq, mul_div_cancel_left₀ _ hp_c],
      exp2pi_int]
private lemma exp2pi_div_eq_of_dvd_sub {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {b c : ℤ}
    (h : ((p ^ n : ℕ) : ℤ) ∣ b - c) :
    exp2pi ((b : ℂ) / (p : ℂ) ^ n) = exp2pi ((c : ℂ) / (p : ℂ) ^ n) := by
  have h1 := (exp2pi_div_eq_one_iff hp n (b - c)).mpr h
  rwa [exp2pi, Int.cast_sub, sub_div, mul_sub, Complex.exp_sub,
    div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h1
private lemma norm_pow_mul_le_one {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} (hx : x ≠ 0) :
    ‖(q : ℚ_[q]) ^ (-x.valuation).toNat * x‖ ≤ 1 := by
  rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, inv_pow,
    ← zpow_natCast (q : ℝ), ← zpow_neg,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)
private lemma padic_approx_sub_le_one {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} (hx : x ≠ 0) :
    let m : ℕ := (-x.valuation).toNat
    ‖x - ((PadicInt.appr ⟨(q : ℚ_[q]) ^ m * x, norm_pow_mul_le_one hx⟩ m : ℤ) : ℚ_[q]) /
      (q : ℚ_[q]) ^ m‖ ≤ 1 := by
  dsimp only; set m : ℕ := (-x.valuation).toNat
  let y : ℤ_[q] := ⟨(q : ℚ_[q]) ^ m * x, norm_pow_mul_le_one hx⟩; let a : ℕ := PadicInt.appr y m
  have hqm : (q : ℚ_[q]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Fact.out : q.Prime).pos) m
  have hsp : ‖(((y - (a : ℤ_[q]) : ℤ_[q]) : ℚ_[q]))‖ ≤ ((q : ℝ) ^ m)⁻¹ := by
    simpa [PadicInt.norm_def, zpow_neg, zpow_natCast] using
      (PadicInt.norm_le_pow_iff_mem_span_pow (y - (a : ℤ_[q])) m).mpr (PadicInt.appr_spec m y)
  rw [show x - ((a : ℤ) : ℚ_[q]) / (q : ℚ_[q]) ^ m =
      (((y - (a : ℤ_[q]) : ℤ_[q]) : ℚ_[q])) / (q : ℚ_[q]) ^ m by
    change _ = ((q : ℚ_[q]) ^ m * x - (a : ℚ_[q])) / (q : ℚ_[q]) ^ m; rw [Int.cast_natCast]
    field_simp, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_right hsp hqm_pos.le).trans_eq (inv_mul_cancel₀ hqm_pos.ne')
private lemma div_pow_scale {R : Type*} [Field R] {q : ℕ} (hq : (q : R) ≠ 0) (a : ℤ)
    {m N : ℕ} (h : m ≤ N) :
    (((a * (q : ℤ) ^ (N - m) : ℤ) : R)) / (q : R) ^ N = (a : R) / (q : R) ^ m := by
  push_cast; rw [show (q : R) ^ N = (q : R) ^ m * (q : R) ^ (N - m) by
    rw [← pow_add, Nat.add_sub_of_le h], mul_div_mul_right _ _ (pow_ne_zero (N - m) hq)]
private noncomputable def padicAddCharFun (q : ℕ) [Fact q.Prime] (x : ℚ_[q]) : ℂ := by
  classical exact if hx : x = 0 then 1 else
      exp2pi ((PadicInt.appr ⟨(q : ℚ_[q]) ^ (-x.valuation).toNat * x, norm_pow_mul_le_one hx⟩
        (-x.valuation).toNat : ℂ) / (q : ℂ) ^ (-x.valuation).toNat)
private lemma padicAddCharFun_eq_of_norm_sub_le_one_aux {q : ℕ} [Fact q.Prime] {x : ℚ_[q]}
    {a : ℤ} {k : ℕ} (h : ‖x - (a : ℚ_[q]) / (q : ℚ_[q]) ^ k‖ ≤ 1) :
    padicAddCharFun q x = exp2pi ((a : ℂ) / (q : ℂ) ^ k) := by
  have hq_ne : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hdiff_exp : ∀ (b c : ℤ) (N : ℕ), ‖((b : ℚ_[q]) - (c : ℚ_[q])) / (q : ℚ_[q]) ^ N‖ ≤ 1 →
      exp2pi ((b : ℂ) / (q : ℂ) ^ N) = exp2pi ((c : ℂ) / (q : ℂ) ^ N) := fun b c N hbc ↦ by
    have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow ((b - c : ℤ) : ℤ_[q]) N).mp (by
      rw [PadicInt.norm_def, Int.cast_sub, zpow_neg, zpow_natCast, ← one_div,
        le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Fact.out : q.Prime).pos) N)]
      simpa [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] using hbc)
    rw [Ideal.mem_span_singleton, PadicInt.pow_p_dvd_int_iff] at hmem
    exact exp2pi_div_eq_of_dvd_sub (Fact.out : q.Prime).two_le N (by simpa using hmem)
  by_cases hx : x = 0
  · subst hx; simpa [padicAddCharFun, exp2pi] using
      hdiff_exp 0 a k (by simpa [zero_div, sub_div] using h)
  · set m : ℕ := (-x.valuation).toNat; set N : ℕ := max m k
    let a₀ : ℕ := PadicInt.appr ⟨(q : ℚ_[q]) ^ m * x, norm_pow_mul_le_one hx⟩ m
    let b : ℤ := (a₀ : ℤ) * (q : ℤ) ^ (N - m); let c : ℤ := a * (q : ℤ) ^ (N - k)
    have hdef : padicAddCharFun q x = exp2pi ((a₀ : ℂ) / (q : ℂ) ^ m) := by
      classical simp [padicAddCharFun, hx, a₀, m]
    have heq := hdiff_exp b c N (by
      rw [sub_div, div_pow_scale hq_ne (a₀ : ℤ) (le_max_left m k),
        div_pow_scale hq_ne a (le_max_right m k),
        show ((a₀ : ℤ) : ℚ_[q]) / (q : ℚ_[q]) ^ m - (a : ℚ_[q]) / (q : ℚ_[q]) ^ k =
          (x - (a : ℚ_[q]) / (q : ℚ_[q]) ^ k) + (-(x - ((a₀ : ℤ) : ℚ_[q]) / (q : ℚ_[q]) ^ m)) by
            ring]
      exact (Padic.nonarchimedean _ _).trans
        (max_le h (by rw [norm_neg]; exact padic_approx_sub_le_one hx)))
    rw [hdef]; rwa [show (b : ℂ) / (q : ℂ) ^ N = (a₀ : ℂ) / (q : ℂ) ^ m by
      simpa [b] using div_pow_scale hq_c (a₀ : ℤ) (le_max_left m k),
      div_pow_scale hq_c a (le_max_right m k)] at heq
private lemma exists_rat_approx_padic {q : ℕ} [Fact q.Prime] (x : ℚ_[q]) :
    ∃ (a : ℤ) (k : ℕ), ‖x - (a : ℚ_[q]) / (q : ℚ_[q]) ^ k‖ ≤ 1 := by
  classical exact if hx : x = 0 then ⟨0, 0, by simp [hx]⟩ else ⟨_, _, padic_approx_sub_le_one hx⟩
/-- The standard unitary additive character `x ↦ exp(2πi {x}_q)` on `ℚ_[q]` (eqs. 1772, 1905). -/
noncomputable def padicAddChar (q : ℕ) [Fact q.Prime] : AddChar ℚ_[q] ℂ where
  toFun := padicAddCharFun q
  map_zero_eq_one' := by classical simp [padicAddCharFun]
  map_add_eq_mul' x y := by
    obtain ⟨a, m, hx⟩ := exists_rat_approx_padic x; obtain ⟨b, n, hy⟩ := exists_rat_approx_padic y
    set N : ℕ := max m n
    have hq_ne : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    have hxy : ‖(x + y) -
        ((a * (q : ℤ) ^ (N - m) + b * (q : ℤ) ^ (N - n) : ℤ) : ℚ_[q]) / (q : ℚ_[q]) ^ N‖ ≤ 1 := by
      rw [show (x + y) - ((a * (q : ℤ) ^ (N - m) + b * (q : ℤ) ^ (N - n) : ℤ) : ℚ_[q]) /
          (q : ℚ_[q]) ^ N = (x - (a : ℚ_[q]) / (q : ℚ_[q]) ^ m) +
            (y - (b : ℚ_[q]) / (q : ℚ_[q]) ^ n) by
        rw [Int.cast_add, add_div, div_pow_scale hq_ne a (le_max_left m n),
          div_pow_scale hq_ne b (le_max_right m n)]; ring]
      exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
    rw [padicAddCharFun_eq_of_norm_sub_le_one_aux hxy, padicAddCharFun_eq_of_norm_sub_le_one_aux hx,
      padicAddCharFun_eq_of_norm_sub_le_one_aux hy, exp2pi, exp2pi, exp2pi, ← Complex.exp_add,
      ← mul_add, Int.cast_add, add_div, div_pow_scale hq_c a (le_max_left m n),
      div_pow_scale hq_c b (le_max_right m n)]
theorem padicAddChar_eq_of_norm_sub_le_one {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} {a : ℤ} {k : ℕ}
    (h : ‖x - (a : ℚ_[q]) / (q : ℚ_[q]) ^ k‖ ≤ 1) :
    padicAddChar q x = Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (q : ℂ) ^ k)) :=
  padicAddCharFun_eq_of_norm_sub_le_one_aux h
theorem padicAddChar_eq_one_of_norm_le_one {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} (hx : ‖x‖ ≤ 1) :
    padicAddChar q x = 1 := by
  simpa using padicAddChar_eq_of_norm_sub_le_one (q := q) (x := x) (a := 0) (k := 0) (by simpa)
theorem norm_padicAddChar {q : ℕ} [Fact q.Prime] (x : ℚ_[q]) : ‖padicAddChar q x‖ = 1 := by
  obtain ⟨a, k, hx⟩ := exists_rat_approx_padic x
  rw [padicAddChar_eq_of_norm_sub_le_one hx, show Complex.exp _ = exp2pi
    (((a : ℝ) / (q : ℝ) ^ k : ℝ) : ℂ) by simp [exp2pi]]; exact norm_exp2pi_real _
theorem padicAddChar_inv_prime (q : ℕ) [Fact q.Prime] :
    padicAddChar q ((q : ℚ_[q])⁻¹) = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) := by
  simpa [div_eq_mul_inv, mul_assoc] using padicAddChar_eq_of_norm_sub_le_one (q := q)
    (x := (q : ℚ_[q])⁻¹) (a := 1) (k := 1) (by simp [one_div])
theorem padicAddChar_inv_prime_ne_one (q : ℕ) [Fact q.Prime] :
    padicAddChar q ((q : ℚ_[q])⁻¹) ≠ 1 := by
  rw [padicAddChar_inv_prime, show Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) =
    exp2pi (((1 : ℤ) : ℂ) / (q : ℂ) ^ 1) by simp [exp2pi, div_eq_mul_inv, mul_assoc],
    ne_eq, exp2pi_div_eq_one_iff (Fact.out : q.Prime).two_le 1 1]
  intro hdvd; have hle := Int.le_of_dvd (by norm_num) hdvd
  have := (Fact.out : q.Prime).two_le; simp at hle; omega
theorem continuous_padicAddChar (q : ℕ) [Fact q.Prime] : Continuous (padicAddChar q) := by
  rw [continuous_iff_continuousAt]; intro x
  refine ContinuousAt.congr (f := fun _ ↦ padicAddChar q x) continuousAt_const ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [show padicAddChar q y = padicAddChar q x * padicAddChar q (y - x) by
    rw [← AddChar.map_add_eq_mul, add_sub_cancel],
    padicAddChar_eq_one_of_norm_le_one (x := y - x)
      (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)), mul_one]
private lemma exp_apprPow_eq_of_toZModPow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k : ℤ)
    (z : PAdicBase p) (m : ℤ) (hm : toZModPow p n z = (m : ZMod (p ^ n))) :
    exp2pi ((k : ℂ) * (apprPow n z : ℂ) / (p : ℂ) ^ n) =
      exp2pi ((k : ℂ) * (m : ℂ) / (p : ℂ) ^ n) := by
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt (pow_pos (by omega) n)⟩
  simpa using exp2pi_div_eq_of_dvd_sub hp n (show ((p ^ n : ℕ) : ℤ) ∣ k * (apprPow n z : ℤ) - k * m
    by rw [← mul_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, PAdicBase.toZModPow_apprPow hp, hm, sub_self, mul_zero])
/-- Pontryagin duality character `z ↦ exp(2πi (k [z]_{p^n} / p^n))` on `PAdicBase p` (eq. 1790). -/
noncomputable def pAdicBaseChar {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k : ℤ) :
    AddChar (PAdicBase p) ℂ where
  toFun z := exp2pi ((k : ℂ) * (apprPow n z : ℂ) / (p : ℂ) ^ n)
  map_zero_eq_one' := by
    simp [exp2pi, show apprPow n (0 : PAdicBase p) = 0 by
      simpa using PAdicBase.apprPow_natCast hp n 0]
  map_add_eq_mul' x y := by
    rw [exp_apprPow_eq_of_toZModPow hp n k (x + y) ((apprPow n x : ℤ) + (apprPow n y : ℤ))
      (by rw [map_add, ← PAdicBase.toZModPow_apprPow hp, ← PAdicBase.toZModPow_apprPow hp]
          push_cast; rfl), exp2pi, exp2pi, exp2pi, Int.cast_add, mul_add, add_div, mul_add,
      Complex.exp_add]; simp
/-- Eq. (1803): on rational integers `m ∈ ℤ`, `e^{2πi {(k/p^n) m}_p} = e^{2πi k m / p^n}`. -/
theorem pAdicBaseChar_intCast {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k m : ℤ) :
    pAdicBaseChar hp n k (m : PAdicBase p) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (m : ℂ) / (p : ℂ) ^ n)) :=
  exp_apprPow_eq_of_toZModPow hp n k (m : PAdicBase p) m (PAdicBase.toZModPow_intCast p n m)
theorem continuous_pAdicBaseChar {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k : ℤ) :
    Continuous (pAdicBaseChar hp n k) :=
  (show IsLocallyConstantMod n (pAdicBaseChar hp n k) from fun _ _ hxy ↦ by
    change exp2pi _ = exp2pi _; rw [hxy]).continuous hp
theorem norm_pAdicBaseChar {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k : ℤ) (z : PAdicBase p) :
    ‖pAdicBaseChar hp n k z‖ = 1 := by
  change ‖exp2pi ((k : ℂ) * (apprPow n z : ℂ) / (p : ℂ) ^ n)‖ = 1
  rw [show (k : ℂ) * (apprPow n z : ℂ) / (p : ℂ) ^ n =
    (((k : ℝ) * (apprPow n z : ℝ) / (p : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl]
  exact norm_exp2pi_real _
private lemma sum_geom_exp_div {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (p ^ n), (exp2pi ((k : ℂ) / (p : ℂ) ^ n)) ^ j =
      if ((p ^ n : ℕ) : ℤ) ∣ k then (p : ℂ) ^ n else 0 := by
  set ζ : ℂ := exp2pi ((k : ℂ) / (p : ℂ) ^ n)
  have hp_c : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  by_cases hdvd : ((p ^ n : ℕ) : ℤ) ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h,
      show ζ = 1 from (exp2pi_div_eq_one_iff hp n k).mpr hdvd]; simp
  · rw [geom_sum_eq (mt (exp2pi_div_eq_one_iff hp n k).mp hdvd), show ζ ^ (p ^ n) = 1 by
      simp only [ζ, exp2pi, ← Complex.exp_nat_mul, Nat.cast_pow]
      rw [show (p : ℂ) ^ n * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (p : ℂ) ^ n)) =
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) by field_simp]; exact exp2pi_int k,
      sub_self, zero_div, ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
/-- Character orthogonality on `PAdicBase p`. -/
theorem integral_pAdicBaseChar {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (k : ℤ) :
    ∫ z, pAdicBaseChar hp n k z ∂(pAdicHaar hp) = if ((p ^ n : ℕ) : ℤ) ∣ k then 1 else 0 := by
  rw [integral_of_isLocallyConstantMod hp (show IsLocallyConstantMod n (pAdicBaseChar hp n k) from
      fun _ _ hxy ↦ by change exp2pi _ = exp2pi _; rw [hxy]),
    show (∑ j ∈ Finset.range (p ^ n), pAdicBaseChar hp n k (j : PAdicBase p)) =
      ∑ j ∈ Finset.range (p ^ n), (exp2pi ((k : ℂ) / (p : ℂ) ^ n)) ^ j from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Int.cast_natCast j, pAdicBaseChar_intCast, exp2pi, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring, sum_geom_exp_div hp n k]
  have hp_c : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  split_ifs <;> simp [inv_mul_cancel₀ hp_c]
/-- Fourier coefficient `f̂(k / p^n) = ∫_{ℤ_p} f(z) e^{-2πi {(k/p^n) z}_p} dz` (eq. 1817). -/
noncomputable def pAdicFourierCoeff {p : ℕ} (hp : 2 ≤ p) (f : PAdicBase p → ℂ)
    (n : ℕ) (k : ℤ) : ℂ := ∫ z, f z * pAdicBaseChar hp n (-k) z ∂(pAdicHaar hp)
/-- Finite Fourier inversion on `PAdicBase p` for any function locally constant mod `p^n`. -/
theorem pAdicFourierInversion_of_isLocallyConstantMod {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {f : PAdicBase p → ℂ} (hf : IsLocallyConstantMod n f) (z : PAdicBase p) :
    f z = ∑ k ∈ Finset.range (p ^ n), pAdicFourierCoeff hp f n k * pAdicBaseChar hp n k z := by
  have : CompactSpace (PAdicBase p) := PAdicBase.compactSpace_of_two_le hp
  simp_rw [show ∀ k : ℕ, pAdicFourierCoeff hp f n k * pAdicBaseChar hp n k z =
      ∫ w, f w * pAdicBaseChar hp n k (z - w) ∂(pAdicHaar hp) from fun k ↦ by
    unfold pAdicFourierCoeff; rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    have hneg : pAdicBaseChar hp n (-(k : ℤ)) w = pAdicBaseChar hp n k (-w) := by
      symm; rw [show pAdicBaseChar hp n (k : ℤ) (-w) =
          exp2pi (((k : ℤ) : ℂ) * ((-(apprPow n w : ℤ) : ℤ) : ℂ) / (p : ℂ) ^ n) from
        exp_apprPow_eq_of_toZModPow hp n k (-w) (-(apprPow n w : ℤ))
          (by rw [map_neg, ← PAdicBase.toZModPow_apprPow hp]; push_cast; rfl)]
      change exp2pi _ = exp2pi _; congr 1; push_cast; ring
    dsimp only; rw [hneg, mul_assoc, ← AddChar.map_add_eq_mul, add_comm (-w), ← sub_eq_add_neg]]
  rw [← integral_finsetSum _ (f := fun (k : ℕ) w ↦ f w * pAdicBaseChar hp n k (z - w)) fun k _ ↦
    ((hf.continuous hp).mul ((continuous_pAdicBaseChar hp n k).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  simp_rw [show ∀ w : PAdicBase p,
      ∑ k ∈ Finset.range (p ^ n), f w * pAdicBaseChar hp n k (z - w) =
        (cosetBall n (apprPow n z)).indicator (fun _ ↦ ((p : ℂ) ^ n) * f z) w from fun w ↦ by
    rw [← Finset.mul_sum]
    simp_rw [show ∀ k : ℕ, pAdicBaseChar hp n k (z - w) =
        (exp2pi (((apprPow n (z - w) : ℤ) : ℂ) / (p : ℂ) ^ n)) ^ k from fun k ↦ by
      change exp2pi _ = (exp2pi _) ^ k; rw [exp2pi, exp2pi, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring, sum_geom_exp_div hp n (apprPow n (z - w) : ℤ)]
    have hdvd_iff : ((p ^ n : ℕ) : ℤ) ∣ (apprPow n (z - w) : ℤ) ↔
        w ∈ cosetBall n (apprPow n z) := by
      have : NeZero (p ^ n) := ⟨Nat.ne_of_gt (pow_pos (by omega) n)⟩
      rw [PAdicBase.mem_cosetBall_iff_toZModPow hp, PAdicBase.toZModPow_apprPow hp n z,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, PAdicBase.toZModPow_apprPow hp,
        map_sub, sub_eq_zero, eq_comm]
    by_cases hmem : w ∈ cosetBall n (apprPow n z)
    · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd (hdvd_iff.mpr hmem) h,
        mul_comm, hf w z (by
          rw [PAdicBase.mem_cosetBall_iff,
            Nat.mod_eq_of_lt (PAdicBase.apprPow_lt hp n z)] at hmem; exact hmem)]
    · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd (hdvd_iff.mp h) hmem,
        mul_zero]]
  rw [integral_indicator_const _ (PAdicBase.measurableSet_cosetBall hp n _), Measure.real_def,
    PAdicBase.pAdicHaar_cosetBall, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Complex.real_smul]; push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))), one_mul]
/-- Canonical real additive character `e_∞(x) = exp(2πi x)` on `ℝ` (eq. 1905). -/
noncomputable def realAddChar : AddChar ℝ ℂ :=
  { toFun := fun x ↦ exp2pi (x : ℂ), map_zero_eq_one' := by simp [exp2pi]
    map_add_eq_mul' := fun _ _ ↦ by simp [exp2pi, mul_add, Complex.exp_add] }
theorem continuous_realAddChar : Continuous realAddChar :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
theorem norm_realAddChar (x : ℝ) : ‖realAddChar x‖ = 1 := norm_exp2pi_real x
/-- Canonical complex additive character `e_∞(z) = exp(2πi (2 Re z))` on `ℂ` (eq. 1905). -/
noncomputable def complexAddChar : AddChar ℂ ℂ :=
  { toFun := fun z ↦ exp2pi ((2 * z.re : ℝ) : ℂ), map_zero_eq_one' := by simp [exp2pi]
    map_add_eq_mul' := fun x y ↦ by
      change exp2pi ((2 * (x + y).re : ℝ) : ℂ) = _; simp [exp2pi, mul_add, Complex.exp_add] }
theorem continuous_complexAddChar : Continuous complexAddChar :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_re)))
theorem norm_complexAddChar (z : ℂ) : ‖complexAddChar z‖ = 1 := norm_exp2pi_real (2 * z.re)
/-- Canonical non-archimedean local additive character `e_ℓ(x) = exp(2πi {Tr_{L/ℚ_q}(x)}_q)`. -/
noncomputable def localAddChar (q : ℕ) [Fact q.Prime] (L : Type*) [Field L]
    [Algebra ℚ_[q] L] : AddChar L ℂ :=
  (padicAddChar q).compAddMonoidHom (Algebra.trace ℚ_[q] L).toAddMonoidHom
theorem norm_localAddChar (q : ℕ) [Fact q.Prime] (L : Type*) [Field L]
    [Algebra ℚ_[q] L] (x : L) : ‖localAddChar q L x‖ = 1 := norm_padicAddChar (q := q) _
theorem continuous_localAddChar (q : ℕ) [Fact q.Prime] (L : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[q] L]
    [ValuativeExtension ℚ_[q] L] : Continuous (localAddChar q L) := by
  have : FiniteDimensional ℚ_[q] L := TauCeti.finite_of_valuativeExtension ℚ_[q] L
  have : ContinuousSMul ℚ_[q] L := ⟨by
    rw [show (fun p : ℚ_[q] × L ↦ p.1 • p.2) = fun p ↦ algebraMap ℚ_[q] L p.1 * p.2 from
      funext fun _ ↦ Algebra.smul_def _ _]
    exact ((TauCeti.continuous_algebraMap_of_valuativeExtension ℚ_[q] L).comp continuous_fst).mul
      continuous_snd⟩
  exact (continuous_padicAddChar q).comp (Algebra.trace ℚ_[q] L).continuous_of_finiteDimensional
theorem localAddChar_eq_one_of_mem_integers (q : ℕ) [Fact q.Prime] (L : Type*) [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[q] L]
    [ValuativeExtension ℚ_[q] L] {x : L} (hx : x ∈ 𝒪[L]) : localAddChar q L x = 1 := by
  apply padicAddChar_eq_one_of_norm_le_one
  have htr : Algebra.trace ℚ_[q] L x ∈ 𝒪[ℚ_[q]] := by
    rw [← TauCeti.coe_trace_integerRing (K := ℚ_[q]) (L := L) ⟨x, hx⟩]
    exact (Algebra.trace 𝒪[ℚ_[q]] 𝒪[L] ⟨x, hx⟩).2
  rwa [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff] at htr
end PadicCharactersAndFourier
/-! ### 3. Characteristic Function `charFunc` and Functional Equation -/
section CharacteristicFunction
variable {L : Type*} [NormedField L]
/-- Characteristic function `φ_X(t) = ∫_{ℤ_p} ψ(-t X(z)) dz` (`def:characteristic function`). -/
noncomputable def charFunc {p : ℕ} (ψ : AddChar L ℂ) (X : PAdicBase p → L)
    (hp : 2 ≤ p) (t : L) : ℂ := ∫ z, ψ (-(t * X z)) ∂(pAdicHaar hp)
/-- Remark `rem:existence of phi` (L1912–1917): Haar-integrability of `z ↦ ψ(-t X(z))`. -/
theorem integrable_charFunc_integrand [MeasurableSpace L] [BorelSpace L] {p : ℕ} (hp : 2 ≤ p)
    {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x, ‖ψ x‖ = 1)
    {X : PAdicBase p → L} (hX : AEMeasurable X (pAdicHaar hp)) (t : L) :
    Integrable (fun z ↦ ψ (-(t * X z))) (pAdicHaar hp) :=
  Integrable.of_bound
    (((hψ_cont.comp (continuous_const.mul continuous_id).neg).measurable.comp_aemeasurable
      hX).aestronglyMeasurable) 1 (Eventually.of_forall fun _ ↦ le_of_eq (hψ_unit _))
theorem norm_charFunc_le_one {p : ℕ} (hp : 2 ≤ p) {ψ : AddChar L ℂ}
    (hψ_unit : ∀ x, ‖ψ x‖ = 1) (X : PAdicBase p → L) (t : L) : ‖charFunc ψ X hp t‖ ≤ 1 := by
  simpa [charFunc, Measure.real_def] using norm_integral_le_of_norm_le_const (μ := pAdicHaar hp)
    (C := 1) (f := fun z ↦ ψ (-(t * X z))) (Eventually.of_forall fun _ ↦ le_of_eq (hψ_unit _))
@[simp] theorem charFunc_zero {p : ℕ} (hp : 2 ≤ p) (ψ : AddChar L ℂ) (X : PAdicBase p → L) :
    charFunc ψ X hp 0 = 1 := by simp [charFunc]
/-- Continuity of `charFunc ψ X hp` by dominated convergence (`rem:existence of phi`). -/
theorem continuous_charFunc [MeasurableSpace L] [BorelSpace L] {p : ℕ} (hp : 2 ≤ p)
    {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x, ‖ψ x‖ = 1)
    {X : PAdicBase p → L} (hX : AEMeasurable X (pAdicHaar hp)) : Continuous (charFunc ψ X hp) :=
  continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun t ↦ (integrable_charFunc_integrand hp hψ_cont hψ_unit hX t).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_of_eq (hψ_unit _)) (integrable_const 1)
    (Eventually.of_forall fun _ ↦ hψ_cont.comp (continuous_id.mul continuous_const).neg)
/-- Adjoint form of Prop. L1918–1923: `φ(t) = p⁻¹ ∑_j ψ(-ι(c_j) * t) * φ(rAdj j t)`. -/
theorem charFunc_functionalEq_adjoint [CompleteSpace L] [MeasurableSpace L] [BorelSpace L]
    {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
    {Λ : Ideal R} {p : ℕ} (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) {rExt rAdj : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hpos : ∀ j, 0 < normR j) (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) (hrho : contractionProd normR < 1)
    {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x, ‖ψ x‖ = 1)
    (hadj : ∀ (j : Fin p) (t x : L), ψ (-(t * rExt j x)) = ψ (-(rAdj j t * x))) (t : L) :
    charFunc ψ (numenExt H β hP ι) β.two_le t = ((p : ℂ)⁻¹) * ∑ j : Fin p,
      ψ (-(ι (H.branchFin β j).shift * t)) *
        charFunc ψ (numenExt H β hP ι) β.two_le (rAdj j t) := by
  have hconv := ae_numenConverges_of_contractionProd_lt_one β hP hpos hcompat hbound hrho
  unfold charFunc
  rw [integral_pAdicHaar_eq_avg_sum_fin β.two_le (integrable_charFunc_integrand β.two_le hψ_cont
      hψ_unit (aemeasurable_numenExt H β hP ι) t), Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_congr_ae (g := fun z ↦ ψ (-(ι (H.branchFin β j).shift * t)) *
        ψ (-(rAdj j t * numenExt H β hP ι z)))
      (by filter_upwards [hconv] with z hz
          rw [(numenExt_functionalEq β hP hcompat hbound hz j).2, mul_add, neg_add,
            AddChar.map_add_eq_mul, hadj j t, mul_comm (ψ _), mul_comm t (ι _)]),
    integral_const_mul]
/-- Proposition L1918–1923 (eq. 1921) for scalar (`K`-linear) Hydra maps. -/
theorem charFunc_functionalEq [CompleteSpace L] [MeasurableSpace L] [BorelSpace L]
    {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
    {Λ : Ideal R} {p : ℕ} (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (hSc : H.IsScalarHydra) (ι : K →+* L)
    (hrho : contractionProd (scalarNormR H β hSc ι) < 1)
    {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x, ‖ψ x‖ = 1) (t : L) :
    charFunc ψ (numenExt H β hP ι) β.two_le t = ((p : ℂ)⁻¹) * ∑ j : Fin p,
      ψ (-(ι (H.branchFin β j).shift * t)) *
        charFunc ψ (numenExt H β hP ι) β.two_le (ι (scalarCoeff H β hSc j : K) * t) :=
  charFunc_functionalEq_adjoint H β hP ι (rExt := scalarRExt H β hSc ι)
    (rAdj := scalarRExt H β hSc ι) (scalarNormR_pos H β hSc ι) (scalarRExt_compat H β hSc ι)
    (scalarRExt_bound H β hSc ι) hrho hψ_cont hψ_unit (fun j t x ↦ by
      change ψ (-(t * (ι (scalarCoeff H β hSc j : K) * x))) =
        ψ (-(ι (scalarCoeff H β hSc j : K) * t * x))
      rw [mul_left_comm, mul_assoc]) t
end CharacteristicFunction
/-! ### 4. Counterexample: Failure of eq. (1921) for Non-Scalar Hydra Maps -/
section NonScalarCounterexample
/-- Fraction field `ℚ(i)` of the Gaussian integers `ℤ[i]`. -/
abbrev GaussK := FractionRing GaussianInt
/-- The prime ideal `⟨1 + i⟩ ⊂ ℤ[i]` of index `2`. -/
abbrev gaussLambda : Ideal GaussianInt := Ideal.span {(⟨1, 1⟩ : GaussianInt)}
/-- Canonical embedding `ℚ(i) →+* ℂ`. -/
noncomputable def gaussToComplex : GaussK →+* ℂ :=
  IsFractionRing.lift GaussianInt.toComplex_injective
private lemma gaussToComplex_algebraMap (a : GaussianInt) :
    gaussToComplex (algebraMap GaussianInt GaussK a) = (a : ℂ) :=
  IsFractionRing.lift_algebraMap GaussianInt.toComplex_injective a
private lemma gaussInt_toComplex_re (z : GaussianInt) : ((z : ℂ)).re = (z.re : ℝ) := by simp
private lemma gaussInt_toComplex_im (z : GaussianInt) : ((z : ℂ)).im = (z.im : ℝ) := by simp
private lemma mem_gaussLambda_iff (z : GaussianInt) : z ∈ gaussLambda ↔ Even (z.re + z.im) := by
  rw [gaussLambda, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.re, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨⟨t, t - z.re⟩, ?_⟩⟩
  · have hcc := congr_arg GaussianInt.toComplex hc; rw [map_mul] at hcc
    have hre := congr_arg Complex.re hcc; have him := congr_arg Complex.im hcc
    simp only [Complex.mul_re, Complex.mul_im, gaussInt_toComplex_re, gaussInt_toComplex_im]
      at hre him; push_cast at hre him
    exact_mod_cast (show ((z.re + z.im : ℤ) : ℝ) = ((c.re + c.re : ℤ) : ℝ) by push_cast; linarith)
  · apply GaussianInt.toComplex_injective; rw [map_mul]
    have : (z.re : ℝ) + (z.im : ℝ) = (t : ℝ) + (t : ℝ) := by exact_mod_cast ht
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, gaussInt_toComplex_re,
      gaussInt_toComplex_im] <;> push_cast <;> linarith
private lemma gaussQuot_one_ne_zero : (1 : GaussianInt ⧸ gaussLambda) ≠ 0 := fun h ↦ by
  rcases (mem_gaussLambda_iff 1).mp ((Ideal.Quotient.eq_zero_iff_mem).mp h) with ⟨k, hk⟩
  change (1 : ℤ) + 0 = k + k at hk; omega
private lemma gaussQuot_eq_zero_or_one (j : GaussianInt ⧸ gaussLambda) : j = 0 ∨ j = 1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective j
  rcases Int.even_or_odd (z.re + z.im) with hev | ⟨k, hk⟩
  · exact Or.inl ((Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_gaussLambda_iff z).mpr hev))
  · have hsub : z - 1 ∈ gaussLambda := (mem_gaussLambda_iff (z - 1)).mpr
      ⟨k, by change (z.re - 1) + (z.im - 0) = k + k; omega⟩
    exact Or.inr (by simpa [sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem).mpr hsub)
/-- Coset enumeration `ℤ[i] ⧸ ⟨1 + i⟩ ≃ Fin 2`. -/
noncomputable def gaussCosetEnum : CosetEnum GaussianInt gaussLambda 2 where
  two_le := le_rfl
  equiv := by
    classical exact
      { toFun := fun j ↦ if j = 0 then 0 else 1, invFun := fun k ↦ if k = 0 then 0 else 1
        left_inv := fun j ↦ by
          rcases gaussQuot_eq_zero_or_one j with rfl | rfl <;> simp [gaussQuot_one_ne_zero]
        right_inv := fun k ↦ by fin_cases k <;> simp [gaussQuot_one_ne_zero] }
  map_zero := by classical simp
private noncomputable def gaussStarEquiv : GaussianInt ≃+* GaussianInt :=
  { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star
    map_mul' := fun x y ↦ by rw [star_mul, mul_comm], map_add' := star_add }
private lemma gaussStarEquiv_map_nzd :
    Submonoid.map gaussStarEquiv.toMonoidHom (nonZeroDivisors GaussianInt) =
      nonZeroDivisors GaussianInt := by
  ext x; simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
  exact ⟨fun ⟨y, hy, h⟩ h0 ↦ hy (by simpa [gaussStarEquiv, ← h] using congr_arg star h0),
    fun hx ↦ ⟨star x, fun h ↦ hx (by simpa using congr_arg star h), star_star x⟩⟩
private noncomputable def gaussKConj : GaussK ≃+* GaussK :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors GaussianInt)
    (T := nonZeroDivisors GaussianInt) GaussK GaussK gaussStarEquiv gaussStarEquiv_map_nzd
private lemma gaussToComplex_gaussKConj (x : GaussK) :
    gaussToComplex (gaussKConj x) = star (gaussToComplex x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := GaussianInt) x
  have hc : ∀ z : GaussianInt, gaussKConj (algebraMap GaussianInt GaussK z) =
      algebraMap GaussianInt GaussK (star z) :=
    IsLocalization.ringEquivOfRingEquiv_eq gaussStarEquiv_map_nzd
  rw [map_div₀, hc, hc, map_div₀, map_div₀, star_div₀]; simp [gaussToComplex_algebraMap]
private noncomputable def gaussRLinear : GaussK ≃ₗ[ℚ] GaussK :=
  let a : GaussK := algebraMap GaussianInt GaussK ⟨1, 1⟩ / 2
  have ha : a ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg gaussToComplex h0
    simp only [a, map_div₀, gaussToComplex_algebraMap, map_ofNat, map_zero,
      GaussianInt.toComplex_def', Int.cast_one, one_mul] at h1
    exact absurd (congr_arg Complex.re h1) (by norm_num)
  have hinvol : ∀ z : GaussK, gaussKConj (gaussKConj z) = z := fun z ↦ gaussToComplex.injective
    (by rw [gaussToComplex_gaussKConj, gaussToComplex_gaussKConj, star_star])
  { toFun := fun x ↦ a * gaussKConj x, map_add' := fun _ _ ↦ by rw [map_add, mul_add]
    map_smul' := fun q x ↦ by
      rw [RingHom.id_apply, ← mul_smul_comm, Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 2; exact map_ratCast gaussKConj q
    invFun := fun y ↦ gaussKConj (a⁻¹ * y)
    left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, hinvol]
    right_inv := fun y ↦ by dsimp only; rw [hinvol, ← mul_assoc, mul_inv_cancel₀ ha, one_mul] }
/-- Continuous extension `r(z) = ((1 + i)/2) * z̄` of the branch linear map to `ℂ`. -/
noncomputable def gaussRComplex : ℂ →+ ℂ :=
  { toFun := fun z ↦ ((1 + Complex.I) / 2) * star z, map_zero' := by simp
    map_add' := fun _ _ ↦ by rw [star_add, mul_add] }
private noncomputable def gaussRComplexAdj : ℂ →+ ℂ :=
  { toFun := fun t ↦ ((1 - Complex.I) / 2) * star t, map_zero' := by simp
    map_add' := fun _ _ ↦ by rw [star_add, mul_add] }
private lemma gaussRComplex_re_im (z : ℂ) :
    (gaussRComplex z).re = (z.re + z.im) / 2 ∧ (gaussRComplex z).im = (z.re - z.im) / 2 := by
  constructor <;> simp [gaussRComplex, Complex.mul_re, Complex.mul_im] <;> ring
private lemma gaussRComplexAdj_re_im (z : ℂ) :
    (gaussRComplexAdj z).re = (z.re - z.im) / 2 ∧
      (gaussRComplexAdj z).im = -(z.re + z.im) / 2 := by
  constructor <;> simp [gaussRComplexAdj, Complex.mul_re, Complex.mul_im] <;> ring
private lemma gaussRComplex_compat (x : GaussK) :
    gaussRComplex (gaussToComplex x) = gaussToComplex (gaussRLinear x) := by
  change ((1 + Complex.I) / 2) * star (gaussToComplex x) =
    gaussToComplex ((algebraMap GaussianInt GaussK ⟨1, 1⟩ / 2) * gaussKConj x)
  rw [map_mul, map_div₀, gaussToComplex_algebraMap, map_ofNat, gaussToComplex_gaussKConj,
    GaussianInt.toComplex_def']; simp
private lemma norm_gaussRComplex (z : ℂ) : ‖gaussRComplex z‖ = (Real.sqrt 2)⁻¹ * ‖z‖ := by
  change ‖((1 + Complex.I) / 2) * star z‖ = _
  rw [norm_mul, norm_star, norm_div, Complex.norm_ofNat, show ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num, div_eq_mul_inv]
  have : Real.sqrt 2 ≠ 0 := by positivity
  have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  congr 1; field_simp; linarith
private lemma complexAddChar_adj_gaussR (t x : ℂ) :
    complexAddChar (-(t * gaussRComplex x)) = complexAddChar (-(gaussRComplexAdj t * x)) := by
  change exp2pi _ = exp2pi _; congr 2
  simp only [Complex.neg_re, Complex.mul_re, (gaussRComplex_re_im x).1,
    (gaussRComplex_re_im x).2, (gaussRComplexAdj_re_im t).1, (gaussRComplexAdj_re_im t).2]; ring
/-- Non-scalar proper, centered, integral `⟨1+i⟩`-Hydra map on `ℤ[i]`. -/
noncomputable def gaussNonScalarHydra : HydraMap ℚ GaussianInt GaussK gaussLambda where
  ideal_ne_bot := fun h ↦ by
    have hmem : (⟨1, 1⟩ : GaussianInt) ∈ gaussLambda := Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at hmem; exact absurd (congr_arg Zsqrtd.re hmem) (by norm_num)
  ideal_ne_top := fun h ↦ by
    rcases Ideal.mem_span_singleton.mp (h.symm ▸ Submodule.mem_top : (1 : GaussianInt) ∈ _)
      with ⟨c, hc⟩
    have hn := congr_arg Zsqrtd.norm hc
    rw [Zsqrtd.norm_one, Zsqrtd.norm_mul,
      show Zsqrtd.norm (⟨1, 1⟩ : GaussianInt) = 2 by decide] at hn; omega
  branch j := by
    classical exact if j = 0 then ⟨gaussRLinear, 0⟩
      else ⟨gaussRLinear, algebraMap GaussianInt GaussK ⟨1, -1⟩ / 2⟩
  maps_coset j z hz := by
    classical rcases gaussQuot_eq_zero_or_one j with rfl | rfl
    · rcases (mem_gaussLambda_iff z).mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz) with ⟨t, ht⟩
      refine ⟨⟨t, t - z.im⟩, gaussToComplex.injective ?_⟩
      have : (z.re : ℝ) + (z.im : ℝ) = 2 * (t : ℝ) := by
        exact_mod_cast (by omega : z.re + z.im = 2 * t)
      simp only [↓reduceIte, AffMap.coe_mk, add_zero, gaussToComplex_algebraMap,
        ← gaussRComplex_compat]
      apply Complex.ext <;> simp only [(gaussRComplex_re_im _).1, (gaussRComplex_re_im _).2,
        gaussInt_toComplex_re, gaussInt_toComplex_im] <;> push_cast <;> linarith
    · rcases (mem_gaussLambda_iff (z - 1)).mp (by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hz, map_one, sub_self]) with ⟨t, ht⟩
      refine ⟨⟨t + 1, t - z.im⟩, gaussToComplex.injective ?_⟩
      have : (z.re : ℝ) + (z.im : ℝ) = 2 * (t : ℝ) + 1 := by
        exact_mod_cast (show z.re + z.im = 2 * t + 1 by
          change (z.re - 1) + (z.im - 0) = t + t at ht; omega)
      simp only [gaussQuot_one_ne_zero, ↓reduceIte, AffMap.coe_mk, map_add, map_div₀, map_ofNat,
        gaussToComplex_algebraMap, ← gaussRComplex_compat]
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, (gaussRComplex_re_im _).1,
        (gaussRComplex_re_im _).2, Complex.div_ofNat_re, Complex.div_ofNat_im,
        gaussInt_toComplex_re, gaussInt_toComplex_im] <;> push_cast <;> linarith
theorem gaussNonScalarHydra_isProper : gaussNonScalarHydra.IsProper := by
  rw [HydraMap.isProper_def]
  have h0 : ∀ x : GaussK, gaussNonScalarHydra.oneSubZeroLinear x = x - gaussRLinear x := fun x ↦ by
    simp [HydraMap.oneSubZeroLinear_apply, gaussNonScalarHydra]
  have hr2 : ∀ x : GaussK, gaussRLinear (gaussRLinear x) = (2 : GaussK)⁻¹ * x := fun x ↦ by
    apply gaussToComplex.injective
    rw [← gaussRComplex_compat, ← gaussRComplex_compat, map_mul, map_inv₀, map_ofNat]
    apply Complex.ext <;> simp [(gaussRComplex_re_im _).1, (gaussRComplex_re_im _).2] <;> ring
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨2 * (y + gaussRLinear y), ?_⟩⟩
  · have h1 : gaussRLinear (x - y) = x - y := by
      rw [h0, h0] at hxy; rw [map_sub]; linear_combination -hxy
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((2 : GaussK)⁻¹ - 1) * (x - y) = 0 by
      have h2 : (2 : GaussK)⁻¹ * (x - y) = x - y := by rw [← hr2 (x - y), h1, h1]
      linear_combination h2)).resolve_left (by norm_num))
  · have : (2 : GaussK) ≠ 0 := by norm_num
    rw [h0, two_mul, map_add, map_add, hr2, ← two_mul]; field_simp; ring
theorem gaussNonScalarHydra_isCentered : gaussNonScalarHydra.IsCentered := by
  rw [HydraMap.isCentered_iff_shift_eq_zero]; simp [gaussNonScalarHydra]
theorem gaussNonScalarHydra_isIntegral : gaussNonScalarHydra.IsIntegral := by
  rw [HydraMap.isIntegral_def]; intro z j
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, gaussNonScalarHydra.maps_coset j z⟩
  have hwc := congr_arg gaussToComplex hw; rw [gaussToComplex_algebraMap] at hwc
  rcases gaussQuot_eq_zero_or_one j with rfl | rfl
  · simp only [gaussNonScalarHydra, ↓reduceIte, AffMap.coe_mk, add_zero, ← gaussRComplex_compat,
      gaussToComplex_algebraMap] at hwc
    have hre := congr_arg Complex.re hwc
    simp only [(gaussRComplex_re_im _).1, gaussInt_toComplex_re, gaussInt_toComplex_im] at hre
    have : (2 : ℤ) * w.re = z.re + z.im := by
      exact_mod_cast (show ((2 * w.re : ℤ) : ℝ) = ((z.re + z.im : ℤ) : ℝ) by push_cast; linarith)
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_gaussLambda_iff z).mpr ⟨w.re, by omega⟩)
  · simp only [gaussNonScalarHydra, gaussQuot_one_ne_zero, ↓reduceIte, AffMap.coe_mk, map_add,
      map_div₀, map_ofNat, gaussToComplex_algebraMap, ← gaussRComplex_compat] at hwc
    have hre := congr_arg Complex.re hwc
    simp only [Complex.add_re, (gaussRComplex_re_im _).1, Complex.div_ofNat_re,
      gaussInt_toComplex_re, gaussInt_toComplex_im] at hre
    have : (2 : ℤ) * w.re = z.re + z.im + 1 := by
      exact_mod_cast (show ((2 * w.re : ℤ) : ℝ) = ((z.re + z.im + 1 : ℤ) : ℝ) by
        push_cast; linarith)
    have hsub : z - 1 ∈ gaussLambda := (mem_gaussLambda_iff (z - 1)).mpr
      ⟨w.re - 1, by change (z.re - 1) + (z.im - 0) = (w.re - 1) + (w.re - 1); omega⟩
    simpa [sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
/-- Counterexample: eq. (1921) (`v4`, L1918–1923) fails at `t = (1 + 2i) / 4` for
`gaussNonScalarHydra`. -/
theorem charFunc_functionalEq_nonscalar_counterexample :
    let H := gaussNonScalarHydra; let β := gaussCosetEnum; let hP := gaussNonScalarHydra_isProper
    let X := numenExt H β hP gaussToComplex; let rExt : Fin 2 → (ℂ →+ ℂ) := fun _ ↦ gaussRComplex
    let normR : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
    H.IsProper ∧ H.IsCentered ∧ H.IsIntegral ∧
      (∀ j, normR j < 1) ∧ contractionProd normR < 1 ∧
      (∀ j x, rExt j (gaussToComplex x) = gaussToComplex ((H.branchFin β j).linear x)) ∧
      (∀ j y, ‖rExt j y‖ ≤ normR j * ‖y‖) ∧
      ∃ t : ℂ, charFunc complexAddChar X le_rfl t ≠ ((2 : ℂ)⁻¹) * ∑ j : Fin 2,
        complexAddChar (-(gaussToComplex (H.branchFin β j).shift * t)) *
          charFunc complexAddChar X le_rfl (rExt j t) := by
  intro H β hP X rExt normR
  have hrho : contractionProd normR < 1 := by
    change (∏ j : Fin 2, normR j) < 1; rw [Fin.prod_univ_two]; dsimp [normR]
    rw [← mul_inv_rev, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hβ0 : β.equiv.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact β.map_zero.symm
  have hβ1 : β.equiv.symm 1 = 1 := by
    rw [Equiv.symm_apply_eq]; classical simp [β, gaussCosetEnum, gaussQuot_one_ne_zero]
  have hcompat : ∀ j (x : GaussK),
      rExt j (gaussToComplex x) = gaussToComplex ((H.branchFin β j).linear x) := fun j x ↦ by
    change gaussRComplex _ = gaussToComplex ((H.branch (β.equiv.symm j)).linear x)
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · rw [hβ0]; simp only [H, gaussNonScalarHydra, ↓reduceIte]; exact gaussRComplex_compat x
    · rw [hβ1]; simp only [H, gaussNonScalarHydra, gaussQuot_one_ne_zero, ↓reduceIte]
      exact gaussRComplex_compat x
  have hsh0 : gaussToComplex (H.branchFin β 0).shift = 0 := by
    change gaussToComplex (H.branch (β.equiv.symm 0)).shift = 0
    rw [hβ0]; simp [H, gaussNonScalarHydra]
  have hsh1 : gaussToComplex (H.branchFin β 1).shift = (1 - Complex.I) / 2 := by
    change gaussToComplex (H.branch (β.equiv.symm 1)).shift = _
    rw [hβ1]; simp [H, gaussNonScalarHydra, gaussQuot_one_ne_zero, map_div₀, map_ofNat,
      gaussToComplex_algebraMap, GaussianInt.toComplex_def', sub_eq_add_neg]
  refine ⟨hP, gaussNonScalarHydra_isCentered, gaussNonScalarHydra_isIntegral,
    fun _ ↦ inv_lt_one_of_one_lt₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)),
    hrho, hcompat, fun _ y ↦ le_of_eq (norm_gaussRComplex y), (1 + 2 * Complex.I) / 4, ?_⟩
  let φ : ℂ → ℂ := charFunc complexAddChar X le_rfl
  let g : ℂ → ℂ := fun u ↦ ((2 : ℂ)⁻¹) * (1 + complexAddChar (-((1 - Complex.I) / 2 * u)))
  have hfeq : ∀ u : ℂ, φ u = g u * φ (gaussRComplexAdj u) := fun u ↦ by
    have h := charFunc_functionalEq_adjoint H β hP gaussToComplex (rExt := rExt)
      (rAdj := fun _ ↦ gaussRComplexAdj) (fun _ ↦ by positivity) hcompat
      (fun _ y ↦ le_of_eq (norm_gaussRComplex y)) hrho continuous_complexAddChar
      norm_complexAddChar (fun _ ↦ complexAddChar_adj_gaussR) u
    rw [Fin.sum_univ_two, hsh0, hsh1] at h
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul] at h
    change φ u = _ at h; rw [h]; dsimp [g]; ring
  have hg_iff : ∀ u : ℂ, g u = 0 ↔ exp2pi ((-(u.re + u.im) : ℝ) : ℂ) = -1 := fun u ↦ by
    dsimp [g]; rw [show complexAddChar (-((1 - Complex.I) / 2 * u)) =
      exp2pi ((-(u.re + u.im) : ℝ) : ℂ) from congr_arg exp2pi <| congr_arg ((↑) : ℝ → ℂ) <| by
        simp [Complex.mul_re]; ring, mul_eq_zero, inv_eq_zero]
    exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right (h.resolve_left (by norm_num)),
      fun h ↦ Or.inr (by rw [h, add_neg_cancel])⟩
  have hg_ne : ∀ u : ℂ, 0 < u.re + u.im → u.re + u.im < 1 / 2 → g u ≠ 0 := fun u h0 h1 hg0 ↦ by
    have he := (hg_iff u).mp hg0
    rw [exp2pi, show 2 * (Real.pi : ℂ) * Complex.I * ((-(u.re + u.im) : ℝ) : ℂ) =
      (((-(2 * Real.pi * (u.re + u.im)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I] at he
    have him := congr_arg Complex.im he
    rw [Complex.add_im, ← Complex.ofReal_cos, Complex.ofReal_im, Complex.mul_im,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_im, Complex.one_im, Real.sin_neg] at him
    have hsin0 : Real.sin (2 * Real.pi * (u.re + u.im)) = 0 := by linarith
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).ne' hsin0
  let t : ℂ := (1 + 2 * Complex.I) / 4; intro hfalse
  rw [Fin.sum_univ_two, hsh0, hsh1] at hfalse
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul] at hfalse
  have ht_re : t.re = 1 / 4 := by simp [t]
  have ht_im : t.im = 1 / 2 := by simp [t]; norm_num
  let w₀ : ℂ := gaussRComplex t
  have hphi_w₀ : φ w₀ = 0 := by
    refine (mul_left_cancel₀ (fun h0 ↦ by
      have heq := (hg_iff t).mp h0
      rcases (exp2pi_div_eq_one_iff (by omega : 2 ≤ 4) 1 (-5)).mp (by
        rw [exp2pi, Nat.cast_ofNat, pow_one,
          show 2 * (Real.pi : ℂ) * Complex.I * (((-5 : ℤ) : ℂ) / 4) =
            (2 * (Real.pi : ℂ) * Complex.I * ((-(t.re + t.im) : ℝ) : ℂ)) +
              (-(Real.pi * Complex.I)) by rw [ht_re, ht_im]; push_cast; ring,
          Complex.exp_add, ← exp2pi, heq, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num)
        with ⟨q, hq⟩; simp at hq; omega) ((hfeq t).symm.trans (by
          change φ t = _ at hfalse; rw [hfalse]; dsimp [g, rExt]; ring))).symm.trans ?_
    rw [hfeq, (hg_iff (gaussRComplexAdj t)).mpr (by
      rw [exp2pi, (gaussRComplexAdj_re_im t).1, (gaussRComplexAdj_re_im t).2, ht_re, ht_im,
        show 2 * (Real.pi : ℂ) * Complex.I *
          ((-((1 / 4 - 1 / 2) / 2 + -(1 / 4 + 1 / 2) / 2) : ℝ) : ℂ) = Real.pi * Complex.I by
            push_cast; ring, Complex.exp_pi_mul_I]), zero_mul]
  have hzero_seq : ∀ k : ℕ, φ (((((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ)) * w₀) = 0 := fun k ↦ by
    induction k with
    | zero => simpa using hphi_w₀
    | succ k ih =>
      set c : ℝ := (2 : ℝ)⁻¹ ^ k
      have ⟨_, _⟩ : 0 < c ∧ c ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      have hu : ((c : ℂ) * w₀).re + ((c : ℂ) * w₀).im = c * (1 / 4) := by
        simp [w₀, (gaussRComplex_re_im t).1, (gaussRComplex_re_im t).2, ht_re, ht_im]; ring
      have hva : (gaussRComplexAdj ((c : ℂ) * w₀)).re + (gaussRComplexAdj ((c : ℂ) * w₀)).im =
          c * (1 / 8) := by
        simp [w₀, (gaussRComplexAdj_re_im _).1, (gaussRComplexAdj_re_im _).2,
          (gaussRComplex_re_im t).1, (gaussRComplex_re_im t).2, ht_re, ht_im]; ring
      rw [hfeq, hfeq, show ∀ u : ℂ, gaussRComplexAdj (gaussRComplexAdj u) = (2 : ℂ)⁻¹ * u from
        fun u ↦ by apply Complex.ext <;> simp [(gaussRComplexAdj_re_im _).1,
          (gaussRComplexAdj_re_im _).2] <;> ring] at ih
      have hnext := (mul_eq_zero.mp ((mul_eq_zero.mp ih).resolve_left
        (hg_ne _ (by linarith) (by linarith)))).resolve_left (hg_ne _ (by linarith) (by linarith))
      rwa [show (((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ)) * w₀) = (2 : ℂ)⁻¹ * ((c : ℂ) * w₀) by
        dsimp [c]; rw [pow_succ']; push_cast; ring]
  have hcont : Continuous φ := continuous_charFunc le_rfl continuous_complexAddChar
    norm_complexAddChar (aemeasurable_numenExt H β hP gaussToComplex)
  have htend1 : Tendsto (fun k : ℕ ↦ φ (((((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ)) * w₀)) atTop (nhds 1) := by
    have h1 := (hcont.tendsto 0).comp (show Tendsto
      (fun k : ℕ ↦ ((((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ)) * w₀) atTop (nhds 0) by
        simpa using (((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            (by norm_num : (2 : ℝ)⁻¹ < 1))).mul_const w₀))
    rwa [show φ 0 = 1 from charFunc_zero le_rfl complexAddChar X] at h1
  exact zero_ne_one (tendsto_nhds_unique (by simp_rw [hzero_seq]; exact tendsto_const_nhds) htend1)
end NonScalarCounterexample
end Papers.arxiv_2601_17030
