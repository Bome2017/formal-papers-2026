module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2609_18356.InverseLimitRGT

/-!
# Quotient Hamiltonian Space and Cumulant Expansion of the Inverse-Limit RGT

This module formalizes Section 3 (`main.tex` lines 946–1040) of Fabio Arz,
*Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*
(`arXiv:2609.18356v1`).

## Main declarations

* `Papers.arxiv_2609_18356.CoveringRGTTower.constDensity`, `constEnergySubmodule`,
  `QuotientVPhys`, `quotientLimitRGT`: constant energy-density action `(C)_n = |Λ_n| C` on `𝒱_∞`
  (recovering `b^n C` when `|Λ_0| = 1`), defect invariance `Δ(H + C) = ΔH` (`Eq2`), closedness of
  `ℝ ⊆ 𝒱_phys`, quotient normed space `𝒱̂ = 𝒱_phys / ℝ`, shift equivariance `R(H + C) = R(H) + b C`,
  and descended operator `R : 𝒱̂ → 𝒱̂`.
* `Papers.arxiv_2609_18356.CoveringRGTTower.topEnergyDensity`, `botEnergyDensity`,
  `canonicalRep`, `lemma_3_1`: asymptotic extremal energy densities `T(H)` and `B(H)`, identity
  `‖H‖ = max(|T(H)|, |B(H)|)`, shift laws `T(H + C) = T(H) + C` and `B(H + C) = B(H) + C`, explicit
  quotient norm `‖[Ĥ]‖ = (T(H') - B(H')) / 2`, and unique norm-minimizing representative (`Lem2`).
* `Papers.arxiv_2609_18356.CoveringRGTTower.corollary_3_2_lipschitz` & `corollary_3_2`:
  `b`-Lipschitz continuity and continuity of `R : 𝒱̂ → 𝒱̂` (`Corollary 3.2`).
* `Papers.arxiv_2609_18356.CoveringRGTTower.lemma_3_3`, `kernelCondPMF`,
  `normProj_levelRGT_eq_sub_cgf`, `hasSum_normProj_levelRGT_cumulant`,
  `taylor_normProj_levelRGT_cumulant`: constancy and evaluation
  `∑_s T_{n+1}(σ | s) = 2^{|Λ_{n+1}| - |Λ_n|}` (`Lemma 3.3`), conditional probability measure
  `P_σ(s) = T_{n+1}(σ | s) / 𝒩_n`, CGF decomposition of `ω_{n,m} R_{n+1} H_{n+1}`, analyticity and
  `C^∞` smoothness, and convergent series and Lagrange-remainder cumulant expansions (`eq. 1037`).

## Source correspondence

* Section 3 (`Eq2`, `Lemma 3.1` / `Lem2`, `Corollary 3.2`, `Lemma 3.3`, cumulant generating
  function decomposition and Taylor/cumulant series, lines 946–1040) in
  `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18356

open Filter Topology Finset BigOperators MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

section FiniteSpinKernelHelpers

/-- Single-site spin flip `σ̃` agreeing with `σ` everywhere except `σ̃_x = !σ_x` (`line 1005`). -/
def flipSingleSpin {V : Type*} [DecidableEq V] (x : V) (σ : SpinConfig V) : SpinConfig V :=
  Function.update σ x (!(σ x))

/-- A function on `Ω_V` is constant iff it is invariant under flipping each spin (`line 1005`). -/
theorem isConst_iff_forall_flipSingleSpin {V : Type*} [Finite V] [DecidableEq V]
    (F : SpinConfig V → ℝ) :
    (∀ σ₁ σ₂ : SpinConfig V, F σ₁ = F σ₂) ↔
      ∀ (x : V) (σ : SpinConfig V), F (flipSingleSpin x σ) = F σ := by
  cases nonempty_fintype V
  refine ⟨fun h x σ ↦ h (flipSingleSpin x σ) σ, fun hflip σ₁ σ₂ ↦ ?_⟩
  suffices ∀ (k : ℕ) (τ : SpinConfig V),
      (Finset.univ.filter fun x : V ↦ τ x ≠ σ₂ x).card = k → F τ = F σ₂ from this _ σ₁ rfl
  intro k
  induction k with
  | zero =>
    intro τ hcard
    have hempty := Finset.card_eq_zero.mp hcard
    rw [show τ = σ₂ from funext fun x ↦ by
      by_contra hne
      exact Finset.notMem_empty x (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)]
  | succ k ih =>
    intro τ hcard
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    have hx_ne : τ x ≠ σ₂ x := (Finset.mem_filter.mp hx).2
    have hx_eq : (!τ x) = σ₂ x := by cases h1 : τ x <;> cases h2 : σ₂ x <;> simp_all
    have hfilter : (Finset.univ.filter fun y : V ↦ flipSingleSpin x τ y ≠ σ₂ y) =
        (Finset.univ.filter fun y : V ↦ τ y ≠ σ₂ y).erase x := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : y = x
      · subst hy; simp [flipSingleSpin, hx_eq]
      · simp [flipSingleSpin, hy]
    rw [← hflip x τ, ih (flipSingleSpin x τ)
      (by rw [hfilter, Finset.card_erase_of_mem hx, hcard, Nat.add_sub_cancel])]

/-- Block-fiber spin-flip automorphism `f : Ω_{V₁} → Ω_{V₁}` over `x ∈ V₀` (`eqs. 1007–1010`). -/
def flipBlockFiber {V₀ V₁ : Type*} [DecidableEq V₀] {b : ℕ}
    (block : V₀ × Fin b ≃ V₁) (x : V₀) (s : SpinConfig V₁) : SpinConfig V₁ :=
  fun z ↦ if (block.symm z).1 = x then !(s z) else s z

theorem flipBlockFiber_bijective {V₀ V₁ : Type*} [DecidableEq V₀] {b : ℕ}
    (block : V₀ × Fin b ≃ V₁) (x : V₀) : Function.Bijective (flipBlockFiber block x) :=
  Function.Involutive.bijective fun s ↦ by ext z; dsimp [flipBlockFiber]; split_ifs <;> simp

/-- `ℤ₂`-invariance of `T(σ | s)` under flipping `σ_x` and its block fiber (`eq. 1014`). -/
theorem finiteVolumeKernel_flipSingleSpin_flipBlockFiber
    {V₀ V₁ : Type*} [Fintype V₀] [DecidableEq V₀] {b : ℕ}
    (t : BlockRule b) (block : V₀ × Fin b ≃ V₁) (x : V₀)
    (σ : SpinConfig V₀) (s : SpinConfig V₁) :
    finiteVolumeKernel t block (flipSingleSpin x σ) (flipBlockFiber block x s) =
      finiteVolumeKernel t block σ s := by
  rw [finiteVolumeKernel_apply, finiteVolumeKernel_apply]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  by_cases hy : y = x
  · subst hy
    have hb : (fun i : Fin b ↦ flipBlockFiber block y s (block (y, i))) =
        fun i ↦ !(s (block (y, i))) := by ext i; simp [flipBlockFiber]
    rw [flipSingleSpin, Function.update_self, hb]
    exact t.z2_symm (σ y) (fun i ↦ s (block (y, i)))
  · have hb : (fun i : Fin b ↦ flipBlockFiber block x s (block (y, i))) =
        fun i ↦ s (block (y, i)) := by ext i; simp [flipBlockFiber, hy]
    rw [flipSingleSpin, Function.update_of_ne hy, hb]

/-- Independence of `∑_s T(σ | s)` from the coarse spin configuration `σ` (`eq. 1018`). -/
theorem sum_finiteVolumeKernel_eq_of_any
    {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] [DecidableEq V₁] {b : ℕ}
    (t : BlockRule b) (block : V₀ × Fin b ≃ V₁) (σ₁ σ₂ : SpinConfig V₀) :
    (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ₁ s) =
      ∑ s : SpinConfig V₁, finiteVolumeKernel t block σ₂ s := by
  classical
  refine (isConst_iff_forall_flipSingleSpin
    (fun σ ↦ ∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s)).mpr (fun x σ ↦ ?_) σ₁ σ₂
  symm
  exact Fintype.sum_bijective (flipBlockFiber block x) (flipBlockFiber_bijective block x)
    (fun s ↦ finiteVolumeKernel t block σ s)
    (fun s ↦ finiteVolumeKernel t block (flipSingleSpin x σ) s)
    fun s ↦ (finiteVolumeKernel_flipSingleSpin_flipBlockFiber t block x σ s).symm

theorem configSupNorm_const {V : Type*} [Fintype V] [DecidableEq V] (a : ℝ) :
    configSupNorm (fun _ : SpinConfig V ↦ a) = |a| :=
  le_antisymm ((configSupNorm_le_iff (abs_nonneg a)).mpr fun _ ↦ le_rfl)
    (abs_le_configSupNorm (fun _ : SpinConfig V ↦ a) (fun _ ↦ false))

end FiniteSpinKernelHelpers

namespace CoveringRGTTower

variable (T : CoveringRGTTower)

attribute [local instance] CoveringRGTTower.fintypeVertex
attribute [local instance] CoveringRGTTower.decEqVertex
attribute [local instance] CoveringRGTTower.symGroup
attribute [local instance] CoveringRGTTower.symAction

/-! ### Constant Energy-Density Action and Quotient Space `𝒱̂ = 𝒱_phys / ℝ` -/

/-- Constant energy-density element `(C)_n(σ) := |Λ_n| c` in `𝒱_∞` (`Section 3`, eq. 948). -/
def constDensity (c : ℝ) : T.InverseLimitSpace where
  level n := fun _ ↦ (T.vol n : ℝ) * c
  mem_level _ _ _ := rfl
  proj_compat {n m} h := by
    ext σ
    change ((T.b : ℝ) ^ (n - m))⁻¹ * ((T.vol n : ℝ) * c) = (T.vol m : ℝ) * c
    have hpow : (T.b : ℝ) ^ n = (T.b : ℝ) ^ (n - m) * (T.b : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [T.vol_cast_eq_pow_mul n, T.vol_cast_eq_pow_mul m, hpow]
    calc ((T.b : ℝ) ^ (n - m))⁻¹ * (((T.b : ℝ) ^ (n - m) * (T.b : ℝ) ^ m) * (T.vol 0 : ℝ) * c)
        = (((T.b : ℝ) ^ (n - m))⁻¹ * (T.b : ℝ) ^ (n - m)) *
            ((T.b : ℝ) ^ m * (T.vol 0 : ℝ) * c) := by ring
      _ = (T.b : ℝ) ^ m * (T.vol 0 : ℝ) * c := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ T.b_cast_ne_zero), one_mul]

@[simp]
theorem constDensity_level (c : ℝ) (n : ℕ) (σ : SpinConfig (T.VAt n)) :
    (T.constDensity c).level n σ = (T.vol n : ℝ) * c := rfl

/-- When `|Λ_0| = 1`, `(constDensity c)_n(σ) = b^n c` (`Section 3`, eq. 948). -/
theorem constDensity_level_of_vol_zero_eq_one (h0 : T.vol 0 = 1) (c : ℝ) (n : ℕ)
    (σ : SpinConfig (T.VAt n)) : (T.constDensity c).level n σ = (T.b : ℝ) ^ n * c := by
  rw [constDensity_level, T.vol_cast_eq_pow_mul n, h0, Nat.cast_one, mul_one]

/-- When `|Λ_0| = 1`, `(H + constDensity c)_n(σ) = H_n(σ) + b^n c` (`Section 3`, eq. 948). -/
theorem add_constDensity_level_of_vol_zero_eq_one (h0 : T.vol 0 = 1)
    (v : T.InverseLimitSpace) (c : ℝ) (n : ℕ) (σ : SpinConfig (T.VAt n)) :
    (v + T.constDensity c).level n σ = v.level n σ + (T.b : ℝ) ^ n * c := by
  change v.level n σ + (T.constDensity c).level n σ = _
  rw [T.constDensity_level_of_vol_zero_eq_one h0]

/-- Zero non-commutation defect `Δ(C)_{n+1} = 0` of constant energy densities (`Eq2`, eq. 952). -/
@[simp]
theorem defect_constDensity (c : ℝ) (n : ℕ) : T.defect (T.constDensity c) n = 0 := by
  ext σ
  change (T.constDensity c).level (n + 1) σ -
      ∑ i : Fin T.b, (T.constDensity c).level n (T.restrictToPiece n i σ) = 0
  simp only [constDensity_level, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [T.vol_succ n, Nat.cast_mul]; ring

/-- Adding a constant energy density leaves `ΔH_{n+1}` invariant (`Section 3`, lines 951–954). -/
theorem defect_add_constDensity (v : T.InverseLimitSpace) (c : ℝ) (n : ℕ) :
    T.defect (v + T.constDensity c) n = T.defect v n := by
  rw [T.defect_add, T.defect_constDensity, add_zero]

/-- Every constant energy density belongs to `𝒱_phys` (`Section 3`, line 950). -/
theorem constDensity_mem_physicalSubspace (c : ℝ) : T.constDensity c ∈ T.PhysicalSubspace :=
  ⟨1, zero_lt_one, 0, le_rfl, zero_lt_one, fun k ↦ by
    rw [T.defect_constDensity, configSupNorm_zero]; positivity⟩

/-- Constant energy density `C ∈ 𝒱_phys` as an element of `PhysicalSubspace`. -/
def constDensitySub (c : ℝ) : T.PhysicalSubspace :=
  ⟨T.constDensity c, T.constDensity_mem_physicalSubspace c⟩

/-- Linear embedding `ℝ →ₗ[ℝ] 𝒱_phys` sending `c` to `constDensitySub c`. -/
def constDensityLinearMap : ℝ →ₗ[ℝ] T.PhysicalSubspace where
  toFun := T.constDensitySub
  map_add' c₁ c₂ := Subtype.ext <| by
    ext n σ; change (T.vol n : ℝ) * (c₁ + c₂) = (T.vol n : ℝ) * c₁ + (T.vol n : ℝ) * c₂; ring
  map_smul' a c := Subtype.ext <| by
    ext n σ; change (T.vol n : ℝ) * (a * c) = a * ((T.vol n : ℝ) * c); ring

@[simp]
theorem constDensityLinearMap_apply (c : ℝ) :
    T.constDensityLinearMap c = T.constDensitySub c := rfl

/-- The 1-dimensional `ℝ`-submodule of constant energy densities in `𝒱_phys` (`line 946`). -/
def constEnergySubmodule : Submodule ℝ T.PhysicalSubspace :=
  LinearMap.range T.constDensityLinearMap

theorem mem_constEnergySubmodule_iff (H : T.PhysicalSubspace) :
    H ∈ T.constEnergySubmodule ↔ ∃ c : ℝ, T.constDensitySub c = H :=
  LinearMap.mem_range

@[simp]
theorem energyDensityNorm_constDensitySub (c : ℝ) :
    T.energyDensityNorm (T.constDensitySub c) = |c| := by
  have ht := T.tendsto_levelEnergyDensity (T.constDensitySub c)
  have hconst : T.levelEnergyDensity (T.constDensitySub c).1 = fun _ ↦ |c| := funext fun n ↦ by
    change configSupNorm (fun _ : SpinConfig (T.VAt n) ↦ (T.vol n : ℝ) * c) / (T.vol n : ℝ) = |c|
    rw [configSupNorm_const, abs_mul, abs_of_pos (T.vol_cast_pos n),
      mul_div_cancel_left₀ _ (T.vol_cast_ne_zero n)]
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem norm_constDensitySub (c : ℝ) : ‖T.constDensitySub c‖ = |c| := by
  rw [T.norm_physicalSubspace_eq, T.energyDensityNorm_constDensitySub]

/-- Isometric linear embedding `ℝ →ₗᵢ[ℝ] 𝒱_phys` of constant energy densities. -/
noncomputable def constDensityLinearIsometry : ℝ →ₗᵢ[ℝ] T.PhysicalSubspace where
  toLinearMap := T.constDensityLinearMap
  norm_map' c := by
    change ‖T.constDensitySub c‖ = ‖c‖
    rw [T.norm_constDensitySub, Real.norm_eq_abs]

/-- The submodule of constant energy densities is closed in `𝒱_phys`. -/
theorem isClosed_constEnergySubmodule :
    IsClosed (T.constEnergySubmodule : Set T.PhysicalSubspace) :=
  T.constDensityLinearIsometry.isometry.isUniformInducing.isComplete_range.isClosed

instance instIsClosedConstEnergySubmodule :
    IsClosed (T.constEnergySubmodule : Set T.PhysicalSubspace) :=
  T.isClosed_constEnergySubmodule

/-- The quotient physical Hamiltonian space `𝒱̂ := 𝒱_phys / ℝ` (`Section 3`, line 946). -/
abbrev QuotientVPhys : Type _ := T.PhysicalSubspace ⧸ T.constEnergySubmodule

/-- Coset-infimum characterization `‖[Ĥ]‖ = inf_{C ∈ ℝ} ‖Ĥ + C‖` (`Section 3`, eq. 956). -/
theorem norm_quotient_mk_eq_sInf (H : T.PhysicalSubspace) :
    ‖(Submodule.Quotient.mk H : T.QuotientVPhys)‖ =
      sInf ((fun c : ℝ ↦ ‖H + T.constDensitySub c‖) '' Set.univ) := by
  have hq : ‖(Submodule.Quotient.mk H : T.QuotientVPhys)‖ =
      sInf ((‖H + ·‖) '' (T.constEnergySubmodule : Set T.PhysicalSubspace)) :=
    quotient_norm_mk_eq T.constEnergySubmodule.toAddSubgroup H
  rw [hq]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_univ, true_and, SetLike.mem_coe, T.mem_constEnergySubmodule_iff]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨T.constDensitySub c, ⟨c, rfl⟩, rfl⟩

/-- Shift equivariance `R(H + C) = R(H) + b C` of the inverse-limit RGT (`Section 3`, line 954). -/
theorem limitRGT_add_constDensity (H : T.PhysicalSubspace) (c : ℝ) :
    T.limitRGT (H + T.constDensitySub c) = T.limitRGT H + (T.b : ℝ) • T.constDensitySub c := by
  apply Subtype.ext; ext m σ
  have hseq : T.rgtApproxSeq (H + T.constDensitySub c).1 m =
      fun d ↦ T.rgtApproxSeq H.1 m d + ((T.b : ℝ) • T.constDensity c).level m := by
    ext d τ
    have hlev : T.levelRGT (m + d) ((H + T.constDensitySub c).1.level (m + d + 1)) =
        T.levelRGT (m + d) (H.1.level (m + d + 1)) +
          ((T.b : ℝ) • T.constDensity c).level (m + d) := by
      ext u
      change finiteRGT T.rule (T.block (m + d))
          (fun s ↦ H.1.level (m + d + 1) s + (T.vol (m + d + 1) : ℝ) * c) u =
        finiteRGT T.rule (T.block (m + d)) (H.1.level (m + d + 1)) u +
          (T.b : ℝ) * ((T.vol (m + d) : ℝ) * c)
      rw [finiteRGT_add_const, T.vol_succ (m + d), Nat.cast_mul, mul_assoc]
    have hproj : T.rgtApproxSeq (H + T.constDensitySub c).1 m d =
        T.normProj (Nat.le_add_right m d)
          (T.levelRGT (m + d) ((H + T.constDensitySub c).1.level (m + d + 1))) := rfl
    rw [hproj, hlev, T.normProj_add, ((T.b : ℝ) • T.constDensity c).proj_compat]; rfl
  have ht₁ := T.tendsto_rgtApproxSeq_limitRGT (H + T.constDensitySub c) m
  rw [hseq] at ht₁
  exact congrFun (tendsto_nhds_unique ht₁ ((T.tendsto_rgtApproxSeq_limitRGT H m).add
    (tendsto_const_nhds (x := ((T.b : ℝ) • T.constDensity c).level m)))) σ

/-- Descended inverse-limit renormalization group transformation `R : 𝒱̂ → 𝒱̂` (`line 954`). -/
noncomputable def quotientLimitRGT : T.QuotientVPhys → T.QuotientVPhys :=
  Quotient.lift
    (fun H : T.PhysicalSubspace ↦ (Submodule.Quotient.mk (T.limitRGT H) : T.QuotientVPhys))
    fun G H hGH ↦ by
      obtain ⟨c, hc⟩ := (T.mem_constEnergySubmodule_iff (G - H)).mp
        ((Submodule.quotientRel_def _).mp hGH)
      have hG : G = H + T.constDensitySub c := by rw [hc, add_sub_cancel]
      rw [hG, T.limitRGT_add_constDensity, Submodule.Quotient.eq, add_sub_cancel_left]
      exact T.constEnergySubmodule.smul_mem (T.b : ℝ) ⟨c, rfl⟩

@[simp]
theorem quotientLimitRGT_mk (H : T.PhysicalSubspace) :
    T.quotientLimitRGT (Submodule.Quotient.mk H) = Submodule.Quotient.mk (T.limitRGT H) := rfl

/-! ### Extremal Energy Densities `T(H)`, `B(H)` and Lemma 3.1 (`Lem2`) -/

/-- Level-`n` maximal energy density `(max H_n) / |Λ_n|` (`Section 3`, eq. 966). -/
noncomputable def levelTopDensity (v : T.InverseLimitSpace) (n : ℕ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (v.level n)) / (T.vol n : ℝ)

/-- Level-`n` minimal energy density `(min H_n) / |Λ_n|` (`Section 3`, eq. 966). -/
noncomputable def levelBotDensity (v : T.InverseLimitSpace) (n : ℕ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (v.level n)) / (T.vol n : ℝ)

theorem levelBotDensity_eq_neg_levelTopDensity_neg (v : T.InverseLimitSpace) (n : ℕ) :
    T.levelBotDensity v n = -T.levelTopDensity (-v) n := by
  dsimp [levelBotDensity, levelTopDensity]; rw [← neg_div]; congr 1
  refine le_antisymm ?_ ?_
  · rw [le_neg, Finset.sup'_le_iff]
    exact fun σ _ ↦ neg_le_neg (Finset.inf'_le (v.level n) (Finset.mem_univ σ))
  · rw [Finset.le_inf'_iff]
    intro σ _
    have hle := Finset.le_sup' ((-v).level n) (Finset.mem_univ σ)
    rw [InverseLimitSpace.neg_level] at hle
    linarith [show -v.level n σ = (-v.level n) σ from rfl]

/-- Monotonicity `(max v_n) / |Λ_n| ≤ (max v_{n+1}) / |Λ_{n+1}|` (`Section 3`, line 964). -/
theorem monotone_levelTopDensity (v : T.InverseLimitSpace) : Monotone (T.levelTopDensity v) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  dsimp [levelTopDensity]
  have hsup : (T.b : ℝ) * Finset.univ.sup' Finset.univ_nonempty (v.level n) ≤
      Finset.univ.sup' Finset.univ_nonempty (v.level (n + 1)) := by
    rw [← le_div_iff₀' T.b_cast_pos, Finset.sup'_le_iff]
    intro σ _
    have hcompat := congrFun (v.proj_compat (Nat.le_succ n)) σ
    change ((T.b : ℝ) ^ (n + 1 - n))⁻¹ *
        v.level (n + 1) (T.pullbackConfig (Nat.le_succ n) σ) = v.level n σ at hcompat
    rw [show n + 1 - n = 1 by omega, pow_one] at hcompat
    rw [le_div_iff₀' T.b_cast_pos, ← hcompat, ← mul_assoc, mul_inv_cancel₀ T.b_cast_ne_zero,
      one_mul]
    exact Finset.le_sup' (v.level (n + 1)) (Finset.mem_univ _)
  rw [T.vol_succ n, Nat.cast_mul,
    div_le_div_iff₀ (T.vol_cast_pos n) (mul_pos T.b_cast_pos (T.vol_cast_pos n))]
  calc Finset.univ.sup' Finset.univ_nonempty (v.level n) * ((T.b : ℝ) * (T.vol n : ℝ))
      = ((T.b : ℝ) * Finset.univ.sup' Finset.univ_nonempty (v.level n)) * (T.vol n : ℝ) := by ring
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (v.level (n + 1)) * (T.vol n : ℝ) :=
        mul_le_mul_of_nonneg_right hsup (T.vol_cast_pos n).le

/-- Antitonicity `(min v_{n+1}) / |Λ_{n+1}| ≤ (min v_n) / |Λ_n|` (`Section 3`, line 964). -/
theorem antitone_levelBotDensity (v : T.InverseLimitSpace) : Antitone (T.levelBotDensity v) :=
  fun m n hmn ↦ by
    rw [T.levelBotDensity_eq_neg_levelTopDensity_neg v m,
      T.levelBotDensity_eq_neg_levelTopDensity_neg v n]
    exact neg_le_neg (T.monotone_levelTopDensity (-v) hmn)

theorem levelEnergyDensity_eq_max_abs (v : T.InverseLimitSpace) (n : ℕ) :
    T.levelEnergyDensity v n = max |T.levelTopDensity v n| |T.levelBotDensity v n| := by
  change configSupNorm (v.level n) / (T.vol n : ℝ) = _
  dsimp [levelTopDensity, levelBotDensity]
  have hv : 0 < (T.vol n : ℝ) := T.vol_cast_pos n
  set M := Finset.univ.sup' Finset.univ_nonempty (v.level n)
  set m := Finset.univ.inf' Finset.univ_nonempty (v.level n)
  have hsup_eq : configSupNorm (v.level n) = max |M| |m| := by
    apply le_antisymm
    · rw [configSupNorm_le_iff (le_max_of_le_left (abs_nonneg M))]
      intro σ
      have hleM : v.level n σ ≤ M := Finset.le_sup' (v.level n) (Finset.mem_univ σ)
      have hlem : m ≤ v.level n σ := Finset.inf'_le (v.level n) (Finset.mem_univ σ)
      refine abs_le.mpr ⟨?_, hleM.trans ((le_abs_self M).trans (le_max_left |M| |m|))⟩
      linarith [neg_le_neg (le_max_right |M| |m|), neg_abs_le m]
    · refine max_le ?_ ?_
      · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v.level n)
        have hM : M = v.level n σ := hσ
        rw [hM]; exact abs_le_configSupNorm (v.level n) σ
      · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (v.level n)
        have hm : m = v.level n σ := hσ
        rw [hm]; exact abs_le_configSupNorm (v.level n) σ
  rw [hsup_eq, abs_div, abs_div, abs_of_pos hv]
  rcases le_total |M| |m| with hMm | hmM
  · rw [max_eq_right hMm, max_eq_right (div_le_div_of_nonneg_right hMm hv.le)]
  · rw [max_eq_left hmM, max_eq_left (div_le_div_of_nonneg_right hmM hv.le)]

theorem abs_levelTopDensity_le (H : T.PhysicalSubspace) (n : ℕ) :
    |T.levelTopDensity H.1 n| ≤ T.energyDensityNorm H :=
  (le_max_left _ |T.levelBotDensity H.1 n|).trans
    ((T.levelEnergyDensity_eq_max_abs H.1 n).symm.trans_le
      (T.levelEnergyDensity_le_energyDensityNorm H n))

theorem abs_levelBotDensity_le (H : T.PhysicalSubspace) (n : ℕ) :
    |T.levelBotDensity H.1 n| ≤ T.energyDensityNorm H :=
  (le_max_right |T.levelTopDensity H.1 n| _).trans
    ((T.levelEnergyDensity_eq_max_abs H.1 n).symm.trans_le
      (T.levelEnergyDensity_le_energyDensityNorm H n))

/-- Asymptotic maximal energy density `T(H) := lim_{n → ∞} (max H_n) / |Λ_n|` (`eq. 966`). -/
noncomputable def topEnergyDensity (H : T.PhysicalSubspace) : ℝ :=
  ⨆ n : ℕ, T.levelTopDensity H.1 n

/-- Asymptotic minimal energy density `B(H) := lim_{n → ∞} (min H_n) / |Λ_n|` (`eq. 966`). -/
noncomputable def botEnergyDensity (H : T.PhysicalSubspace) : ℝ :=
  ⨅ n : ℕ, T.levelBotDensity H.1 n

theorem tendsto_levelTopDensity (H : T.PhysicalSubspace) :
    Tendsto (T.levelTopDensity H.1) atTop (𝓝 (T.topEnergyDensity H)) :=
  tendsto_atTop_ciSup (T.monotone_levelTopDensity H.1)
    ⟨T.energyDensityNorm H, by
      rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans (T.abs_levelTopDensity_le H n)⟩

theorem tendsto_levelBotDensity (H : T.PhysicalSubspace) :
    Tendsto (T.levelBotDensity H.1) atTop (𝓝 (T.botEnergyDensity H)) :=
  tendsto_atTop_ciInf (T.antitone_levelBotDensity H.1)
    ⟨-T.energyDensityNorm H, by
      rintro _ ⟨n, rfl⟩; exact neg_le_of_abs_le (T.abs_levelBotDensity_le H n)⟩

theorem botEnergyDensity_le_topEnergyDensity (H : T.PhysicalSubspace) :
    T.botEnergyDensity H ≤ T.topEnergyDensity H :=
  le_of_tendsto_of_tendsto (T.tendsto_levelBotDensity H) (T.tendsto_levelTopDensity H)
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      ((Finset.inf'_le (H.1.level n) (Finset.mem_univ (fun _ ↦ false))).trans
        (Finset.le_sup' (H.1.level n) (Finset.mem_univ (fun _ ↦ false))))
      (T.vol_cast_pos n).le)

/-- Extremal representation `‖H‖ = max(|T(H)|, |B(H)|)` of the energy-density norm (`line 968`). -/
theorem energyDensityNorm_eq_max_extremal (H : T.PhysicalSubspace) :
    T.energyDensityNorm H = max |T.topEnergyDensity H| |T.botEnergyDensity H| := by
  have ht₁ := T.tendsto_levelEnergyDensity H
  rw [funext (T.levelEnergyDensity_eq_max_abs H.1)] at ht₁
  exact tendsto_nhds_unique ht₁
    ((T.tendsto_levelTopDensity H).abs.max (T.tendsto_levelBotDensity H).abs)

theorem levelTopDensity_add_constDensity (v : T.InverseLimitSpace) (c : ℝ) (n : ℕ) :
    T.levelTopDensity (v + T.constDensity c) n = T.levelTopDensity v n + c := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty ((v + T.constDensity c).level n) =
      Finset.univ.sup' Finset.univ_nonempty (v.level n) + (T.vol n : ℝ) * c := by
    refine le_antisymm (Finset.sup'_le _ _ fun σ _ ↦
      add_le_add_left (Finset.le_sup' (v.level n) (Finset.mem_univ σ)) _) ?_
    rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
    intro σ _
    have hle := Finset.le_sup' ((v + T.constDensity c).level n) (Finset.mem_univ σ)
    change v.level n σ + (T.vol n : ℝ) * c ≤ _ at hle
    linarith
  change Finset.univ.sup' Finset.univ_nonempty ((v + T.constDensity c).level n) / (T.vol n : ℝ) =
    Finset.univ.sup' Finset.univ_nonempty (v.level n) / (T.vol n : ℝ) + c
  rw [hsup, add_div, mul_div_cancel_left₀ _ (T.vol_cast_ne_zero n)]

/-- Shift law `T(H + C) = T(H) + C` (`Section 3`, line 968). -/
@[simp]
theorem topEnergyDensity_add_constDensity (H : T.PhysicalSubspace) (c : ℝ) :
    T.topEnergyDensity (H + T.constDensitySub c) = T.topEnergyDensity H + c := by
  have ht₁ := T.tendsto_levelTopDensity (H + T.constDensitySub c)
  rw [show T.levelTopDensity (H + T.constDensitySub c).1 = fun n ↦ T.levelTopDensity H.1 n + c from
    funext (T.levelTopDensity_add_constDensity H.1 c)] at ht₁
  exact tendsto_nhds_unique ht₁ ((T.tendsto_levelTopDensity H).add tendsto_const_nhds)

/-- Shift law `B(H + C) = B(H) + C` (`Section 3`, line 968). -/
@[simp]
theorem botEnergyDensity_add_constDensity (H : T.PhysicalSubspace) (c : ℝ) :
    T.botEnergyDensity (H + T.constDensitySub c) = T.botEnergyDensity H + c := by
  have ht₁ := T.tendsto_levelBotDensity (H + T.constDensitySub c)
  have hlev : T.levelBotDensity (H + T.constDensitySub c).1 =
      fun n ↦ T.levelBotDensity H.1 n + c := funext fun n ↦ by
    rw [T.levelBotDensity_eq_neg_levelTopDensity_neg,
      T.levelBotDensity_eq_neg_levelTopDensity_neg H.1 n]
    have hneg : -(H.1 + T.constDensity c) = -H.1 + T.constDensity (-c) := by
      ext k σ; change -(H.1.level k σ + (T.vol k : ℝ) * c) = -H.1.level k σ + (T.vol k : ℝ) * (-c)
      ring
    change -T.levelTopDensity (-(H.1 + T.constDensity c)) n = _
    rw [hneg, T.levelTopDensity_add_constDensity]; ring
  rw [hlev] at ht₁
  exact tendsto_nhds_unique ht₁ ((T.tendsto_levelBotDensity H).add tendsto_const_nhds)

/-- Midpoint energy density `(T(H') + B(H')) / 2` subtracted in `Lemma 3.1` (`eq. 970`). -/
noncomputable def midEnergyDensity (H' : T.PhysicalSubspace) : ℝ :=
  (T.topEnergyDensity H' + T.botEnergyDensity H') / 2

/-- Canonical norm-minimizing coset representative `H := H' - ((T(H') + B(H')) / 2)` (`Lem2`). -/
noncomputable def canonicalRep (H' : T.PhysicalSubspace) : T.PhysicalSubspace :=
  H' - T.constDensitySub (T.midEnergyDensity H')

@[simp]
theorem quotient_mk_canonicalRep (H' : T.PhysicalSubspace) :
    (Submodule.Quotient.mk (T.canonicalRep H') : T.QuotientVPhys) = Submodule.Quotient.mk H' := by
  rw [Submodule.Quotient.eq]
  have hdiff : T.canonicalRep H' - H' = T.constDensitySub (-T.midEnergyDensity H') := by
    rw [← T.constDensityLinearMap_apply, map_neg, T.constDensityLinearMap_apply]
    dsimp [canonicalRep]; abel
  rw [hdiff]; exact ⟨-T.midEnergyDensity H', rfl⟩

theorem topEnergyDensity_canonicalRep (H' : T.PhysicalSubspace) :
    T.topEnergyDensity (T.canonicalRep H') =
      (T.topEnergyDensity H' - T.botEnergyDensity H') / 2 := by
  have heq : T.canonicalRep H' = H' + T.constDensitySub (-T.midEnergyDensity H') := by
    dsimp [canonicalRep]
    rw [sub_eq_add_neg, ← T.constDensityLinearMap_apply, ← map_neg, T.constDensityLinearMap_apply]
  rw [heq, T.topEnergyDensity_add_constDensity]; dsimp [midEnergyDensity]; ring

theorem botEnergyDensity_canonicalRep (H' : T.PhysicalSubspace) :
    T.botEnergyDensity (T.canonicalRep H') =
      -((T.topEnergyDensity H' - T.botEnergyDensity H') / 2) := by
  have heq : T.canonicalRep H' = H' + T.constDensitySub (-T.midEnergyDensity H') := by
    dsimp [canonicalRep]
    rw [sub_eq_add_neg, ← T.constDensityLinearMap_apply, ← map_neg, T.constDensityLinearMap_apply]
  rw [heq, T.botEnergyDensity_add_constDensity]; dsimp [midEnergyDensity]; ring

/-- Shifting `canonicalRep H'` by `c` increases its norm by `|c|` (`Section 3`, lines 974–977). -/
theorem norm_canonicalRep_add_constDensity (H' : T.PhysicalSubspace) (c : ℝ) :
    ‖T.canonicalRep H' + T.constDensitySub c‖ =
      (T.topEnergyDensity H' - T.botEnergyDensity H') / 2 + |c| := by
  rw [T.norm_physicalSubspace_eq, T.energyDensityNorm_eq_max_extremal,
    T.topEnergyDensity_add_constDensity, T.botEnergyDensity_add_constDensity,
    T.topEnergyDensity_canonicalRep, T.botEnergyDensity_canonicalRep]
  set r : ℝ := (T.topEnergyDensity H' - T.botEnergyDensity H') / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith [T.botEnergyDensity_le_topEnergyDensity H']
  rcases le_total 0 c with hc | hc
  · rw [show |r + c| = r + |c| by rw [abs_of_nonneg (by linarith), abs_of_nonneg hc],
      max_eq_left (by rw [abs_of_nonneg hc, abs_le]; constructor <;> linarith)]
  · rw [show |-r + c| = r + |c| by rw [abs_of_nonpos (by linarith), abs_of_nonpos hc]; ring,
      max_eq_right (by rw [abs_of_nonpos hc, abs_le]; constructor <;> linarith)]

theorem norm_canonicalRep (H' : T.PhysicalSubspace) :
    ‖T.canonicalRep H'‖ = (T.topEnergyDensity H' - T.botEnergyDensity H') / 2 := by
  have h := T.norm_canonicalRep_add_constDensity H' 0
  rw [← T.constDensityLinearMap_apply, map_zero, add_zero, abs_zero, add_zero] at h
  exact h

/-- Explicit formula `‖[Ĥ]‖ = (T(H') - B(H')) / 2` for the quotient norm (`Section 3`, eq. 970). -/
theorem norm_quotient_mk_eq_half_sub (H' : T.PhysicalSubspace) :
    ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖ =
      (T.topEnergyDensity H' - T.botEnergyDensity H') / 2 := by
  rw [← T.quotient_mk_canonicalRep H']
  refine le_antisymm
    ((Submodule.Quotient.norm_mk_le T.constEnergySubmodule _).trans_eq (T.norm_canonicalRep H'))
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨G, hG, hnorm⟩ :=
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (T.canonicalRep H') : T.QuotientVPhys) hε
  have hmem : G - T.canonicalRep H' ∈ T.constEnergySubmodule := by rwa [← Submodule.Quotient.eq]
  obtain ⟨c, hc⟩ := (T.mem_constEnergySubmodule_iff _).mp hmem
  have hG_eq : G = T.canonicalRep H' + T.constDensitySub c := by rw [hc, add_sub_cancel]
  rw [hG_eq, T.norm_canonicalRep_add_constDensity] at hnorm
  linarith [abs_nonneg c]

/-- Symmetric extremal balance `T(H) = -B(H) = ‖[Ĥ]‖` (`Section 3`, eq. 974). -/
theorem extremal_canonicalRep_eq_norm_quotient (H' : T.PhysicalSubspace) :
    T.topEnergyDensity (T.canonicalRep H') = ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖ ∧
      -T.botEnergyDensity (T.canonicalRep H') = ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖ := by
  rw [T.norm_quotient_mk_eq_half_sub, T.topEnergyDensity_canonicalRep,
    T.botEnergyDensity_canonicalRep]
  exact ⟨rfl, by ring⟩

/-- Strict norm growth `‖H + C‖ > ‖H‖` for every nonzero shift `c ≠ 0` (`Section 3`, line 976). -/
theorem norm_canonicalRep_lt_add_constDensity (H' : T.PhysicalSubspace) {c : ℝ} (hc : c ≠ 0) :
    ‖T.canonicalRep H'‖ < ‖T.canonicalRep H' + T.constDensitySub c‖ := by
  rw [T.norm_canonicalRep, T.norm_canonicalRep_add_constDensity]
  linarith [abs_pos.mpr hc]

/-- Coset-representative form of **Lemma 3.1 (`Lem2`)**: `canonicalRep H'` is the unique element `H`
in `[H']` satisfying `‖H‖ = ‖[H']‖` (`main.tex`, lines 959–977). -/
theorem lemma_3_1_canonicalRep (H' : T.PhysicalSubspace) :
    ((Submodule.Quotient.mk (T.canonicalRep H') : T.QuotientVPhys) = Submodule.Quotient.mk H' ∧
      ‖T.canonicalRep H'‖ = ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖) ∧
    ∀ G : T.PhysicalSubspace,
      (Submodule.Quotient.mk G : T.QuotientVPhys) = Submodule.Quotient.mk H' ∧
        ‖G‖ = ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖ →
      G = T.canonicalRep H' := by
  refine ⟨⟨T.quotient_mk_canonicalRep H', ?_⟩, fun G ⟨hGq, hGnorm⟩ ↦ ?_⟩
  · rw [T.norm_canonicalRep, T.norm_quotient_mk_eq_half_sub]
  · have hmem : G - T.canonicalRep H' ∈ T.constEnergySubmodule := by
      rw [← Submodule.Quotient.eq, T.quotient_mk_canonicalRep]; exact hGq
    obtain ⟨c, hc⟩ := (T.mem_constEnergySubmodule_iff _).mp hmem
    have hG_eq : G = T.canonicalRep H' + T.constDensitySub c := by rw [hc, add_sub_cancel]
    have hc0 : c = 0 := by
      rw [hG_eq, T.norm_canonicalRep_add_constDensity, T.norm_quotient_mk_eq_half_sub] at hGnorm
      exact abs_eq_zero.mp (by linarith)
    rw [hG_eq, hc0, ← T.constDensityLinearMap_apply, map_zero, add_zero]

/-- **Lemma 3.1 (`Lem2`)**: for every coset `q ∈ 𝒱̂ = 𝒱_phys / ℝ`, there exists a unique element
`H ∈ q` such that `‖H‖ = ‖q‖` (`main.tex`, lines 959–977). -/
theorem lemma_3_1 (q : T.QuotientVPhys) :
    ∃! H : T.PhysicalSubspace,
      (Submodule.Quotient.mk H : T.QuotientVPhys) = q ∧ ‖H‖ = ‖q‖ := by
  obtain ⟨H', rfl⟩ := Submodule.Quotient.mk_surjective T.constEnergySubmodule q
  obtain ⟨hex, huniq⟩ := T.lemma_3_1_canonicalRep H'
  exact ⟨T.canonicalRep H', hex, huniq⟩

/-! ### Corollary 3.2: Lipschitz Continuity of `R` on `𝒱̂` -/

/-- **Corollary 3.2 (Lipschitz bound)**: the descended renormalization group transformation
`R : 𝒱̂ → 𝒱̂` is `b`-Lipschitz with respect to the quotient norm (`main.tex`, eq. 986).
Applying `lemma_3_1` to `q₁ - q₂` yields representatives `G = H + D` of `q₁` and `H` of `q₂` with
`‖G - H‖ = ‖q₁ - q₂‖`, from which `theorem_2_7_lipschitz` and `‖[L]‖ ≤ ‖L‖` give the bound. -/
theorem corollary_3_2_lipschitz : LipschitzWith (T.b : ℝ≥0) T.quotientLimitRGT := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_natCast]
  obtain ⟨H, rfl⟩ := Submodule.Quotient.mk_surjective T.constEnergySubmodule q₂
  obtain ⟨D, ⟨hDq, hDnorm⟩, _⟩ := T.lemma_3_1 (q₁ - Submodule.Quotient.mk H)
  let G : T.PhysicalSubspace := H + D
  have hGq₁ : (Submodule.Quotient.mk G : T.QuotientVPhys) = q₁ := by
    change Submodule.Quotient.mk H + Submodule.Quotient.mk D = q₁
    rw [hDq, add_sub_cancel]
  rw [← hGq₁, T.quotientLimitRGT_mk, T.quotientLimitRGT_mk, ← Submodule.Quotient.mk_sub]
  calc ‖(Submodule.Quotient.mk (T.limitRGT G - T.limitRGT H) : T.QuotientVPhys)‖
      ≤ ‖T.limitRGT G - T.limitRGT H‖ := Submodule.Quotient.norm_mk_le T.constEnergySubmodule _
    _ ≤ (T.b : ℝ) * ‖G - H‖ := by
        simpa [dist_eq_norm, NNReal.coe_natCast] using T.theorem_2_7_lipschitz.dist_le_mul G H
    _ = (T.b : ℝ) * ‖(Submodule.Quotient.mk G : T.QuotientVPhys) - Submodule.Quotient.mk H‖ := by
        rw [add_sub_cancel_left H D, hDnorm, hGq₁]

/-- **Corollary 3.2**: `R : 𝒱̂ → 𝒱̂` is continuous with respect to `‖·‖` (`lines 979–988`). -/
theorem corollary_3_2 : Continuous T.quotientLimitRGT := T.corollary_3_2_lipschitz.continuous

/-! ### Lemma 3.3 and Cumulant Generating Function Expansion -/

/-- Kernel normalization factor `𝒩_n := 2^{|Λ_{n+1}| - |Λ_n|}` (`Section 3`, eq. 999). -/
noncomputable def kernelNorm (n : ℕ) : ℝ := (2 : ℝ) ^ (T.vol (n + 1) - T.vol n)

theorem kernelNorm_pos (n : ℕ) : 0 < T.kernelNorm n := by dsimp [kernelNorm]; positivity

/-- **Lemma 3.3**: for every level `n` and coarse configuration `σ ∈ Ω_{Λ_n}`,
`∑_{s ∈ Ω_{Λ_{n+1}}} T_{n+1}(σ | s) = 2^{|Λ_{n+1}| - |Λ_n|} = 𝒩_n`; in particular, the sum is
independent of `σ` (`main.tex`, lines 996–1024). -/
theorem lemma_3_3 (n : ℕ) (σ : SpinConfig (T.VAt n)) :
    (∑ s : SpinConfig (T.VAt (n + 1)), finiteVolumeKernel T.rule (T.block n) σ s) =
      (2 : ℝ) ^ (T.vol (n + 1) - T.vol n) := by
  set S : ℝ := ∑ s : SpinConfig (T.VAt (n + 1)), finiteVolumeKernel T.rule (T.block n) σ s
  have hconst : ∀ τ : SpinConfig (T.VAt n),
      (∑ s : SpinConfig (T.VAt (n + 1)), finiteVolumeKernel T.rule (T.block n) τ s) = S :=
    fun τ ↦ sum_finiteVolumeKernel_eq_of_any T.rule (T.block n) τ σ
  have hdouble := sum_sum_finiteVolumeKernel T.rule (T.block n)
  have hcard_n1 : Fintype.card (T.VAt (n + 1)) = T.vol (n + 1) := rfl
  have hcard_cfg : (Fintype.card (SpinConfig (T.VAt n)) : ℝ) = (2 : ℝ) ^ T.vol n := by
    have hc : Fintype.card (SpinConfig (T.VAt n)) = 2 ^ T.vol n := by
      change Fintype.card (T.VAt n → Bool) = 2 ^ T.vol n
      rw [Fintype.card_fun, Fintype.card_bool]; rfl
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard_n1] at hdouble
  simp_rw [hconst] at hdouble
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_cfg] at hdouble
  have hvol_le : T.vol n ≤ T.vol (n + 1) :=
    (T.vol_succ n).symm ▸ Nat.le_mul_of_pos_left _ T.b_pos
  have hpow : (2 : ℝ) ^ T.vol (n + 1) =
      (2 : ℝ) ^ T.vol n * (2 : ℝ) ^ (T.vol (n + 1) - T.vol n) := by
    rw [← pow_add, Nat.add_sub_of_le hvol_le]
  rw [hpow] at hdouble
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hdouble

/-- Conditional kernel probability mass function `P_σ(s) := T_{n+1}(σ | s) / 𝒩_n` (`eq. 1033`). -/
noncomputable def kernelCondPMF (n : ℕ) (σ : SpinConfig (T.VAt n)) :
    PMF (SpinConfig (T.VAt (n + 1))) :=
  PMF.ofFintype
    (fun s ↦ ENNReal.ofReal (finiteVolumeKernel T.rule (T.block n) σ s / T.kernelNorm n))
    (by
      have hN : 0 < T.kernelNorm n := T.kernelNorm_pos n
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦
        div_nonneg (finiteVolumeKernel_nonneg T.rule (T.block n) σ s) hN.le,
        ← Finset.sum_div, T.lemma_3_3 n σ]
      change ENNReal.ofReal (T.kernelNorm n / T.kernelNorm n) = 1
      rw [div_self hN.ne', ENNReal.ofReal_one])

@[simp]
theorem kernelCondPMF_apply (n : ℕ) (σ : SpinConfig (T.VAt n))
    (s : SpinConfig (T.VAt (n + 1))) :
    T.kernelCondPMF n σ s =
      ENNReal.ofReal (finiteVolumeKernel T.rule (T.block n) σ s / T.kernelNorm n) := by
  simp [kernelCondPMF]

theorem kernelCondPMF_toReal (n : ℕ) (σ : SpinConfig (T.VAt n))
    (s : SpinConfig (T.VAt (n + 1))) :
    (T.kernelCondPMF n σ s).toReal =
      finiteVolumeKernel T.rule (T.block n) σ s / T.kernelNorm n := by
  rw [T.kernelCondPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (finiteVolumeKernel_nonneg T.rule (T.block n) σ s) (T.kernelNorm_pos n).le)]

/-- Moment-generating function of `X : Ω_{Λ_{n+1}} → ℝ` under `P_σ` as a finite sum. -/
theorem mgf_kernelCondPMF (n : ℕ) (σ : SpinConfig (T.VAt n))
    (X : SpinConfig (T.VAt (n + 1)) → ℝ) (t : ℝ) :
    ProbabilityTheory.mgf X (T.kernelCondPMF n σ).toMeasure t =
      ∑ s : SpinConfig (T.VAt (n + 1)),
        (finiteVolumeKernel T.rule (T.block n) σ s / T.kernelNorm n) * Real.exp (t * X s) := by
  change ∫ s, Real.exp (t * X s) ∂(T.kernelCondPMF n σ).toMeasure = _
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_eq_mul, T.kernelCondPMF_toReal]

/-- Cumulant-generating-function representation of `ω_{n,m} R_{n+1} H_{n+1}` (`Section 3`,
eqs. 992 & 1028–1035) in terms of `h_{n+1} := b^{-(n+1)} H_{n+1}` and `P_{π^* σ}`. -/
theorem normProj_levelRGT_eq_sub_cgf {n m : ℕ} (hmn : m ≤ n)
    (H : SpinConfig (T.VAt (n + 1)) → ℝ) (σ : SpinConfig (T.VAt m)) :
    let h : SpinConfig (T.VAt (n + 1)) → ℝ := ((T.b : ℝ) ^ (n + 1))⁻¹ • H
    T.normProj hmn (T.levelRGT n H) σ =
      -((T.b : ℝ) ^ (n - m))⁻¹ * Real.log (T.kernelNorm n) -
        ((T.b : ℝ) ^ (n - m))⁻¹ *
          ProbabilityTheory.cgf h
            (T.kernelCondPMF n (T.pullbackConfig hmn σ)).toMeasure
            (-((T.b : ℝ) ^ (n + 1))) := by
  intro h
  set τ : SpinConfig (T.VAt n) := T.pullbackConfig hmn σ
  set μ : Measure (SpinConfig (T.VAt (n + 1))) := (T.kernelCondPMF n τ).toMeasure
  have hN : 0 < T.kernelNorm n := T.kernelNorm_pos n
  have hbn1 : (T.b : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ T.b_cast_ne_zero
  have hmgf_eq :
      (∑ s : SpinConfig (T.VAt (n + 1)),
        finiteVolumeKernel T.rule (T.block n) τ s * Real.exp (-H s)) =
      T.kernelNorm n * ProbabilityTheory.mgf h μ (-((T.b : ℝ) ^ (n + 1))) := by
    rw [T.mgf_kernelCondPMF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hexp : -((T.b : ℝ) ^ (n + 1)) * h s = -H s := by
      change -((T.b : ℝ) ^ (n + 1)) * (((T.b : ℝ) ^ (n + 1))⁻¹ * H s) = -H s
      rw [neg_mul, mul_inv_cancel_left₀ hbn1]
    rw [hexp, ← mul_assoc, mul_div_cancel₀ _ hN.ne']
  have hmgf_pos : 0 < ProbabilityTheory.mgf h μ (-((T.b : ℝ) ^ (n + 1))) :=
    pos_of_mul_pos_right (hmgf_eq ▸ finiteRGTSum_pos T.rule (T.block n) H τ) hN.le
  have hrgt : T.levelRGT n H τ =
      -Real.log (T.kernelNorm n) - ProbabilityTheory.cgf h μ (-((T.b : ℝ) ^ (n + 1))) := by
    change finiteRGT T.rule (T.block n) H τ = _
    rw [finiteRGT_apply, hmgf_eq, Real.log_mul hN.ne' hmgf_pos.ne']
    change -(Real.log (T.kernelNorm n) + ProbabilityTheory.cgf h μ (-((T.b : ℝ) ^ (n + 1)))) = _
    ring
  change ((T.b : ℝ) ^ (n - m))⁻¹ * T.levelRGT n H τ = _
  rw [hrgt]; ring

/-- On the finite configuration space `Ω_{Λ_{n+1}}`, `integrableExpSet X P_σ = Set.univ`. -/
@[simp]
theorem integrableExpSet_kernelCondPMF_eq_univ (n : ℕ) (σ : SpinConfig (T.VAt n))
    (X : SpinConfig (T.VAt (n + 1)) → ℝ) :
    ProbabilityTheory.integrableExpSet X (T.kernelCondPMF n σ).toMeasure = Set.univ := by
  ext t
  simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Integrable.of_finite

/-- Real-analyticity of `t ↦ cgf X (kernelCondPMF n σ).toMeasure t` at every `t ∈ ℝ`. -/
theorem analyticAt_cgf_kernelCondPMF (n : ℕ) (σ : SpinConfig (T.VAt n))
    (X : SpinConfig (T.VAt (n + 1)) → ℝ) (t : ℝ) :
    AnalyticAt ℝ (ProbabilityTheory.cgf X (T.kernelCondPMF n σ).toMeasure) t :=
  ProbabilityTheory.analyticAt_cgf (by simp)

/-- `C^∞` smoothness of `t ↦ cgf X (kernelCondPMF n σ).toMeasure t` on all of `ℝ`. -/
theorem contDiff_cgf_kernelCondPMF (n : ℕ) (σ : SpinConfig (T.VAt n))
    (X : SpinConfig (T.VAt (n + 1)) → ℝ) :
    ContDiff ℝ ⊤ (ProbabilityTheory.cgf X (T.kernelCondPMF n σ).toMeasure) :=
  contDiff_iff_contDiffAt.mpr fun t ↦ (T.analyticAt_cgf_kernelCondPMF n σ X t).contDiffAt

/-- Formal Taylor/cumulant power series `∑_{k=0}^∞ (κ_k(X; P_σ) / k!) t^k` of `cgf X P_σ` at `0`. -/
noncomputable def cumulantPowerSeries (n : ℕ) (σ : SpinConfig (T.VAt n))
    (X : SpinConfig (T.VAt (n + 1)) → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ
    (fun k ↦ ProbabilityTheory.cumulant X k (T.kernelCondPMF n σ).toMeasure / (k ! : ℝ))

/-- The cumulant power series of `cgf X P_σ` at `0` has positive radius of convergence and
represents `cgf X P_σ` on its entire open convergence ball `Metric.eball 0 p.radius`. -/
theorem hasFPowerSeriesOnBall_cgf_kernelCondPMF (n : ℕ) (σ : SpinConfig (T.VAt n))
    (X : SpinConfig (T.VAt (n + 1)) → ℝ) :
    0 < (T.cumulantPowerSeries n σ X).radius ∧
      HasFPowerSeriesOnBall
        (ProbabilityTheory.cgf X (T.kernelCondPMF n σ).toMeasure)
        (T.cumulantPowerSeries n σ X) 0 (T.cumulantPowerSeries n σ X).radius := by
  have hf : HasFPowerSeriesAt
      (ProbabilityTheory.cgf X (T.kernelCondPMF n σ).toMeasure)
      (T.cumulantPowerSeries n σ X) 0 :=
    (T.analyticAt_cgf_kernelCondPMF n σ X 0).hasFPowerSeriesAt
  have hanNhd : AnalyticOnNhd ℝ (ProbabilityTheory.cgf X (T.kernelCondPMF n σ).toMeasure)
      (Metric.eball 0 (T.cumulantPowerSeries n σ X).radius) :=
    fun t _ ↦ T.analyticAt_cgf_kernelCondPMF n σ X t
  exact ⟨hf.radius_pos, hanNhd.analyticOn.hasFPowerSeriesOnBall hf.radius_pos⟩

/-- Convergent cumulant expansion `K_{X, P_σ}(t) = ∑_{k=1}^∞ (κ_k(X; P_σ) / k!) t^k` on the open
convergence ball around `0`. -/
theorem hasSum_cgf_cumulant_kernelCondPMF (n : ℕ) (σ : SpinConfig (T.VAt n))
    (X : SpinConfig (T.VAt (n + 1)) → ℝ) {t : ℝ}
    (ht : ENNReal.ofReal |t| < (T.cumulantPowerSeries n σ X).radius) :
    HasSum
      (fun k : ℕ ↦
        (ProbabilityTheory.cumulant X (k + 1) (T.kernelCondPMF n σ).toMeasure / ((k + 1)! : ℝ)) *
          t ^ (k + 1))
      (ProbabilityTheory.cgf X (T.kernelCondPMF n σ).toMeasure t) := by
  obtain ⟨_, hball⟩ := T.hasFPowerSeriesOnBall_cgf_kernelCondPMF n σ X
  have hsum0 := hball.hasSum (by simpa [edist_dist, Real.dist_eq] using ht)
  rw [zero_add] at hsum0
  have hterm : (fun k : ℕ ↦ T.cumulantPowerSeries n σ X k fun _ : Fin k ↦ t) =
      fun k : ℕ ↦
        (ProbabilityTheory.cumulant X k (T.kernelCondPMF n σ).toMeasure / (k ! : ℝ)) * t ^ k := by
    ext k; simp [cumulantPowerSeries, mul_comm]
  rw [hterm, ← hasSum_nat_add_iff' 1] at hsum0
  simpa [Finset.sum_range_one] using hsum0

/-- **Convergent cumulant series for `ω_{n,m} R_{n+1} H_{n+1}` (`Section 3`, eq. 1037)**:
whenever `b^{n+1}` lies inside the convergence radius of the cumulant series of
`h_{n+1} = b^{-(n+1)} H_{n+1}`, removing `-b^{-(n-m)} ln(𝒩_n)` yields
`b^{m+1} ∑_{k=1}^∞ ((-b^{n+1})^{k-1} / k!) κ_k(h_{n+1}; P_{π^* σ})`. -/
theorem hasSum_normProj_levelRGT_cumulant {n m : ℕ} (hmn : m ≤ n)
    (H : SpinConfig (T.VAt (n + 1)) → ℝ) (σ : SpinConfig (T.VAt m))
    (hr : ENNReal.ofReal ((T.b : ℝ) ^ (n + 1)) <
      (T.cumulantPowerSeries n (T.pullbackConfig hmn σ) (((T.b : ℝ) ^ (n + 1))⁻¹ • H)).radius) :
    let h : SpinConfig (T.VAt (n + 1)) → ℝ := ((T.b : ℝ) ^ (n + 1))⁻¹ • H
    let μ := (T.kernelCondPMF n (T.pullbackConfig hmn σ)).toMeasure
    HasSum
      (fun k : ℕ ↦
        (T.b : ℝ) ^ (m + 1) *
          (((-((T.b : ℝ) ^ (n + 1))) ^ k / ((k + 1)! : ℝ)) *
            ProbabilityTheory.cumulant h (k + 1) μ))
      (T.normProj hmn (T.levelRGT n H) σ +
        ((T.b : ℝ) ^ (n - m))⁻¹ * Real.log (T.kernelNorm n)) := by
  intro h μ
  have ht : ENNReal.ofReal |-((T.b : ℝ) ^ (n + 1))| <
      (T.cumulantPowerSeries n (T.pullbackConfig hmn σ) h).radius := by
    rwa [abs_neg, abs_of_pos (pow_pos T.b_cast_pos _)]
  have hcgf := (T.hasSum_cgf_cumulant_kernelCondPMF n (T.pullbackConfig hmn σ) h ht).mul_left
    (-((T.b : ℝ) ^ (n - m))⁻¹)
  have hdecomp := T.normProj_levelRGT_eq_sub_cgf hmn H σ
  dsimp only at hdecomp
  rw [show -((T.b : ℝ) ^ (n - m))⁻¹ * ProbabilityTheory.cgf h μ (-((T.b : ℝ) ^ (n + 1))) =
      T.normProj hmn (T.levelRGT n H) σ +
        ((T.b : ℝ) ^ (n - m))⁻¹ * Real.log (T.kernelNorm n) by linarith] at hcgf
  have hscale : -((T.b : ℝ) ^ (n - m))⁻¹ * (-((T.b : ℝ) ^ (n + 1))) = (T.b : ℝ) ^ (m + 1) := by
    rw [neg_mul_neg, show n + 1 = (n - m) + (m + 1) by omega, pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero _ T.b_cast_ne_zero)]
  refine hcgf.congr_fun fun k ↦ ?_
  symm
  rw [pow_succ (-((T.b : ℝ) ^ (n + 1))) k]
  calc -((T.b : ℝ) ^ (n - m))⁻¹ *
        ((ProbabilityTheory.cumulant h (k + 1) μ / ((k + 1)! : ℝ)) *
          ((-((T.b : ℝ) ^ (n + 1))) ^ k * -((T.b : ℝ) ^ (n + 1))))
      = (-((T.b : ℝ) ^ (n - m))⁻¹ * (-((T.b : ℝ) ^ (n + 1)))) *
          (((-((T.b : ℝ) ^ (n + 1))) ^ k / ((k + 1)! : ℝ)) *
            ProbabilityTheory.cumulant h (k + 1) μ) := by ring
    _ = (T.b : ℝ) ^ (m + 1) *
          (((-((T.b : ℝ) ^ (n + 1))) ^ k / ((k + 1)! : ℝ)) *
            ProbabilityTheory.cumulant h (k + 1) μ) := by rw [hscale]

/-- **Unconditional order-`N` Taylor–cumulant expansion with Lagrange remainder (`eq. 1037`)**:
for every `N ∈ ℕ` and `H : Ω_{Λ_{n+1}} → ℝ`, there exists `ξ ∈ (-b^{n+1}, 0)` such that
`ω_{n,m} R_{n+1} H_{n+1}(σ) + b^{-(n-m)} ln(𝒩_n)` equals the truncated cumulant sum plus the
order-`(N + 1)` Lagrange remainder. -/
theorem taylor_normProj_levelRGT_cumulant {n m : ℕ} (hmn : m ≤ n)
    (H : SpinConfig (T.VAt (n + 1)) → ℝ) (σ : SpinConfig (T.VAt m)) (N : ℕ) :
    let h : SpinConfig (T.VAt (n + 1)) → ℝ := ((T.b : ℝ) ^ (n + 1))⁻¹ • H
    let μ := (T.kernelCondPMF n (T.pullbackConfig hmn σ)).toMeasure
    ∃ ξ ∈ Set.Ioo (-((T.b : ℝ) ^ (n + 1))) 0,
      T.normProj hmn (T.levelRGT n H) σ +
          ((T.b : ℝ) ^ (n - m))⁻¹ * Real.log (T.kernelNorm n) =
        (T.b : ℝ) ^ (m + 1) *
          (∑ k ∈ Finset.range N,
            (((-((T.b : ℝ) ^ (n + 1))) ^ k / ((k + 1)! : ℝ)) *
              ProbabilityTheory.cumulant h (k + 1) μ)) +
        (T.b : ℝ) ^ (m + 1) *
          (((-((T.b : ℝ) ^ (n + 1))) ^ N / ((N + 1)! : ℝ)) *
            iteratedDeriv (N + 1) (ProbabilityTheory.cgf h μ) ξ) := by
  intro h μ
  set x : ℝ := -((T.b : ℝ) ^ (n + 1))
  have hx_lt : x < 0 := neg_lt_zero.mpr (pow_pos T.b_cast_pos _)
  have hsmooth : ContDiff ℝ ⊤ (ProbabilityTheory.cgf h μ) :=
    T.contDiff_cgf_kernelCondPMF n (T.pullbackConfig hmn σ) h
  obtain ⟨ξ, hξ, htaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx_lt.ne'
    ((hsmooth.of_le le_top).contDiffOn (s := Set.uIcc 0 x))
  rw [Set.uIoo_of_gt hx_lt] at hξ
  refine ⟨ξ, hξ, ?_⟩
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 x) := uniqueDiffOn_uIcc hx_lt.ne'
  have hpoly : taylorWithinEval (ProbabilityTheory.cgf h μ) N (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range N,
        (x ^ (k + 1) / ((k + 1)! : ℝ)) * ProbabilityTheory.cumulant h (k + 1) μ := by
    rw [taylor_within_apply]
    have hderiv : ∀ k : ℕ,
        iteratedDerivWithin k (ProbabilityTheory.cgf h μ) (Set.uIcc 0 x) 0 =
          ProbabilityTheory.cumulant h k μ := fun k ↦ by
      rw [ProbabilityTheory.cumulant_def, iteratedDeriv_eq_iteratedFDeriv,
        iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv hu ((hsmooth.of_le le_top).contDiffAt)
          Set.left_mem_uIcc]
    simp_rw [hderiv, sub_zero, smul_eq_mul]
    rw [Finset.sum_range_succ']
    simp only [ProbabilityTheory.cumulant_zero_right, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcgf_eq : ProbabilityTheory.cgf h μ x =
      (∑ k ∈ Finset.range N,
        (x ^ (k + 1) / ((k + 1)! : ℝ)) * ProbabilityTheory.cumulant h (k + 1) μ) +
      iteratedDeriv (N + 1) (ProbabilityTheory.cgf h μ) ξ * x ^ (N + 1) / ((N + 1)! : ℝ) := by
    rw [hpoly, sub_zero] at htaylor; linarith
  have hdecomp := T.normProj_levelRGT_eq_sub_cgf hmn H σ
  dsimp only at hdecomp
  have hlhs : T.normProj hmn (T.levelRGT n H) σ +
      ((T.b : ℝ) ^ (n - m))⁻¹ * Real.log (T.kernelNorm n) =
      -((T.b : ℝ) ^ (n - m))⁻¹ * ProbabilityTheory.cgf h μ x := by dsimp [x]; linarith
  have hscale : -((T.b : ℝ) ^ (n - m))⁻¹ * x = (T.b : ℝ) ^ (m + 1) := by
    dsimp [x]
    rw [neg_mul_neg, show n + 1 = (n - m) + (m + 1) by omega, pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero _ T.b_cast_ne_zero)]
  rw [hlhs, hcgf_eq, mul_add, Finset.mul_sum]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ x k]
    calc -((T.b : ℝ) ^ (n - m))⁻¹ *
          (((x ^ k * x) / ((k + 1)! : ℝ)) * ProbabilityTheory.cumulant h (k + 1) μ)
        = (-((T.b : ℝ) ^ (n - m))⁻¹ * x) *
            ((x ^ k / ((k + 1)! : ℝ)) * ProbabilityTheory.cumulant h (k + 1) μ) := by ring
      _ = (T.b : ℝ) ^ (m + 1) *
            ((x ^ k / ((k + 1)! : ℝ)) * ProbabilityTheory.cumulant h (k + 1) μ) := by rw [hscale]
  · rw [pow_succ x N]
    calc -((T.b : ℝ) ^ (n - m))⁻¹ *
          (iteratedDeriv (N + 1) (ProbabilityTheory.cgf h μ) ξ * (x ^ N * x) / ((N + 1)! : ℝ))
        = (-((T.b : ℝ) ^ (n - m))⁻¹ * x) *
            ((x ^ N / ((N + 1)! : ℝ)) *
              iteratedDeriv (N + 1) (ProbabilityTheory.cgf h μ) ξ) := by ring
      _ = (T.b : ℝ) ^ (m + 1) *
            ((x ^ N / ((N + 1)! : ℝ)) *
              iteratedDeriv (N + 1) (ProbabilityTheory.cgf h μ) ξ) := by rw [hscale]

/-- Degree-`k` norm homogeneity of cumulants (`Section 3`, line 1038): for any nonzero observable
`X` on `Ω_{Λ_{n+1}}`, writing `X = ‖X‖_∞ X̂` with `‖X̂‖_∞ = 1` factors out `‖X‖_∞^k`. -/
theorem cumulant_eq_configSupNorm_pow_mul (n : ℕ) (σ : SpinConfig (T.VAt n))
    {X : SpinConfig (T.VAt (n + 1)) → ℝ} (hX : X ≠ 0) (k : ℕ) :
    let Xhat := (configSupNorm X)⁻¹ • X
    configSupNorm Xhat = 1 ∧
      ProbabilityTheory.cumulant X k (T.kernelCondPMF n σ).toMeasure =
        (configSupNorm X) ^ k *
          ProbabilityTheory.cumulant Xhat k (T.kernelCondPMF n σ).toMeasure := by
  intro Xhat
  have hnorm_pos : 0 < configSupNorm X :=
    (configSupNorm_nonneg X).lt_of_ne' (mt (configSupNorm_eq_zero_iff X).mp hX)
  have hunit : configSupNorm Xhat = 1 := by
    dsimp [Xhat]
    rw [configSupNorm_smul, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
  have hX_eq : X = fun s ↦ configSupNorm X * Xhat s := funext fun s ↦
    (mul_inv_cancel_left₀ hnorm_pos.ne' (X s)).symm
  refine ⟨hunit, ?_⟩
  conv_lhs => rw [hX_eq]
  exact ProbabilityTheory.cumulant_const_mul (by simp) (configSupNorm X) k

/-- Choosing `H = canonicalRep H'` from `Lemma 3.1` ensures `‖b^{-n} H_n‖_∞ ≤ ‖[H']‖` at every
level `n` and `lim_{n → ∞} ‖b^{-n} H_n‖_∞ = ‖[H']‖` whenever `|Λ_0| = 1` (`line 1039`). -/
theorem configSupNorm_rescaled_canonicalRep_of_vol_zero_eq_one
    (h0 : T.vol 0 = 1) (H' : T.PhysicalSubspace) :
    let H := T.canonicalRep H'
    (∀ n : ℕ,
      configSupNorm (((T.b : ℝ) ^ n)⁻¹ • H.1.level n) ≤
        ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖) ∧
    Tendsto (fun n : ℕ ↦ configSupNorm (((T.b : ℝ) ^ n)⁻¹ • H.1.level n))
      atTop (𝓝 ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖) := by
  intro H
  have hnormH : ‖H‖ = ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖ :=
    (T.lemma_3_1_canonicalRep H').1.2
  have hlev_eq : ∀ n : ℕ,
      configSupNorm (((T.b : ℝ) ^ n)⁻¹ • H.1.level n) = T.levelEnergyDensity H.1 n := fun n ↦ by
    rw [configSupNorm_smul, abs_inv, abs_of_pos (pow_pos T.b_cast_pos n)]
    change ((T.b : ℝ) ^ n)⁻¹ * configSupNorm (H.1.level n) =
      configSupNorm (H.1.level n) / (T.vol n : ℝ)
    rw [T.vol_cast_eq_pow_mul n, h0, Nat.cast_one, mul_one, div_eq_inv_mul]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [hlev_eq n, ← hnormH, T.norm_physicalSubspace_eq]
    exact T.levelEnergyDensity_le_energyDensityNorm H n
  · rw [funext hlev_eq, ← hnormH, T.norm_physicalSubspace_eq]
    exact T.tendsto_levelEnergyDensity H

/-- Volume-normalized version of `configSupNorm_rescaled_canonicalRep_of_vol_zero_eq_one` valid for
arbitrary base volume `|Λ_0| ≥ 1`: choosing `H = canonicalRep H'` from `Lemma 3.1` ensures
`‖|Λ_n|⁻¹ H_n‖_∞ ≤ ‖[H']‖` for all `n` and `lim_{n → ∞} ‖|Λ_n|⁻¹ H_n‖_∞ = ‖[H']‖`. -/
theorem configSupNorm_vol_rescaled_canonicalRep (H' : T.PhysicalSubspace) :
    let H := T.canonicalRep H'
    (∀ n : ℕ,
      configSupNorm ((T.vol n : ℝ)⁻¹ • H.1.level n) ≤
        ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖) ∧
    Tendsto (fun n : ℕ ↦ configSupNorm ((T.vol n : ℝ)⁻¹ • H.1.level n))
      atTop (𝓝 ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖) := by
  intro H
  have hnormH : ‖H‖ = ‖(Submodule.Quotient.mk H' : T.QuotientVPhys)‖ :=
    (T.lemma_3_1_canonicalRep H').1.2
  have hlev_eq : ∀ n : ℕ,
      configSupNorm ((T.vol n : ℝ)⁻¹ • H.1.level n) = T.levelEnergyDensity H.1 n := fun n ↦ by
    rw [configSupNorm_smul, abs_inv, abs_of_pos (T.vol_cast_pos n), T.levelEnergyDensity_def,
      div_eq_inv_mul]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [hlev_eq n, ← hnormH, T.norm_physicalSubspace_eq]
    exact T.levelEnergyDensity_le_energyDensityNorm H n
  · rw [funext hlev_eq, ← hnormH, T.norm_physicalSubspace_eq]
    exact T.tendsto_levelEnergyDensity H

/-- At infinite temperature (`H = 0`), `R(0)` is the constant entropy energy density
`-(b - 1) ln 2` (`Section 3`, consequence of `Lemma 3.3`). -/
theorem limitRGT_zero :
    T.limitRGT 0 = T.constDensitySub (-(((T.b : ℝ) - 1) * Real.log 2)) := by
  set c : ℝ := -(((T.b : ℝ) - 1) * Real.log 2)
  apply Subtype.ext; ext m σ
  have hseq : T.rgtApproxSeq (0 : T.PhysicalSubspace).1 m =
      fun _ ↦ (T.constDensity c).level m := by
    ext d τ
    have hlev : T.levelRGT (m + d) ((0 : T.PhysicalSubspace).1.level (m + d + 1)) =
        (T.constDensity c).level (m + d) := by
      ext u
      rw [T.levelRGT_apply, finiteRGT_apply]
      change -Real.log (∑ s : SpinConfig (T.VAt (m + d + 1)),
          finiteVolumeKernel T.rule (T.block (m + d)) u s * Real.exp (-(0 : ℝ))) =
        (T.vol (m + d) : ℝ) * c
      simp only [neg_zero, Real.exp_zero, mul_one]
      rw [T.lemma_3_3 (m + d) u, Real.log_pow]
      have hvol_le : T.vol (m + d) ≤ T.vol (m + d + 1) :=
        (T.vol_succ (m + d)).symm ▸ Nat.le_mul_of_pos_left _ T.b_pos
      rw [Nat.cast_sub hvol_le, T.vol_succ (m + d), Nat.cast_mul]
      dsimp [c]
      ring
    rw [T.rgtApproxSeq_def, hlev, (T.constDensity c).proj_compat]
  have ht := T.tendsto_rgtApproxSeq_limitRGT 0 m
  rw [hseq] at ht
  exact congrFun (tendsto_nhds_unique ht tendsto_const_nhds) σ

/-- The infinite-temperature coset `[0] ∈ 𝒱̂ = 𝒱_phys / ℝ` is a fixed point of `R : 𝒱̂ → 𝒱̂`
(`Section 1` line 122 & `Section 3`). -/
@[simp]
theorem quotientLimitRGT_zero : T.quotientLimitRGT 0 = 0 := by
  change T.quotientLimitRGT (Submodule.Quotient.mk 0) = 0
  rw [T.quotientLimitRGT_mk, T.limitRGT_zero, Submodule.Quotient.mk_eq_zero]
  exact ⟨_, rfl⟩

end CoveringRGTTower

end Papers.arxiv_2609_18356
