module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_31363.DroFoundations

/-!
# Particle Ascent, One-Dimensional Monotonicity, and Assignment-Stationarity

Formalization of Section 4 (Particle Ascent dynamics, Proposition `prop:pa_monotonicity`,
Definition `def:assignment_stationary`, and Lemma `lem:assign_stat_implies_cm`) and the
corresponding proofs in Appendix B of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, and `PaperLib` under
standard Lean axioms. (Example `ex:counterexample` is formalized in
`Papers/arxiv_2609_31363/ParticleCounterexample.lean`.)

## Main declarations and source correspondence

- Section 4 (`Particle Ascent`): `paVectorField`, `paVectorField_def`, `paVectorField_apply`,
  `norm_paVectorField_sub_le`, `existsUnique_pa_isGlobalODESolutionIci`, `continuousPA`,
  `continuousPA_isGlobalODESolutionIci`, `continuousPA_apply_zero`, `continuousPA_unique`,
  `discretePA`, `discretePA_zero`, `discretePA_succ`.
- `\label{prop:pa_monotonicity}`: `monotone_iff_isCyclicallyMonotoneMap_real`,
  `continuousPA_monotone_real`, `continuousPA_isCyclicallyMonotoneMap_real`,
  `discretePA_monotone_real`, `discretePA_isCyclicallyMonotoneMap_real`,
  `continuousPA_isCyclicallyMonotoneMap_fin1`, `discretePA_isCyclicallyMonotoneMap_fin1`.
- `\label{def:assignment_stationary}` & `\label{lem:assign_stat_implies_cm}`:
  `IsAssignmentStationary`, `isAssignmentStationary_def`, `isAssignmentStationary_iff`,
  `IsAssignmentStationary.isCyclicallyMonotoneOn`,
  `IsAssignmentStationary.mongeGap_empirical_eq_zero`,
  `id_isCyclicallyMonotoneOn_not_isAssignmentStationary`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_31363

/-! ### 1. Continuous-Time and Discrete-Time Particle Ascent -/

section ParticleAscentDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Particle Ascent (PA) vector field `z ↦ g_z z - (2 * lam) • (z - zhat)` at anchor `zhat`. -/
def paVectorField (g_z : E → E) (lam : ℝ) (zhat : E) (_ : ℝ) (z : E) : E :=
  g_z z - (2 * lam) • (z - zhat)

/-- Definitional formula for `paVectorField`. -/
theorem paVectorField_def (g_z : E → E) (lam : ℝ) (zhat : E) :
    paVectorField g_z lam zhat = fun _ z ↦ g_z z - (2 * lam) • (z - zhat) := rfl

/-- Pointwise evaluation of `paVectorField`. -/
@[simp]
theorem paVectorField_apply (g_z : E → E) (lam : ℝ) (zhat : E) (t : ℝ) (z : E) :
    paVectorField g_z lam zhat t z = g_z z - (2 * lam) • (z - zhat) := rfl

/-- Spatial Lipschitz bound `(L_zz + 2 * |lam|)` for `paVectorField` when `g_z` is
`L_zz`-Lipschitz. -/
theorem norm_paVectorField_sub_le {g_z : E → E} {L_zz : ℝ≥0} (hg : LipschitzWith L_zz g_z)
    (lam : ℝ) (zhat : E) (t : ℝ) (u v : E) :
    ‖paVectorField g_z lam zhat t u - paVectorField g_z lam zhat t v‖ ≤
      ((L_zz : ℝ) + 2 * |lam|) * ‖u - v‖ := by
  have hdiff : paVectorField g_z lam zhat t u - paVectorField g_z lam zhat t v =
      (g_z u - g_z v) - (2 * lam) • (u - v) := by
    simp only [paVectorField_apply, smul_sub]; abel
  have hg_uv : ‖g_z u - g_z v‖ ≤ (L_zz : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul u v
  have hsmul : ‖(2 * lam) • (u - v)‖ = 2 * |lam| * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  rw [hdiff]
  calc ‖(g_z u - g_z v) - (2 * lam) • (u - v)‖
      ≤ ‖g_z u - g_z v‖ + ‖(2 * lam) • (u - v)‖ := norm_sub_le _ _
    _ ≤ (L_zz : ℝ) * ‖u - v‖ + 2 * |lam| * ‖u - v‖ := add_le_add hg_uv hsmul.le
    _ = ((L_zz : ℝ) + 2 * |lam|) * ‖u - v‖ := by ring

/-- Global existence and uniqueness of the continuous-time PA trajectory on `[0, ∞)`. -/
theorem existsUnique_pa_isGlobalODESolutionIci [CompleteSpace E] {g_z : E → E} {L_zz : ℝ≥0}
    (hg : LipschitzWith L_zz g_z) (lam : ℝ) (zhat : E) :
    ∃ x : ℝ → E, ODE.IsGlobalODESolutionIci (paVectorField g_z lam zhat) zhat x ∧
      ∀ y : ℝ → E, ODE.IsGlobalODESolutionIci (paVectorField g_z lam zhat) zhat y →
        EqOn y x (Ici 0) :=
  ODE.existsUnique_isGlobalODESolutionIci (f := paVectorField g_z lam zhat)
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun t _ u v ↦ norm_paVectorField_sub_le hg lam zhat t u v) zhat

/-- Continuous-time PA map `T_pa(t, zhat)` defined by the global ODE solution from `zhat`. -/
def continuousPA (g_z : E → E) (lam : ℝ) (t : ℝ) (zhat : E) : E :=
  @dite E (∃ x : ℝ → E, ODE.IsGlobalODESolutionIci (paVectorField g_z lam zhat) zhat x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ zhat)

/-- Under a Lipschitz gradient `g_z`, `t ↦ continuousPA g_z lam t zhat` is a global ODE solution
on `[0, ∞)` initialized at `zhat`. -/
theorem continuousPA_isGlobalODESolutionIci [CompleteSpace E] {g_z : E → E} {L_zz : ℝ≥0}
    (hg : LipschitzWith L_zz g_z) (lam : ℝ) (zhat : E) :
    ODE.IsGlobalODESolutionIci (paVectorField g_z lam zhat) zhat
      (fun t ↦ continuousPA g_z lam t zhat) := by
  have hex : ∃ x : ℝ → E, ODE.IsGlobalODESolutionIci (paVectorField g_z lam zhat) zhat x :=
    (existsUnique_pa_isGlobalODESolutionIci hg lam zhat).imp fun _ hx ↦ hx.1
  have heq : (fun t ↦ continuousPA g_z lam t zhat) = Classical.choose hex := by
    ext t; simp only [continuousPA]; split_ifs; rfl
  rw [heq]; exact Classical.choose_spec hex

/-- At time `t = 0`, `continuousPA` equals the initial point `zhat`. -/
@[simp]
theorem continuousPA_apply_zero (g_z : E → E) (lam : ℝ) (zhat : E) :
    continuousPA g_z lam 0 zhat = zhat := by
  simp only [continuousPA]
  split_ifs with h
  · exact (Classical.choose_spec h).apply_zero
  · rfl

/-- Uniqueness of `continuousPA` among global ODE solutions on `[0, ∞)` starting at `zhat`. -/
theorem continuousPA_unique [CompleteSpace E] {g_z : E → E} {L_zz : ℝ≥0}
    (hg : LipschitzWith L_zz g_z) (lam : ℝ) (zhat : E) {y : ℝ → E}
    (hy : ODE.IsGlobalODESolutionIci (paVectorField g_z lam zhat) zhat y) :
    EqOn y (fun t ↦ continuousPA g_z lam t zhat) (Ici 0) :=
  ODE.eqOn_of_isGlobalODESolutionIci continuousOn_const
    (fun t _ u v ↦ norm_paVectorField_sub_le hg lam zhat t u v) hy
    (continuousPA_isGlobalODESolutionIci hg lam zhat)

/-- Discrete-time PA map `T_pa(t, zhat)` defined by `t` gradient-ascent steps of size `η`. -/
def discretePA (g_z : E → E) (lam η : ℝ) : ℕ → E → E
  | 0, zhat => zhat
  | t + 1, zhat =>
    let z := discretePA g_z lam η t zhat
    z + η • (g_z z - (2 * lam) • (z - zhat))

/-- Base step of `discretePA`: at `t = 0`, `discretePA` is the identity. -/
@[simp]
theorem discretePA_zero (g_z : E → E) (lam η : ℝ) (zhat : E) :
    discretePA g_z lam η 0 zhat = zhat := rfl

/-- Recursive step of `discretePA`. -/
@[simp]
theorem discretePA_succ (g_z : E → E) (lam η : ℝ) (t : ℕ) (zhat : E) :
    discretePA g_z lam η (t + 1) zhat =
      discretePA g_z lam η t zhat +
        η • (g_z (discretePA g_z lam η t zhat) -
          (2 * lam) • (discretePA g_z lam η t zhat - zhat)) := rfl

attribute [irreducible] discretePA

end ParticleAscentDynamics

/-! ### 2. One-Dimensional Monotonicity of Particle Ascent -/

section Monotonicity1D

private lemma monotone_sum_perm_le {T : ℝ → ℝ} (hT : Monotone T) :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ (x : ι → ℝ) (σ : Equiv.Perm ι), ∑ i : ι, (T (x (σ i)) - T (x i)) * x i ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro ι _ hcard x σ
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp
  | succ n ih =>
    intro ι _ hcard x σ
    classical
    have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ x hne
    let a : ι := σ⁻¹ m
    let b : ι := σ m
    let τ : Equiv.Perm ι := σ * Equiv.swap a m
    have hτ_m : τ m = m := by simp [τ, a]
    have hτ_le : ∑ i : ι, (T (x (σ i)) - T (x i)) * x i ≤
        ∑ i : ι, (T (x (τ i)) - T (x i)) * x i := by
      by_cases hsm : σ m = m
      · have ha : a = m := σ.injective (by simp [a, hsm])
        have hτ_eq : τ = σ := by simp [τ, ha]; rfl
        rw [hτ_eq]
      · have ha_ne : a ≠ m := fun h ↦ hsm (by calc σ m = σ a := by rw [h]
          _ = m := by simp [a])
        have hdiff : (∑ i : ι, (T (x (σ i)) - T (x i)) * x i) -
            (∑ i : ι, (T (x (τ i)) - T (x i)) * x i) =
            -(T (x m) - T (x b)) * (x m - x a) := by
          rw [← Finset.sum_sub_distrib]
          have hzero : ∀ i : ι, i ∉ ({a, m} : Finset ι) →
              ((T (x (σ i)) - T (x i)) * x i - (T (x (τ i)) - T (x i)) * x i) = 0 := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            have hτi : τ i = σ i := by simp [τ, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
            rw [hτi, sub_self]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, m} : Finset ι))
            (fun i _ hi ↦ hzero i hi), Finset.sum_pair ha_ne]
          have hσa : σ a = m := by simp [a]
          have hτa : τ a = b := by simp [τ, b]
          rw [hσa, hτa, hτ_m]
          change (T (x m) - T (x a)) * x a - (T (x b) - T (x a)) * x a +
            ((T (x b) - T (x m)) * x m - (T (x m) - T (x m)) * x m) = _
          ring
        have hTx : T (x b) ≤ T (x m) := hT (hm_max b (Finset.mem_univ b))
        have hxm : x a ≤ x m := hm_max a (Finset.mem_univ a)
        nlinarith
    let ι' := { i : ι // i ≠ m }
    have hcard' : Fintype.card ι' = n := by
      simp [ι', Fintype.card_subtype_compl, hcard]
    let τ' : Equiv.Perm ι' := Equiv.Perm.subtypePerm τ fun i ↦
      not_congr ⟨fun hi ↦ τ.injective (hi.trans hτ_m.symm), fun hi ↦ hi ▸ hτ_m⟩
    have hsplit : ∑ i : ι, (T (x (τ i)) - T (x i)) * x i =
        ∑ j : ι', (T ((x ∘ Subtype.val) (τ' j)) - T ((x ∘ Subtype.val) j)) *
          (x ∘ Subtype.val) j := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ (T (x (τ i)) - T (x i)) * x i) (Finset.mem_univ m)]
      have hm0 : (T (x (τ m)) - T (x m)) * x m = 0 := by rw [hτ_m, sub_self, zero_mul]
      rw [hm0, zero_add]
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    exact hτ_le.trans (hsplit ▸ ih hcard' (x ∘ Subtype.val) τ')

/-- On `ℝ`, a map `T : ℝ → ℝ` is monotone iff it is cyclically monotone. -/
theorem monotone_iff_isCyclicallyMonotoneMap_real {T : ℝ → ℝ} :
    Monotone T ↔ IsCyclicallyMonotoneMap T := by
  rw [isCyclicallyMonotoneMap_iff_inner]
  refine ⟨fun hT k zhat σ ↦ ?_, fun hcm x y hxy ↦ ?_⟩
  · simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      monotone_sum_perm_le hT k (Fintype.card_fin k) zhat σ
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have h2 := hcm 2 ![x, y] (Equiv.swap 0 1)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Equiv.swap_apply_left, Equiv.swap_apply_right, RCLike.inner_apply, conj_trivial] at h2
      nlinarith

/-- Continuous-time PA monotonicity in 1D: for `0 < lam`,
`LipschitzWith L_zz g_z`, and `0 ≤ t`, `continuousPA g_z lam t : ℝ → ℝ` is monotone. -/
theorem continuousPA_monotone_real {g_z : ℝ → ℝ} {L_zz : ℝ≥0} (hg : LipschitzWith L_zz g_z)
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (continuousPA g_z lam t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · intro a b hab; simp only [continuousPA_apply_zero, hab]
  · intro z₁ z₂ hz
    rcases eq_or_lt_of_le hz with rfl | hz_lt
    · exact le_rfl
    · by_contra hnot
      push Not at hnot
      let x₁ : ℝ → ℝ := fun s ↦ continuousPA g_z lam s z₁
      let x₂ : ℝ → ℝ := fun s ↦ continuousPA g_z lam s z₂
      have hx₁ := continuousPA_isGlobalODESolutionIci hg lam z₁
      have hx₂ := continuousPA_isGlobalODESolutionIci hg lam z₂
      let δ : ℝ → ℝ := fun s ↦ x₂ s - x₁ s
      have hδ_cont : ContinuousOn δ (Icc 0 t) :=
        (hx₂.continuousOn_Icc t).sub (hx₁.continuousOn_Icc t)
      let S : Set ℝ := { s ∈ Icc 0 t | δ s ≤ 0 }
      have hS_ne : S.Nonempty := ⟨t, ⟨⟨ht, le_rfl⟩, (sub_neg.mpr hnot).le⟩⟩
      have hS_closed : IsClosed S :=
        hδ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let tstar : ℝ := sInf S
      have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ hs ↦ hs.1.1⟩
      have htstar_pos : 0 < tstar := by
        refine lt_of_le_of_ne htstar_mem.1.1 (Ne.symm fun h0 ↦ ?_)
        have hδ0 : δ 0 = z₂ - z₁ := by simp [δ, x₁, x₂]
        have hle := htstar_mem.2
        rw [h0, hδ0] at hle
        linarith
      have hδ_pos_lt : ∀ s ∈ Ico 0 tstar, 0 < δ s := by
        intro s hs
        by_contra hle; push Not at hle
        exact (notMem_of_lt_csInf hs.2 ⟨0, fun _ hq ↦ hq.1.1⟩)
          ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hle⟩
      have hmem : Ico 0 tstar ∈ 𝓝[<] tstar := Ico_mem_nhdsLT htstar_pos
      have hle_filt : 𝓝[<] tstar ≤ 𝓝[Icc 0 t] tstar :=
        nhdsWithin_le_iff.mpr
          (mem_of_superset hmem fun _ hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩)
      have hlt_tend : Tendsto δ (𝓝[<] tstar) (𝓝 (δ tstar)) :=
        (hδ_cont tstar htstar_mem.1).mono_left hle_filt
      have hδ_nonneg : 0 ≤ δ tstar :=
        ge_of_tendsto hlt_tend
          (mem_of_superset hmem fun s hs ↦ (hδ_pos_lt s hs).le)
      have hδ_zero : δ tstar = 0 := le_antisymm htstar_mem.2 hδ_nonneg
      have hderiv : HasDerivAt δ (2 * lam * (z₂ - z₁)) tstar := by
        have hx_eq : continuousPA g_z lam tstar z₂ = continuousPA g_z lam tstar z₁ :=
          sub_eq_zero.mp hδ_zero
        refine ((hx₂.hasDerivAt htstar_pos).sub (hx₁.hasDerivAt htstar_pos)).congr_deriv ?_
        simp only [paVectorField_apply, smul_eq_mul, hx_eq]; ring
      have hslope_tend : Tendsto (slope δ tstar) (𝓝[<] tstar) (𝓝 (2 * lam * (z₂ - z₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono tstar fun _ h ↦ ne_of_lt h)
      have hslope_le : ∀ᶠ s in 𝓝[<] tstar, slope δ tstar s ≤ 0 :=
        mem_of_superset hmem fun s hs ↦ by
          change slope δ tstar s ≤ 0
          rw [slope_def_field, div_nonpos_iff]
          exact Or.inl ⟨by linarith [hδ_pos_lt s hs, hδ_zero], by linarith [hs.2]⟩
      have hle0 : 2 * lam * (z₂ - z₁) ≤ 0 := le_of_tendsto hslope_tend hslope_le
      linarith [mul_pos (mul_pos two_pos hlam) (sub_pos.mpr hz_lt)]

/-- Continuous-time PA cyclical monotonicity on `ℝ`. -/
theorem continuousPA_isCyclicallyMonotoneMap_real {g_z : ℝ → ℝ} {L_zz : ℝ≥0}
    (hg : LipschitzWith L_zz g_z) {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    IsCyclicallyMonotoneMap (continuousPA g_z lam t) :=
  monotone_iff_isCyclicallyMonotoneMap_real.mp (continuousPA_monotone_real hg hlam ht)

/-- Discrete-time PA monotonicity in 1D: for `0 < lam`,
`0 ≤ η ≤ (L_zz + 2 * lam)⁻¹`, and `LipschitzWith L_zz g_z`, `discretePA g_z lam η t : ℝ → ℝ`
is monotone for all `t : ℕ`. -/
theorem discretePA_monotone_real {g_z : ℝ → ℝ} {L_zz : ℝ≥0} (hg : LipschitzWith L_zz g_z)
    {lam η : ℝ} (hlam : 0 < lam) (hη0 : 0 ≤ η) (hη : η ≤ ((L_zz : ℝ) + 2 * lam)⁻¹)
    (t : ℕ) : Monotone (discretePA g_z lam η t) := by
  induction t with
  | zero => intro a b hab; simpa using hab
  | succ t ih =>
    intro z₁ z₂ hz
    let y₁ := discretePA g_z lam η t z₁
    let y₂ := discretePA g_z lam η t z₂
    have hy : y₁ ≤ y₂ := ih hz
    have hlip : -(L_zz : ℝ) * (y₂ - y₁) ≤ g_z y₂ - g_z y₁ := by
      have hd := hg.dist_le_mul y₂ y₁
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hd
      linarith [(abs_le.mp hd).1]
    have hη_mul : η * ((L_zz : ℝ) + 2 * lam) ≤ 1 := by
      calc η * ((L_zz : ℝ) + 2 * lam)
          ≤ ((L_zz : ℝ) + 2 * lam)⁻¹ * ((L_zz : ℝ) + 2 * lam) :=
            mul_le_mul_of_nonneg_right hη (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hdiff : discretePA g_z lam η (t + 1) z₂ - discretePA g_z lam η (t + 1) z₁ =
        (1 - 2 * lam * η) * (y₂ - y₁) + η * (g_z y₂ - g_z y₁) + 2 * lam * η * (z₂ - z₁) := by
      simp only [discretePA_succ, smul_eq_mul]; ring
    have hbound : (1 - η * ((L_zz : ℝ) + 2 * lam)) * (y₂ - y₁) + 2 * lam * η * (z₂ - z₁) ≤
        discretePA g_z lam η (t + 1) z₂ - discretePA g_z lam η (t + 1) z₁ := by
      rw [hdiff]
      nlinarith [mul_le_mul_of_nonneg_left hlip hη0]
    have h1 : 0 ≤ (1 - η * ((L_zz : ℝ) + 2 * lam)) * (y₂ - y₁) :=
      mul_nonneg (sub_nonneg.mpr hη_mul) (sub_nonneg.mpr hy)
    have h2 : 0 ≤ 2 * lam * η * (z₂ - z₁) :=
      mul_nonneg (mul_nonneg (by positivity) hη0) (sub_nonneg.mpr hz)
    linarith

/-- Discrete-time PA cyclical monotonicity on `ℝ`. -/
theorem discretePA_isCyclicallyMonotoneMap_real {g_z : ℝ → ℝ} {L_zz : ℝ≥0}
    (hg : LipschitzWith L_zz g_z) {lam η : ℝ} (hlam : 0 < lam) (hη0 : 0 ≤ η)
    (hη : η ≤ ((L_zz : ℝ) + 2 * lam)⁻¹) (t : ℕ) :
    IsCyclicallyMonotoneMap (discretePA g_z lam η t) :=
  monotone_iff_isCyclicallyMonotoneMap_real.mp (discretePA_monotone_real hg hlam hη0 hη t)

private def realEquivFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ ↦ x)
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    rfl

private lemma lipschitzWith_conj_realEquivFin1 {g_z : EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1)} {L_zz : ℝ≥0} (hg : LipschitzWith L_zz g_z) :
    LipschitzWith L_zz (fun x : ℝ ↦ realEquivFin1.symm (g_z (realEquivFin1 x))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [realEquivFin1.symm.dist_map]
  simpa only [realEquivFin1.dist_map] using hg.dist_le_mul (realEquivFin1 x) (realEquivFin1 y)

/-- Continuous-time PA cyclical monotonicity on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuousPA_isCyclicallyMonotoneMap_fin1
    {g_z : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {L_zz : ℝ≥0}
    (hg : LipschitzWith L_zz g_z) {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    IsCyclicallyMonotoneMap (continuousPA g_z lam t) := by
  let g₁ : ℝ → ℝ := fun x ↦ realEquivFin1.symm (g_z (realEquivFin1 x))
  have hg₁ := lipschitzWith_conj_realEquivFin1 hg
  have hconj : ∀ (s : ℝ) (_ : 0 ≤ s) (zhat : EuclideanSpace ℝ (Fin 1)),
      continuousPA g_z lam s zhat =
        realEquivFin1 (continuousPA g₁ lam s (realEquivFin1.symm zhat)) := by
    intro s hs zhat
    let x₀ : ℝ := realEquivFin1.symm zhat
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ realEquivFin1 (continuousPA g₁ lam τ x₀)
    have hx₁ := continuousPA_isGlobalODESolutionIci hg₁ lam x₀
    have hy_sol : ODE.IsGlobalODESolutionIci (paVectorField g_z lam zhat) zhat y := by
      refine ⟨realEquivFin1.continuous.comp_continuousOn hx₁.continuousOn, ?_, fun τ hτ ↦ ?_⟩
      · simp [y, x₀]
      · have hdrv := realEquivFin1.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt τ
          (hx₁.hasDerivWithinAt hτ)
        refine hdrv.congr_deriv ?_
        change realEquivFin1 (g₁ (continuousPA g₁ lam τ x₀) -
            (2 * lam) * (continuousPA g₁ lam τ x₀ - x₀)) =
          g_z (y τ) - (2 * lam) • (y τ - zhat)
        rw [map_sub, show (2 * lam) * (continuousPA g₁ lam τ x₀ - x₀) =
          (2 * lam) • (continuousPA g₁ lam τ x₀ - x₀) from rfl, map_smul, map_sub]
        simp only [g₁, y, x₀, realEquivFin1.apply_symm_apply]
    exact (continuousPA_unique hg lam zhat hy_sol hs).symm
  have hcm₁ := continuousPA_isCyclicallyMonotoneMap_real hg₁ hlam ht
  rw [isCyclicallyMonotoneMap_iff_inner] at hcm₁ ⊢
  intro k zhat σ
  have hfin := hcm₁ k (fun i ↦ realEquivFin1.symm (zhat i)) σ
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hfin
  rw [hconj t ht (zhat (σ i)), hconj t ht (zhat i), ← map_sub]
  nth_rw 2 [← realEquivFin1.apply_symm_apply (zhat i)]
  rw [realEquivFin1.inner_map_map]

/-- Discrete-time PA cyclical monotonicity on `EuclideanSpace ℝ (Fin 1)`. -/
theorem discretePA_isCyclicallyMonotoneMap_fin1
    {g_z : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {L_zz : ℝ≥0}
    (hg : LipschitzWith L_zz g_z) {lam η : ℝ} (hlam : 0 < lam) (hη0 : 0 ≤ η)
    (hη : η ≤ ((L_zz : ℝ) + 2 * lam)⁻¹) (t : ℕ) :
    IsCyclicallyMonotoneMap (discretePA g_z lam η t) := by
  let g₁ : ℝ → ℝ := fun x ↦ realEquivFin1.symm (g_z (realEquivFin1 x))
  have hg₁ := lipschitzWith_conj_realEquivFin1 hg
  have hconj : ∀ (n : ℕ) (zhat : EuclideanSpace ℝ (Fin 1)),
      discretePA g_z lam η n zhat =
        realEquivFin1 (discretePA g₁ lam η n (realEquivFin1.symm zhat)) := by
    intro n
    induction n with
    | zero => intro zhat; simp
    | succ n ih =>
      intro zhat
      rw [discretePA_succ, ih zhat, discretePA_succ, map_add, map_smul, map_sub, map_smul]
      simp [g₁]
  have hcm₁ := discretePA_isCyclicallyMonotoneMap_real hg₁ hlam hη0 hη t
  rw [isCyclicallyMonotoneMap_iff_inner] at hcm₁ ⊢
  intro k zhat σ
  have hfin := hcm₁ k (fun i ↦ realEquivFin1.symm (zhat i)) σ
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hfin
  rw [hconj t (zhat (σ i)), hconj t (zhat i), ← map_sub]
  nth_rw 2 [← realEquivFin1.apply_symm_apply (zhat i)]
  rw [realEquivFin1.inner_map_map]

end Monotonicity1D

/-! ### 3. Assignment-Stationarity -/

section AssignmentStationarity

/-- A map `T : E → E` is **assignment-stationary** on `{zhat i}` if no sample `zhat i` improves
its DRO dual objective by
switching to `T (zhat j)`. -/
def IsAssignmentStationary {E : Type*} [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    {N : ℕ} (zhat : Fin N → E) (T : E → E) : Prop :=
  ∀ i j : Fin N, droDualObjective f_loss lam (zhat i) (T (zhat j)) ≤
    droDualObjective f_loss lam (zhat i) (T (zhat i))

/-- Definitional equality for `IsAssignmentStationary`. -/
theorem isAssignmentStationary_def {E : Type*} [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    {N : ℕ} (zhat : Fin N → E) (T : E → E) :
    IsAssignmentStationary f_loss lam zhat T =
      (∀ i j : Fin N, droDualObjective f_loss lam (zhat i) (T (zhat j)) ≤
        droDualObjective f_loss lam (zhat i) (T (zhat i))) := rfl

/-- Characterization of `IsAssignmentStationary`. -/
@[simp, grind =]
theorem isAssignmentStationary_iff {E : Type*} [NormedAddCommGroup E] {f_loss : E → ℝ} {lam : ℝ}
    {N : ℕ} {zhat : Fin N → E} {T : E → E} :
    IsAssignmentStationary f_loss lam zhat T ↔
      ∀ i j : Fin N, droDualObjective f_loss lam (zhat i) (T (zhat j)) ≤
        droDualObjective f_loss lam (zhat i) (T (zhat i)) := Iff.rfl

/-- Lemma: an assignment-stationary map on `{zhat i}`
for `0 < lam` is cyclically monotone on `Set.range zhat`. -/
theorem IsAssignmentStationary.isCyclicallyMonotoneOn {E : Type*} [NormedAddCommGroup E]
    {f_loss : E → ℝ} {lam : ℝ} (hlam : 0 < lam) {N : ℕ} {zhat : Fin N → E} {T : E → E}
    (hT : IsAssignmentStationary f_loss lam zhat T) :
    IsCyclicallyMonotoneOn T (Set.range zhat) := by
  rw [isCyclicallyMonotoneOn_iff]
  intro k z' hz' σ
  choose idx hidx using hz'
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hT (idx a) (idx (σ a))
  simp_rw [hidx, droDualObjective_def, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [Equiv.sum_comp (σ : Fin k ≃ Fin k) fun b ↦ f_loss (T (z' b))] at hsum
  have hmul : lam * ∑ a : Fin k, ‖z' a - T (z' a)‖ ^ 2 ≤
      lam * ∑ a : Fin k, ‖z' a - T (z' (σ a))‖ ^ 2 := by
    have hr1 : ∑ a : Fin k, ‖z' a - T (z' a)‖ ^ 2 = ∑ a : Fin k, ‖T (z' a) - z' a‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
    have hr2 : ∑ a : Fin k, ‖z' a - T (z' (σ a))‖ ^ 2 =
        ∑ a : Fin k, ‖T (z' (σ a)) - z' a‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
    rw [hr1, hr2]; linarith
  exact le_of_mul_le_mul_left hmul hlam

/-- Corollary of `\label{lem:assign_stat_implies_cm}`: a measurable assignment-stationary map has
zero empirical Monge gap. -/
theorem IsAssignmentStationary.mongeGap_empirical_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} [NeZero N] {f_loss : E → ℝ} {lam : ℝ} (hlam : 0 < lam) {zhat : Fin N → E}
    {T : E → E} (hT_meas : Measurable T) (hT : IsAssignmentStationary f_loss lam zhat T) :
    mongeGap (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E) T = 0 :=
  (mongeGap_empirical_eq_zero_iff zhat hT_meas).2 (hT.isCyclicallyMonotoneOn hlam)

/-- Failure of the converse to `\label{lem:assign_stat_implies_cm}`: on `ℝ`, `T = id` is globally
cyclically monotone (and cyclically monotone on `{0, 1}`), yet fails to be assignment-stationary
for `f_loss z = z` and `lam = 1 / 4`. -/
theorem id_isCyclicallyMonotoneOn_not_isAssignmentStationary :
    let zhat : Fin 2 → ℝ := ![0, 1]
    IsCyclicallyMonotoneMap (id : ℝ → ℝ) ∧
      IsCyclicallyMonotoneOn (id : ℝ → ℝ) (Set.range zhat) ∧
      ¬ IsAssignmentStationary (id : ℝ → ℝ) (1 / 4) zhat id := by
  intro zhat
  have hcm : IsCyclicallyMonotoneMap (id : ℝ → ℝ) :=
    monotone_iff_isCyclicallyMonotoneMap_real.mp monotone_id
  refine ⟨hcm, hcm.mono (Set.subset_univ _), fun hstat ↦ ?_⟩
  have h01 := hstat 0 1
  simp only [droDualObjective_def, id_eq, zhat, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, sub_self, norm_zero, norm_one] at h01
  norm_num at h01

end AssignmentStationarity

end Papers.arxiv_2609_31363

end
