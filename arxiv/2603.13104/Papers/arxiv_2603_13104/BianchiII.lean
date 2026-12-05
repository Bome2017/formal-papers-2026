module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.Hierarchy
public import PaperLib.Analysis.ODE.TwoSidedLimit

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bianchi Type II and Locally Rotationally Symmetric Boundary Dynamics

Complete dynamical analysis of the Bianchi Type II invariant strata and the locally rotationally
symmetric (`LRS⁺` and `LRS⁻`) boundary strata in the dominant vacuum Bianchi hierarchy in Hořava
gravity (`main.tex`), proved under standard Lean axioms:

1. **General symmetry and limit-set helpers**: Euclidean coordinate convergence, equivariance of
   limits and ω-limit sets under continuous linear equivalences, global two-sided existence and
   uniqueness on invariant subsets of the unit closed ball, nonpositivity of exponential growth
   rates on decaying solutions, and `cycle5` permutation identities for Kasner arcs.
2. **Bianchi Type II dynamics**: compact hemisphere geometry of `BianchiII1Five` and `BianchiII5`,
   global two-sided existence and uniqueness, straight-line projection invariant, and forward/
   backward convergence of every complete solution to Kasner equilibria in
   `kasnerCircle5 \ kasnerArc_α v` and `kasnerArcInt_α v`.
3. **Locally rotationally symmetric boundary flow (`LRS⁺` and `LRS⁻`)**: exact exponential
   integration of `N' = -4(v ± 1/2) N` and complete forward/backward asymptotics across
   subcritical `v ∈ (0, 1/2)`, critical `v = 1/2`, and supercritical `v ∈ (1/2, 1)` regimes.

## Main declarations

* **Helpers**: `tendsto_euclidean_iff`, `tendsto_comp_equiv_iff`, `omegaLimitSet_comp_equiv`,
  `norm_le_one_of_sq_sum_le_one`, `hasDerivAt_comp_neg`, `hasDerivWithinAt_comp_neg`,
  `existsUnique_global_of_invariant_subset_closedBall`, `nonpos_limit_of_mul_tendsto_zero`,
  `omegaLimitSet_empty_of_abs_coord_tendsto_atTop`.
* **Bianchi Type II**: `BianchiII1Pos5`, `BianchiII1Five`, `sq_sum_eq_one_of_mem_bianchiII1Five`,
  `existsUnique_global_bianchiII5`, `tendsto_bianchiII1Five_atTop_and_atBot`,
  `tendsto_bianchiII5_atTop_and_atBot`.
* **Boundary `LRS^\pm` flow**: `lrsPlus5_coords_and_exp_of_isODE5On`, `lrsPlus5_asymptotics`,
  `lrsMinus5_coords_and_exp_of_isODE5On`, `eq_const_of_isODE5On_lrsMinus5_half`,
  `lrsMinus5_asymptotics_subcritical`, `lrsMinus5_asymptotics_supercritical`.

## Source correspondence

* `main.tex`: `\label{BII_N_1}`, `\label{Neqn}`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2603_13104

/-! ### 1. General Symmetry, Limit-Set, and Scalar Barrier Helpers -/

section Helpers

theorem tendsto_euclidean_iff {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {p : EuclideanSpace ℝ (Fin d)} :
    Tendsto f l (𝓝 p) ↔ ∀ i : Fin d, Tendsto (fun x ↦ f x i) l (𝓝 (p i)) := by
  refine ⟨fun h i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).tendsto p |>.comp h,
    fun h ↦ ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto p.ofLp).comp
      (tendsto_pi_nhds.mpr h)⟩

theorem tendsto_comp_equiv_iff {d : ℕ} {α : Type*} {l : Filter α}
    (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {f : α → ℝ} {p : EuclideanSpace ℝ (Fin d)} :
    Tendsto ((e ∘ γ) ∘ f) l (𝓝 (e p)) ↔ Tendsto (γ ∘ f) l (𝓝 p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.continuous.tendsto p |>.comp h⟩
  simpa [Function.comp_def, e.symm_apply_apply] using e.symm.continuous.tendsto (e p) |>.comp h

theorem omegaLimitSet_comp_equiv {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    ODE.omegaLimitSet (e ∘ γ) = e '' ODE.omegaLimitSet γ := by
  ext x; simp only [ODE.mem_omegaLimitSet_iff_exists_seq, mem_image]
  refine ⟨fun ⟨t, ht, hlim⟩ ↦ ⟨e.symm x, ⟨t, ht, ?_⟩, e.apply_symm_apply x⟩,
    fun ⟨y, ⟨t, ht, hlim⟩, hyx⟩ ↦ ⟨t, ht, hyx ▸ (e.continuous.tendsto y |>.comp hlim)⟩⟩
  simpa [Function.comp_def] using e.symm.continuous.tendsto x |>.comp hlim

theorem norm_le_one_of_sq_sum_le_one {y : EuclideanSpace ℝ (Fin 5)}
    (h : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 ≤ 1) :
    y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnsq : ‖y‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg y]

theorem hasDerivAt_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {w : E} {t : ℝ} (h : HasDerivAt γ w (-t)) :
    HasDerivAt (fun s ↦ γ (-s)) (-w) t := by
  simpa [Function.comp_def] using HasDerivAt.scomp t h (hasDerivAt_neg t)

theorem hasDerivWithinAt_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {w : E} {s s' : Set ℝ} {t : ℝ} (h : HasDerivWithinAt γ w s' (-t))
    (hmap : MapsTo Neg.neg s s') :
    HasDerivWithinAt (fun τ ↦ γ (-τ)) (-w) s t := by
  simpa [Function.comp_def] using
    HasDerivWithinAt.scomp t h (hasDerivAt_neg t).hasDerivWithinAt hmap

theorem existsUnique_global_of_invariant_subset_closedBall (v : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin 5))} (hcon : ∀ y ∈ S, constraint5 y = 0)
    (hball : S ⊆ Metric.closedBall 0 1)
    (hinv : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}, Convex ℝ I →
      ∀ {t₀ : ℝ}, t₀ ∈ I → IsSolution5On v γ I → γ t₀ ∈ S → ∀ t ∈ I, γ t ∈ S)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ S) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin 5), γ 0 = y₀ ∧ IsSolution5On v γ univ := by
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    isCompact_closedBall 0 1
  have hcd_pos : ContDiffOn ℝ 1 (bianchi5VF v) univ :=
    ((contDiff_bianchi5VF v).of_le le_top).contDiffOn
  have hcd_neg : ContDiffOn ℝ 1 (-bianchi5VF v) univ :=
    ((contDiff_bianchi5VF v).neg.of_le le_top).contDiffOn
  obtain ⟨γp, hγp0, hγpsol, hγpuniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hcd_pos (mem_univ y₀) hK
      (subset_univ _) fun T δ hT hδ0 hδ t ht ↦ hball (hinv (convex_Ico 0 T)
        (left_mem_Ico.mpr hT) (isSolution5On_of_isODE5On (convex_Ico 0 T)
          (left_mem_Ico.mpr hT) (fun s hs ↦ (hδ s hs).2.mono Ico_subset_Ici_self)
          (hδ0 ▸ hcon y₀ hy₀)) (hδ0 ▸ hy₀) t ht)
  obtain ⟨γm, hγm0, hγmsol, hγmuniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hcd_neg (mem_univ y₀) hK
      (subset_univ _) (fun T δ hT hδ0 hδ ↦ by
        let η : ℝ → EuclideanSpace ℝ (Fin 5) := fun τ ↦ δ (-τ)
        have hη_ode : IsODE5On v η (Ioc (-T) 0) := fun τ hτ ↦ by
          simpa [η, Pi.neg_apply] using hasDerivWithinAt_comp_neg
            (hδ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).2
            (fun s hs ↦ mem_Ici.mpr (by linarith [hs.2]))
        have hsol := isSolution5On_of_isODE5On (convex_Ioc (-T) 0) ⟨by linarith, le_rfl⟩
          hη_ode (by simp [η, hδ0, hcon y₀ hy₀])
        exact fun t ht ↦ by simpa [η] using hball (hinv (convex_Ioc (-T) 0)
          ⟨by linarith, le_rfl⟩ hsol (by simp [η, hδ0, hy₀]) (-t) ⟨by linarith [ht.2],
          by linarith [ht.1]⟩))
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ if 0 ≤ t then γp t else γm (-t)
  have hγ0 : γ 0 = y₀ := by simp [γ, hγp0]
  have hγ_pos : EqOn γ γp (Ici 0) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hγ_neg : EqOn γ (fun t ↦ γm (-t)) (Iic 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Iic.mp ht) with rfl | hlt
    · simp [γ, hγp0, hγm0]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  have h_ode : IsODE5On v γ univ := fun t _ ↦ by
    rw [hasDerivWithinAt_univ]
    rcases lt_trichotomy 0 t with hlt | rfl | hgt
    · exact ((((hγpsol t hlt.le).2.2.hasDerivWithinAt).congr hγ_pos (hγ_pos hlt.le)).hasDerivAt
        (Ici_mem_nhds hlt)).congr_deriv (by rw [hγ_pos hlt.le])
    · have hd1 : HasDerivWithinAt γ (bianchi5VF v y₀) (Ici 0) 0 :=
        (((hγpsol 0 le_rfl).2.2.hasDerivWithinAt).congr hγ_pos
          (hγ_pos (le_rfl : (0 : ℝ) ∈ Ici 0))).congr_deriv (by rw [hγp0])
      have hd2 : HasDerivWithinAt γ (bianchi5VF v y₀) (Iic 0) 0 :=
        ((hasDerivAt_comp_neg (t := 0) (by simpa using (hγmsol 0 le_rfl).2.2)).congr_deriv
          (by simp [hγm0])).hasDerivWithinAt.congr hγ_neg (by simp [γ, hγp0, hγm0])
      have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ :=
        ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ le_total 0 s⟩
      have hd := hd1.union hd2; rw [hunion, hasDerivWithinAt_univ, ← hγ0] at hd; exact hd
    · have hneg_ge : (0 : ℝ) ≤ -t := by linarith
      have hd_raw :
          HasDerivWithinAt (fun s ↦ γm (-s)) (bianchi5VF v (γm (-t))) (Iic 0) t := by
        simpa [Pi.neg_apply] using
          (hasDerivAt_comp_neg (hγmsol (-t) hneg_ge).2.2).hasDerivWithinAt
      exact ((hd_raw.congr hγ_neg (hγ_neg hgt.le)).hasDerivAt
        (Iic_mem_nhds hgt)).congr_deriv (by rw [hγ_neg hgt.le])
  refine ⟨γ, ⟨hγ0, isSolution5On_of_isODE5On convex_univ (mem_univ 0) h_ode
    (hγ0 ▸ hcon y₀ hy₀)⟩, fun η ⟨hη0, hηsol⟩ ↦ funext fun t ↦ ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · rw [hγ_pos ht]
    exact hγpuniq η hη0
      (fun s _ ↦ ⟨mem_univ _, (hηsol s trivial).1.mono (subset_univ _)⟩) ht
  · let η_rev : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ η (-s)
    have heq := hγmuniq η_rev (by simp [η_rev, hη0]) fun s _ ↦ ⟨mem_univ _, by
      have hd := (hηsol (-s) trivial).1; rw [hasDerivWithinAt_univ] at hd
      exact (hasDerivAt_comp_neg hd).hasDerivWithinAt⟩
    have h1 := heq (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ -t))
    simp only [η_rev, neg_neg] at h1; rw [hγ_neg ht.le, h1]

theorem nonpos_limit_of_mul_tendsto_zero {c u : ℝ → ℝ} {c_inf : ℝ}
    (hc : Continuous c) (hu : ∀ t : ℝ, HasDerivAt u (c t * u t) t)
    (hu0 : u 0 ≠ 0) (hcl : Tendsto c atTop (𝓝 c_inf))
    (hul : Tendsto u atTop (𝓝 0)) : c_inf ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hcl.eventually (Ioi_mem_nhds (half_lt_self hpos)))
  let T : ℝ := max 0 T₁
  have hT0 : (0 : ℝ) ≤ T := le_max_left _ _
  have huT_ne := ne_zero_of_hasDerivWithinAt_mul (convex_Ici 0) (mem_Ici.mpr le_rfl)
    hc.continuousOn (fun t _ ↦ (hu t).hasDerivWithinAt) hu0 T hT0
  have hexp : ∀ t ≥ T, |u T| ≤ |u t| := fun t ht ↦ by
    have hform := eq_mul_exp_of_hasDerivWithinAt (convex_Ici T) (mem_Ici.mpr le_rfl)
      hc.continuousOn (fun s _ ↦ (hu s).hasDerivWithinAt) t ht
    have hint_nn : 0 ≤ ∫ τ in T..t, c τ := intervalIntegral.integral_nonneg ht fun τ hτ ↦
      (half_pos hpos).le.trans (mem_Ioi.mp (hT₁ τ ((le_max_right 0 T₁).trans hτ.1))).le
    rw [hform, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_pos.mpr huT_ne, Real.one_le_exp hint_nn]
  have habs_lim : Tendsto (fun t ↦ |u t|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_abs.tendsto 0 |>.comp hul
  have hle : |u T| ≤ 0 := ge_of_tendsto habs_lim (eventually_atTop.mpr ⟨T, hexp⟩)
  linarith [abs_pos.mpr huT_ne]

theorem mem_kasnerArc1_cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerArc1 v ↔ y ∈ kasnerArc2 v := by
  simp only [mem_kasnerArc1_iff, mem_kasnerArc2_iff, mem_kasnerCircle5_cycle5_iff,
    cycle5_apply, Matrix.cons_val]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem mem_kasnerArc1_cycle5_symm_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerArc1 v ↔ y ∈ kasnerArc3 v := by
  simp only [mem_kasnerArc1_iff, mem_kasnerArc3_iff, mem_kasnerCircle5_cycle5_symm_iff,
    cycle5_symm_apply, Matrix.cons_val]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem mem_kasnerArc2_cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerArc2 v ↔ y ∈ kasnerArc3 v := by
  rw [← mem_kasnerArc1_cycle5_iff, ← mem_kasnerArc1_cycle5_symm_iff]
  have hc : cycle5 (cycle5 y) = cycle5.symm y :=
    cycle5.injective (by rw [cycle5.apply_symm_apply, cycle5_cycle5_cycle5])
  rw [hc]

theorem mem_kasnerArc3_cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerArc3 v ↔ y ∈ kasnerArc1 v := by
  rw [← mem_kasnerArc1_cycle5_symm_iff, cycle5.symm_apply_apply]

theorem mem_kasnerArc2_cycle5_symm_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerArc2 v ↔ y ∈ kasnerArc1 v := by
  rw [← mem_kasnerArc1_cycle5_iff, cycle5.apply_symm_apply]

theorem mem_kasnerArc3_cycle5_symm_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerArc3 v ↔ y ∈ kasnerArc2 v := by
  conv_rhs => rw [← cycle5.apply_symm_apply y, mem_kasnerArc2_cycle5_iff]

theorem mem_kasnerArcInt1_cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerArcInt1 v ↔ y ∈ kasnerArcInt2 v := by
  simp only [mem_kasnerArcInt1_iff, mem_kasnerArcInt2_iff, mem_kasnerCircle5_cycle5_iff,
    cycle5_apply, Matrix.cons_val]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem mem_kasnerArcInt1_cycle5_symm_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerArcInt1 v ↔ y ∈ kasnerArcInt3 v := by
  simp only [mem_kasnerArcInt1_iff, mem_kasnerArcInt3_iff, mem_kasnerCircle5_cycle5_symm_iff,
    cycle5_symm_apply, Matrix.cons_val]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem mem_kasnerArcInt2_cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerArcInt2 v ↔ y ∈ kasnerArcInt3 v := by
  rw [← mem_kasnerArcInt1_cycle5_iff, ← mem_kasnerArcInt1_cycle5_symm_iff]
  have hc : cycle5 (cycle5 y) = cycle5.symm y :=
    cycle5.injective (by rw [cycle5.apply_symm_apply, cycle5_cycle5_cycle5])
  rw [hc]

theorem mem_kasnerArcInt3_cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerArcInt3 v ↔ y ∈ kasnerArcInt1 v := by
  rw [← mem_kasnerArcInt1_cycle5_symm_iff, cycle5.symm_apply_apply]

theorem mem_kasnerArcInt2_cycle5_symm_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerArcInt2 v ↔ y ∈ kasnerArcInt1 v := by
  rw [← mem_kasnerArcInt1_cycle5_iff, cycle5.apply_symm_apply]

theorem mem_kasnerArcInt3_cycle5_symm_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerArcInt3 v ↔ y ∈ kasnerArcInt2 v := by
  conv_rhs => rw [← cycle5.apply_symm_apply y, mem_kasnerArcInt2_cycle5_iff]

end Helpers

/-! ### 2. Bianchi Type II Dynamics -/

section BianchiTypeII

/-- Positive Bianchi type `II₁` hemisphere `B_{N₁} = {N₁ > 0, N₂ = N₃ = 0, constraint5 = 0}`. -/
def BianchiII1Pos5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ 0 < y 2 ∧ y 3 = 0 ∧ y 4 = 0}
theorem bianchiII1Pos5_def :
    BianchiII1Pos5 = {y | constraint5 y = 0 ∧ 0 < y 2 ∧ y 3 = 0 ∧ y 4 = 0} := by rfl
@[simp, grind =] theorem mem_bianchiII1Pos5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiII1Pos5 ↔ constraint5 y = 0 ∧ 0 < y 2 ∧ y 3 = 0 ∧ y 4 = 0 := by rfl

/-- Two-hemisphere Bianchi type `II₁` set `{N₁ ≠ 0, N₂ = N₃ = 0, constraint5 = 0}`. -/
def BianchiII1Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 ≠ 0 ∧ y 3 = 0 ∧ y 4 = 0}
theorem bianchiII1Five_def :
    BianchiII1Five = {y | constraint5 y = 0 ∧ y 2 ≠ 0 ∧ y 3 = 0 ∧ y 4 = 0} := by rfl
@[simp, grind =] theorem mem_bianchiII1Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiII1Five ↔ constraint5 y = 0 ∧ y 2 ≠ 0 ∧ y 3 = 0 ∧ y 4 = 0 := by rfl

theorem bianchiII1Pos5_subset_bianchiII1Five : BianchiII1Pos5 ⊆ BianchiII1Five :=
  fun _ hy ↦ ⟨hy.1, hy.2.1.ne', hy.2.2.1, hy.2.2.2⟩
theorem bianchiII1Five_subset_bianchiII5 : BianchiII1Five ⊆ BianchiII5 :=
  fun _ hy ↦ ⟨hy.1, Or.inl hy.2⟩

/-- `D₃` cyclic decomposition of `BianchiIIPos5`. -/
theorem mem_bianchiIIPos5_iff_cycle5 {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiIIPos5 ↔
      y ∈ BianchiII1Pos5 ∨ cycle5 y ∈ BianchiII1Pos5 ∨ cycle5.symm y ∈ BianchiII1Pos5 := by
  simp only [mem_bianchiIIPos5_iff, mem_bianchiII1Pos5_iff, constraint5_cycle5,
    constraint5_cycle5_symm, cycle5_apply, cycle5_symm_apply, Matrix.cons_val]; tauto

/-- `D₃` cyclic decomposition of `BianchiII5`. -/
theorem mem_bianchiII5_iff_cycle5 {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiII5 ↔
      y ∈ BianchiII1Five ∨ cycle5 y ∈ BianchiII1Five ∨ cycle5.symm y ∈ BianchiII1Five := by
  simp only [mem_bianchiII5_iff, mem_bianchiII1Five_iff, constraint5_cycle5,
    constraint5_cycle5_symm, cycle5_apply, cycle5_symm_apply, Matrix.cons_val]; tauto

/-- Set-level `D₃` union characterization of `BianchiII5`. -/
theorem bianchiII5_eq_union_cycle5 :
    BianchiII5 =
      BianchiII1Five ∪ cycle5 ⁻¹' BianchiII1Five ∪ cycle5.symm ⁻¹' BianchiII1Five := by
  ext y; rw [mem_bianchiII5_iff_cycle5]; simp only [mem_union, mem_preimage, or_assoc]

/-- Every point of `BianchiII1Five` lies on the unit 2-sphere `Σ₊² + Σ₋² + N₁² = 1`. -/
theorem sq_sum_eq_one_of_mem_bianchiII1Five {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiII1Five) : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  rcases mem_bianchiII1Five_iff.mp hy with ⟨hcon, _, h3, h4⟩
  rw [constraint5_def, sigmaSq5_def, omegaK5_def, h3, h4] at hcon; linarith

/-- Flow invariance of `BianchiII1Five`. -/
theorem mem_bianchiII1Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiII1Five) : ∀ t ∈ I, γ t ∈ BianchiII1Five := fun t ht ↦
  ⟨(hγ t ht).2, n1_ne_zero_of_isODE5On hI ht₀ hγ.isODE5On hm.2.1 t ht,
    n2_eq_zero_of_isODE5On hI ht₀ hγ.isODE5On hm.2.2.1 t ht,
    n3_eq_zero_of_isODE5On hI ht₀ hγ.isODE5On hm.2.2.2 t ht⟩

/-- `BianchiII5` is contained in `Metric.closedBall 0 1`. -/
theorem bianchiII5_subset_closedBall :
    BianchiII5 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  intro y hy
  rcases mem_bianchiII5_iff.mp hy with ⟨hcon, ⟨_, h3, h4⟩ | ⟨h2, _, h4⟩ | ⟨h2, h3, _⟩⟩ <;>
    (refine norm_le_one_of_sq_sum_le_one ?_;
      rw [constraint5_def, sigmaSq5_def, omegaK5_def] at hcon; simp_all; linarith)

/-- Global two-sided existence and uniqueness on `BianchiII5`. -/
theorem existsUnique_global_bianchiII5 (v : ℝ) {y₀ : EuclideanSpace ℝ (Fin 5)}
    (hy₀ : y₀ ∈ BianchiII5) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin 5), γ 0 = y₀ ∧ IsSolution5On v γ univ :=
  existsUnique_global_of_invariant_subset_closedBall (S := BianchiII5) v (fun _ h ↦ h.1)
    bianchiII5_subset_closedBall (@mem_bianchiII5_of_isSolution5On v) hy₀

/-- Monotone `Σ₊` velocity formula on `BianchiII1Five`. -/
theorem bianchi5VF_apply_zero_of_mem_bianchiII1Five {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiII1Five) :
    bianchi5VF v y 0 = 4 * (1 - sigmaSq5 y) * (v * y 0 - 1) := by
  have hsq := sq_sum_eq_one_of_mem_bianchiII1Five hy
  rcases mem_bianchiII1Five_iff.mp hy with ⟨_, _, h3, h4⟩
  simp only [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, shearForcePlus5_def, h3, h4]
  linear_combination -4 * hsq

/-- Strict negativity of `Σ₊'` on `BianchiII1Five` for `v ∈ Ioo 0 1`. -/
theorem bianchi5VF_apply_zero_neg_of_mem_bianchiII1Five {v : ℝ} (hv : v ∈ Ioo 0 1)
    {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ BianchiII1Five) :
    bianchi5VF v y 0 < 0 := by
  rw [bianchi5VF_apply_zero_of_mem_bianchiII1Five hy]
  have hsq := sq_sum_eq_one_of_mem_bianchiII1Five hy
  have h1 : 0 < 1 - sigmaSq5 y := by rw [sigmaSq5_def]; linarith [sq_pos_of_ne_zero hy.2.1]
  have hy0_le : y 0 ≤ 1 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) h1) (by nlinarith [hv.1, hv.2])

private def bianchiII1Sphere5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 ∧ y 3 = 0 ∧ y 4 = 0}

private theorem isCompact_bianchiII1Sphere5 : IsCompact bianchiII1Sphere5 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    exact (isClosed_eq ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2))
        continuous_const).inter
      ((isClosed_eq (c 3) continuous_const).inter (isClosed_eq (c 4) continuous_const))
  · have hB : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
      Metric.isBounded_closedBall
    exact hB.subset fun y ⟨hsq, h3, h4⟩ ↦
      norm_le_one_of_sq_sum_le_one (by rw [h3, h4]; linarith)

private theorem bianchiII1_chord_invariant {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On v γ univ) (h0 : γ 0 ∈ BianchiII1Five) (t : ℝ) :
    (1 - v * γ 0 0) * γ t 1 = γ 0 1 * (1 - v * γ t 0) := by
  have hall := mem_bianchiII1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  have hc := continuousOn_euclidean_iff.mp fun s hs ↦ (hγ s hs).1.continuousWithinAt
  have hz := eq_zero_of_hasDerivWithinAt_mul convex_univ (mem_univ 0)
    (a := fun s ↦ 4 * v * (γ s 2) ^ 2)
    (u := fun s ↦ (1 - v * γ 0 0) * γ s 1 - γ 0 1 * (1 - v * γ s 0))
    (continuousOn_const.mul ((hc 2).pow 2)) (fun s _ ↦ by
      have hd := hasDerivWithinAt_euclidean_iff.mp (hγ s (mem_univ s)).1
      have hsq := sq_sum_eq_one_of_mem_bianchiII1Five (hall s (mem_univ s))
      rcases mem_bianchiII1Five_iff.mp (hall s (mem_univ s)) with ⟨_, _, h3, h4⟩
      refine (((hd 1).const_mul (1 - v * γ 0 0)).sub
        (((hasDerivWithinAt_const s univ (1 : ℝ)).sub ((hd 0).const_mul v)).const_mul
          (γ 0 1))).congr_deriv ?_
      have hsig : 1 - ((γ s 0) ^ 2 + (γ s 1) ^ 2) = (γ s 2) ^ 2 := by linarith
      simp only [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, hsig, shearForcePlus5_def,
        shearForceMinus5_def, h3, h4]; ring)
    (by simp; ring) t (mem_univ t)
  linarith

private theorem bianchiII1_ray_tendsto {v : ℝ} (hv : v ∈ Ioo 0 1) {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) {η : ℝ → EuclideanSpace ℝ (Fin 5)}
    {vf : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)} (hvf : Continuous vf)
    (hη : ∀ t ≥ (0 : ℝ), η t ∈ bianchiII1Sphere5 ∧ HasDerivWithinAt η (vf (η t)) (Ici 0) t)
    (hline : ∀ t : ℝ, a₀ * η t 1 = b₀ * (1 - v * η t 0))
    {V : EuclideanSpace ℝ (Fin 5) → ℝ} (hV : Continuous V)
    (hV_inj : ∀ x y, V x = V y → x 0 = y 0)
    {vd : ℝ → ℝ} (hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ η) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ (0 : ℝ), vd t ≤ -(4 * (η t 2) ^ 2 * (1 - v * η t 0))) :
    ∃ p ∈ kasnerCircle5, a₀ * p 1 = b₀ * (1 - v * p 0) ∧ Tendsto η atTop (𝓝 p) := by
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ 4 * y 2 ^ 2 * (1 - v * y 0)
  have hW_nn : ∀ y ∈ bianchiII1Sphere5, 0 ≤ W y := fun y hy ↦ by
    have hy0_le : y 0 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1), sq_nonneg (y 2)]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by nlinarith [hv.1, hv.2])
  obtain ⟨hω_sub, _, _, hω_V⟩ := ODE.omegaLimitSet_subset_zeroSet_of_isCompact
    isCompact_bianchiII1Sphere5 hη hvf.continuousOn hV.continuousOn
    (((continuous_const.mul ((c0 2).pow 2)).mul
      (continuous_const.sub (continuous_const.mul (c0 0)))).continuousOn)
    hW_nn hVd hVd_le
  obtain ⟨p, hp_mem⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure
    (isCompact_bianchiII1Sphere5.of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.mpr fun t ht ↦ (hη t ht).1)
        isCompact_bianchiII1Sphere5.isClosed))
  have h_line_ω : ∀ y ∈ ODE.omegaLimitSet η, a₀ * y 1 = b₀ * (1 - v * y 0) := fun y hy ↦ by
    obtain ⟨s, _, hs_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hy
    exact tendsto_nhds_unique (tendsto_const_nhds.mul ((tendsto_euclidean_iff.mp hs_lim) 1))
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_const_nhds.mul ((tendsto_euclidean_iff.mp hs_lim) 0)))).congr
        fun k ↦ (hline (s k)).symm)
  have h_kasner_ω : ∀ y ∈ ODE.omegaLimitSet η, y ∈ kasnerCircle5 := fun y hy ↦ by
    obtain ⟨hyK, hWy⟩ := hω_sub hy
    have hy0_le : y 0 ≤ 1 := by nlinarith [hyK.1, sq_nonneg (y 1), sq_nonneg (y 2)]
    have h1 : 0 < 1 - v * y 0 := by nlinarith [hv.1, hv.2]
    have hmul : 4 * y 2 ^ 2 * (1 - v * y 0) = 0 := hWy
    have hsq2 : y 2 ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp hsq2, hyK.2.1, hyK.2.2, by linarith [hyK.1]⟩
  have hω_sing : ODE.omegaLimitSet η ⊆ {p} := fun y hy ↦ by
    rw [mem_singleton_iff]
    have hy0 := hV_inj y p ((hω_V y hy).trans (hω_V p hp_mem).symm)
    have hy1 : y 1 = p 1 := by
      have h1 := h_line_ω y hy; rw [hy0] at h1
      exact mul_left_cancel₀ ha₀.ne' (h1.trans (h_line_ω p hp_mem).symm)
    have hyK := h_kasner_ω y hy; have hpK := h_kasner_ω p hp_mem
    exact euclidean_fin5_ext hy0 hy1 (hyK.1.trans hpK.1.symm)
      (hyK.2.1.trans hpK.2.1.symm) (hyK.2.2.1.trans hpK.2.2.1.symm)
  obtain ⟨q, hq, hlim⟩ := ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_finite
    isCompact_bianchiII1Sphere5 (fun t ht ↦ (hη t ht).2.continuousWithinAt)
    (fun t ht ↦ (hη t ht).1) (finite_singleton p) hω_sing
  rw [mem_singleton_iff] at hq
  exact ⟨p, h_kasner_ω p hp_mem, h_line_ω p hp_mem, hq ▸ hlim⟩

/-- Forward and backward heteroclinic convergence on `BianchiII1Five`. -/
theorem tendsto_bianchiII1Five_atTop_and_atBot {v : ℝ} (hv : v ∈ Ioo 0 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiII1Five) :
    (∃ p_ω ∈ kasnerCircle5 \ kasnerArc1 v,
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω}) ∧
      (∃ p_α ∈ kasnerArcInt1 v,
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) := by
  have hall := mem_bianchiII1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  have hK_mem : ∀ t : ℝ, γ t ∈ bianchiII1Sphere5 := fun t ↦
    ⟨sq_sum_eq_one_of_mem_bianchiII1Five (hall t (mem_univ t)),
      (hall t (mem_univ t)).2.2.1, (hall t (mem_univ t)).2.2.2⟩
  have hsq0 := sq_sum_eq_one_of_mem_bianchiII1Five h0
  have hden0 : 0 < 1 - v * γ 0 0 := by
    have hy0 : γ 0 0 ≤ 1 := by nlinarith [sq_nonneg (γ 0 1), sq_nonneg (γ 0 2)]
    nlinarith [hv.1, hv.2]
  have hstrict_chord : ∀ p ∈ kasnerCircle5,
      (1 - v * γ 0 0) * p 1 = γ 0 1 * (1 - v * p 0) → p 0 ≠ v := fun p hp hline hpv ↦ by
    have hp1 : p 1 ^ 2 = 1 - v ^ 2 := by
      linarith [hp.2.2.2, show p 0 ^ 2 = v ^ 2 by rw [hpv]]
    have hsq_line : (1 - v * γ 0 0) ^ 2 * (1 - v ^ 2) = (γ 0 1) ^ 2 * (1 - v ^ 2) ^ 2 := by
      calc (1 - v * γ 0 0) ^ 2 * (1 - v ^ 2)
          = ((1 - v * γ 0 0) * p 1) ^ 2 := by rw [mul_pow, hp1]
        _ = (γ 0 1 * (1 - v * p 0)) ^ 2 := by rw [hline]
        _ = (γ 0 1) ^ 2 * (1 - v ^ 2) ^ 2 := by rw [hpv]; ring
    have hv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have htang : (1 - v * γ 0 0) ^ 2 = (γ 0 1) ^ 2 * (1 - v ^ 2) :=
      mul_right_cancel₀ hv2.ne' (by linear_combination hsq_line)
    have hid : (1 - v * γ 0 0) ^ 2 - (1 - v ^ 2) * (γ 0 1) ^ 2 =
        (1 - v ^ 2) * (γ 0 2) ^ 2 + (γ 0 0 - v) ^ 2 := by
      linear_combination -(1 - v ^ 2) * hsq0
    have hpos2 : 0 < (1 - v ^ 2) * (γ 0 2) ^ 2 := mul_pos hv2 (sq_pos_of_ne_zero h0.2.1)
    linarith [htang, hid, hpos2, sq_nonneg (γ 0 0 - v)]
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  constructor
  · obtain ⟨p_ω, hpK, hline_ω, hlim⟩ := bianchiII1_ray_tendsto hv hden0
      (contDiff_bianchi5VF v).continuous
      (fun t _ ↦ ⟨hK_mem t, (hγ t (mem_univ t)).1.mono (subset_univ _)⟩)
      (bianchiII1_chord_invariant hγ h0) (c0 0) (fun _ _ h ↦ h)
      (vd := fun t ↦ bianchi5VF v (γ t) 0)
      (fun t _ ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 0).mono
        (subset_univ _))
      (fun t _ ↦ by
        rw [bianchi5VF_apply_zero_of_mem_bianchiII1Five (hall t (mem_univ t)), sigmaSq5_def]
        have hsq := sq_sum_eq_one_of_mem_bianchiII1Five (hall t (mem_univ t))
        have hy2 : 1 - ((γ t 0) ^ 2 + (γ t 1) ^ 2) = (γ t 2) ^ 2 := by linarith
        rw [hy2]; linarith)
    have hc_lim := tendsto_euclidean_iff.mp hlim
    have hsig : Tendsto (fun t ↦ sigmaSq5 (γ t)) atTop (𝓝 1) := by
      rw [← hpK.2.2.2]; exact ((hc_lim 0).pow 2).add ((hc_lim 1).pow 2)
    have h2_le : -2 * (2 * v * 1 - 2 * p_ω 0) ≤ 0 :=
      nonpos_limit_of_mul_tendsto_zero
        (c := fun t ↦ -2 * (2 * v * sigmaSq5 (γ t) - 2 * γ t 0))
        (continuous_const.mul ((continuous_const.mul
          (((c0 0).pow 2).add ((c0 1).pow 2))).sub (continuous_const.mul (c0 0))) |>.comp
          (continuous_iff_continuousAt.mpr fun t ↦
            (hγ t (mem_univ t)).1.continuousWithinAt.continuousAt univ_mem))
        (fun t ↦ by
          have hd := (hγ t (mem_univ t)).1; rw [hasDerivWithinAt_univ] at hd
          exact ((hasDerivAt_euclidean_iff.mp hd) 2).congr_deriv
            (by simp [bianchi5VF_apply, Matrix.cons_val]))
        h0.2.1 (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hsig).sub
          (tendsto_const_nhds.mul (hc_lim 0)))) (by simpa [hpK.1] using hc_lim 2)
    have hlt_v : p_ω 0 < v := lt_of_le_of_ne (by linarith) (hstrict_chord p_ω hpK hline_ω)
    exact ⟨p_ω, ⟨hpK, fun ha ↦ not_le.mpr hlt_v ha.2⟩, hlim,
      ODE.omegaLimitSet_eq_singleton_of_tendsto hlim⟩
  · let δ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ γ (-t)
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (-bianchi5VF v (δ t)) t := fun t ↦ by
      have hd := (hγ (-t) (mem_univ _)).1; rw [hasDerivWithinAt_univ] at hd
      exact hasDerivAt_comp_neg hd
    obtain ⟨p_α, hpK, hline_α, hlim_δ⟩ := bianchiII1_ray_tendsto hv hden0
      (contDiff_bianchi5VF v).neg.continuous
      (fun t _ ↦ ⟨hK_mem (-t), (hδ_deriv t).hasDerivWithinAt⟩)
      (fun t ↦ bianchiII1_chord_invariant hγ h0 (-t))
      (V := fun y ↦ -y 0) (c0 0).neg (fun _ _ h ↦ neg_inj.mp h)
      (vd := fun t ↦ bianchi5VF v (γ (-t)) 0)
      (fun t _ ↦ ((hasDerivAt_euclidean_iff.mp
        (hδ_deriv t)) 0).neg.hasDerivWithinAt.congr_deriv (by simp [δ]))
      (fun t _ ↦ by
        rw [bianchi5VF_apply_zero_of_mem_bianchiII1Five (hall (-t) (mem_univ _)), sigmaSq5_def]
        have hsq := sq_sum_eq_one_of_mem_bianchiII1Five (hall (-t) (mem_univ _))
        have hy2 : 1 - ((γ (-t) 0) ^ 2 + (γ (-t) 1) ^ 2) = (γ (-t) 2) ^ 2 := by linarith
        dsimp [δ]; rw [hy2]; linarith)
    have hc_lim := tendsto_euclidean_iff.mp hlim_δ
    have hsig : Tendsto (fun t ↦ sigmaSq5 (δ t)) atTop (𝓝 1) := by
      rw [← hpK.2.2.2]; exact ((hc_lim 0).pow 2).add ((hc_lim 1).pow 2)
    have hδ_cont : Continuous δ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hδ_deriv t).continuousAt
    have hge_v : 2 * (2 * v * 1 - 2 * p_α 0) ≤ 0 :=
      nonpos_limit_of_mul_tendsto_zero
        (c := fun t ↦ 2 * (2 * v * sigmaSq5 (δ t) - 2 * δ t 0))
        (continuous_const.mul ((continuous_const.mul
          (((c0 0).comp hδ_cont |>.pow 2).add ((c0 1).comp hδ_cont |>.pow 2))).sub
          (continuous_const.mul ((c0 0).comp hδ_cont))))
        (fun t ↦ ((hasDerivAt_euclidean_iff.mp (hδ_deriv t)) 2).congr_deriv
          (by simp only [PiLp.neg_apply, bianchi5VF_apply, Matrix.cons_val]; ring))
        (by simpa [δ] using h0.2.1)
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hsig).sub
          (tendsto_const_nhds.mul (hc_lim 0)))) (by simpa [hpK.1] using hc_lim 2)
    have hgt_v : v < p_α 0 := lt_of_le_of_ne (by linarith)
      (Ne.symm (hstrict_chord p_α hpK hline_α))
    have hlim_bot : Tendsto γ atBot (𝓝 p_α) := by
      simpa [δ, Function.comp_def] using hlim_δ.comp tendsto_neg_atBot_atTop
    exact ⟨p_α, ⟨hpK, hgt_v⟩, hlim_bot, ODE.alphaLimitSet_eq_singleton_of_tendsto hlim_bot⟩

/-- Full `D₃`-equivariant heteroclinic convergence on `BianchiII5`. -/
theorem tendsto_bianchiII5_atTop_and_atBot {v : ℝ} (hv : v ∈ Ioo 0 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiII5) :
    (∃ p_ω ∈ (kasnerCircle5 \ kasnerArc1 v) ∪ (kasnerCircle5 \ kasnerArc2 v) ∪
          (kasnerCircle5 \ kasnerArc3 v),
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω}) ∧
      (∃ p_α ∈ kasnerArcInt1 v ∪ kasnerArcInt2 v ∪ kasnerArcInt3 v,
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) := by
  rcases mem_bianchiII5_iff_cycle5.mp h0 with h1 | h2 | h3
  · obtain ⟨⟨p_ω, hp_ω, hl_ω, hω⟩, ⟨p_α, hp_α, hl_α, hα⟩⟩ :=
      tendsto_bianchiII1Five_atTop_and_atBot hv hγ h1
    exact ⟨⟨p_ω, Or.inl (Or.inl hp_ω), hl_ω, hω⟩, ⟨p_α, Or.inl (Or.inl hp_α), hl_α, hα⟩⟩
  · obtain ⟨⟨q_ω, hq_ω, hl_ω, _⟩, ⟨q_α, hq_α, hl_α, _⟩⟩ :=
      tendsto_bianchiII1Five_atTop_and_atBot hv
        (isSolution5On_comp_cycle5_iff.mpr hγ) h2
    have hl_ω' := (tendsto_comp_equiv_iff cycle5 (f := id) (p := cycle5.symm q_ω)).mp
      (by simpa [Function.comp_def, cycle5.apply_symm_apply] using hl_ω)
    have hl_α' := (tendsto_comp_equiv_iff cycle5 (f := id) (p := cycle5.symm q_α)).mp
      (by simpa [Function.comp_def, cycle5.apply_symm_apply] using hl_α)
    refine ⟨⟨cycle5.symm q_ω, Or.inl (Or.inr ⟨mem_kasnerCircle5_cycle5_symm_iff.mpr hq_ω.1,
        fun ha ↦ hq_ω.2
          (by rwa [← mem_kasnerArc1_cycle5_iff, cycle5.apply_symm_apply] at ha)⟩),
        hl_ω', ODE.omegaLimitSet_eq_singleton_of_tendsto hl_ω'⟩,
      ⟨cycle5.symm q_α, Or.inl (Or.inr (by
        rwa [← mem_kasnerArcInt1_cycle5_iff, cycle5.apply_symm_apply])),
        hl_α', ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩⟩
  · obtain ⟨⟨q_ω, hq_ω, hl_ω, _⟩, ⟨q_α, hq_α, hl_α, _⟩⟩ :=
      tendsto_bianchiII1Five_atTop_and_atBot hv
        (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3
    have hl_ω' := (tendsto_comp_equiv_iff cycle5.symm (f := id) (p := cycle5 q_ω)).mp
      (by simpa [Function.comp_def, cycle5.symm_apply_apply] using hl_ω)
    have hl_α' := (tendsto_comp_equiv_iff cycle5.symm (f := id) (p := cycle5 q_α)).mp
      (by simpa [Function.comp_def, cycle5.symm_apply_apply] using hl_α)
    refine ⟨⟨cycle5 q_ω, Or.inr ⟨mem_kasnerCircle5_cycle5_iff.mpr hq_ω.1,
        fun ha ↦ hq_ω.2
          (by rwa [← mem_kasnerArc1_cycle5_symm_iff, cycle5.symm_apply_apply] at ha)⟩,
        hl_ω', ODE.omegaLimitSet_eq_singleton_of_tendsto hl_ω'⟩,
      ⟨cycle5 q_α, Or.inr (by
        rwa [← mem_kasnerArcInt1_cycle5_symm_iff, cycle5.symm_apply_apply]),
        hl_α', ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩⟩

end BianchiTypeII

/-! ### 3. Locally Rotationally Symmetric Boundary Flow -/

section LRSBoundaryFlow

theorem omegaLimitSet_empty_of_abs_coord_tendsto_atTop {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {i : Fin 5} (h : Tendsto (fun t ↦ |γ t i|) atTop atTop) :
    ODE.omegaLimitSet γ = ∅ := by
  ext x; simp only [ODE.mem_omegaLimitSet_iff_exists_seq, mem_empty_iff_false, iff_false]
  rintro ⟨s, hs_top, hs_lim⟩
  have h1 := h.comp hs_top
  have h2 := continuous_abs.tendsto (x i) |>.comp ((tendsto_euclidean_iff.mp hs_lim) i)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (h1.eventually (eventually_gt_atTop (|x i| + 1)))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (h2.eventually (Iio_mem_nhds (lt_add_one |x i|)))
  have ha : |x i| + 1 < |γ (s (max N₁ N₂)) i| := hN₁ (max N₁ N₂) (le_max_left _ _)
  have hb : |γ (s (max N₁ N₂)) i| < |x i| + 1 :=
    mem_Iio.mp (hN₂ (max N₁ N₂) (le_max_right _ _))
  linarith

private theorem lrs_asymptotics_of_neg_rate {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {p : EuclideanSpace ℝ (Fin 5)} {t₀ rate : ℝ} (hrate : rate < 0)
    (hp : p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0) (hne : γ t₀ 3 ≠ 0)
    (hform : ∀ t : ℝ, γ t 0 = p 0 ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4 ∧
      γ t 3 = γ t₀ 3 * Real.exp (rate * (t - t₀))) :
    Tendsto γ atTop (𝓝 p) ∧ ODE.omegaLimitSet γ = {p} ∧
      Tendsto (fun t ↦ |γ t 3|) atBot atTop ∧ ODE.alphaLimitSet γ = ∅ := by
  have hexp_top : Tendsto (fun t ↦ Real.exp (rate * (t - t₀))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      Filter.Tendsto.const_mul_atTop_of_neg hrate (tendsto_id.atTop_add tendsto_const_nhds)
  have hn3_top : Tendsto (fun t ↦ γ t 3) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := γ t₀ 3)).mul hexp_top |>.congr
      fun t ↦ ((hform t).2.2.2.2).symm
  have hlim_top : Tendsto γ atTop (𝓝 p) := by
    rw [tendsto_euclidean_iff]; intro i
    match i with
    | 0 => exact tendsto_const_nhds.congr fun t ↦ ((hform t).1).symm
    | 1 => rw [hp.1]; exact tendsto_const_nhds.congr fun t ↦ ((hform t).2.1).symm
    | 2 => rw [hp.2.1]; exact tendsto_const_nhds.congr fun t ↦ ((hform t).2.2.1).symm
    | 3 => rw [hp.2.2.1]; exact hn3_top
    | 4 => rw [hp.2.2.2]; exact hn3_top.congr fun t ↦ (hform t).2.2.2.1
  have hexp_bot : Tendsto (fun t ↦ Real.exp (rate * (t - t₀))) atBot atTop :=
    Real.tendsto_exp_atTop.comp <|
      Filter.Tendsto.const_mul_atBot_of_neg hrate (tendsto_id.atBot_add tendsto_const_nhds)
  have habs_bot : Tendsto (fun t ↦ |γ t 3|) atBot atTop :=
    (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hne) hexp_bot).congr fun t ↦ by
      rw [(hform t).2.2.2.2, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [ODE.alphaLimitSet_eq_omegaLimitSet_neg]
  exact ⟨hlim_top, ODE.omegaLimitSet_eq_singleton_of_tendsto hlim_top, habs_bot,
    omegaLimitSet_empty_of_abs_coord_tendsto_atTop (habs_bot.comp tendsto_neg_atTop_atBot)⟩

private theorem lrs_coords_and_exp_aux {v s0 : ℝ} (hs0 : s0 ^ 2 = 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hγ : IsODE5On v γ I)
    (hall : ∀ t ∈ I, γ t 0 = s0 ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4) :
    ∀ t ∈ I, γ t 0 = s0 ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4 ∧
      γ t 3 = γ t₀ 3 * Real.exp (-4 * (v + s0 / 2) * (t - t₀)) := by
  have hexp := eq_mul_exp_of_hasDerivWithinAt hI ht₀
    (a := fun _ ↦ -4 * (v + s0 / 2)) (u := fun t ↦ γ t 3) continuousOn_const
    (fun t ht ↦ by
      obtain ⟨h0, h1, _, _⟩ := hall t ht
      refine ((hasDerivWithinAt_euclidean_iff.mp (hγ t ht)) 3).congr_deriv ?_
      simp only [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, h0, h1]
      linear_combination -4 * v * γ t 3 * hs0)
  intro t ht; obtain ⟨h0, h1, h2, h34⟩ := hall t ht
  refine ⟨h0, h1, h2, h34, ?_⟩
  rw [hexp t ht, intervalIntegral.integral_const, smul_eq_mul]; congr 2; ring

/-- Exact integration of `(2.12)` along `LRSPlus5`. -/
theorem lrsPlus5_coords_and_exp_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (hm : γ t₀ ∈ LRSPlus5) :
    ∀ t ∈ I, γ t 0 = 1 ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4 ∧
      γ t 3 = γ t₀ 3 * Real.exp (-4 * (v + 1 / 2) * (t - t₀)) :=
  lrs_coords_and_exp_aux (by norm_num) hI ht₀ hγ fun t ht ↦
    let h := mem_lrsPlus5_iff.mp (mem_lrsPlus5_of_isODE5On hI ht₀ hγ hm t ht)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Forward and backward asymptotics on `LRSPlus5` for `v ∈ Ioo 0 1`. -/
theorem lrsPlus5_asymptotics {v : ℝ} (hv : v ∈ Ioo 0 1) {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsODE5On v γ univ) {t₀ : ℝ} (hm : γ t₀ ∈ LRSPlus5) :
    Tendsto γ atTop (𝓝 kasnerQ1) ∧ ODE.omegaLimitSet γ = {kasnerQ1} ∧
      Tendsto (fun t ↦ |γ t 3|) atBot atTop ∧ ODE.alphaLimitSet γ = ∅ :=
  lrs_asymptotics_of_neg_rate (by linarith [hv.1]) ⟨rfl, rfl, rfl, rfl⟩ hm.2.2.2.2
    fun t ↦ lrsPlus5_coords_and_exp_of_isODE5On convex_univ
      (mem_univ t₀) hγ hm t (mem_univ t)

/-- Exact integration of `(2.12)` along `LRSMinus5`. -/
theorem lrsMinus5_coords_and_exp_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (hm : γ t₀ ∈ LRSMinus5) :
    ∀ t ∈ I, γ t 0 = -1 ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4 ∧
      γ t 3 = γ t₀ 3 * Real.exp (-4 * (v - 1 / 2) * (t - t₀)) := by
  have h := lrs_coords_and_exp_aux (s0 := -1) (by norm_num) hI ht₀ hγ fun t ht ↦
    let h := mem_lrsMinus5_iff.mp (mem_lrsMinus5_of_isODE5On hI ht₀ hγ hm t ht)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  intro t ht; obtain ⟨a, b, c, d, e⟩ := h t ht
  refine ⟨a, b, c, d, ?_⟩; rw [e]; congr 2; ring

/-- Critical `v = 1 / 2` line of equilibria on `LRSMinus5`. -/
theorem bianchi5VF_eq_zero_of_mem_lrsMinus5_half {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRSMinus5) : bianchi5VF (1 / 2) y = 0 := by
  rcases mem_lrsMinus5_iff.mp hy with ⟨h0, h1, h2, h34, _⟩
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [bianchi5VF_apply, PiLp.zero_apply, Matrix.cons_val, sigmaSq5_def,
      shearForcePlus5_def, shearForceMinus5_def, h0, h1, h2, h34]; ring)

theorem eq_const_of_isODE5On_lrsMinus5_half {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On (1 / 2) γ I)
    (hm : γ t₀ ∈ LRSMinus5) : ∀ t ∈ I, γ t = γ t₀ := fun t ht ↦ by
  obtain ⟨h0, h1, h2, h34, hexp⟩ := lrsMinus5_coords_and_exp_of_isODE5On hI ht₀ hγ hm t ht
  rcases mem_lrsMinus5_iff.mp hm with ⟨hm0, hm1, hm2, hm34, _⟩
  have hn3 : γ t 3 = γ t₀ 3 := by
    rw [hexp, show -4 * ((1 : ℝ) / 2 - 1 / 2) * (t - t₀) = 0 by ring, Real.exp_zero, mul_one]
  exact euclidean_fin5_ext (h0.trans hm0.symm) (h1.trans hm1.symm) (h2.trans hm2.symm)
    hn3 (h34.symm.trans (hn3.trans hm34))

/-- Subcritical `v ∈ Ioo 0 (1 / 2)` asymptotics on `LRSMinus5`. -/
theorem lrsMinus5_asymptotics_subcritical {v : ℝ} (hv : v ∈ Ioo 0 (1 / 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsODE5On v γ univ) {t₀ : ℝ}
    (hm : γ t₀ ∈ LRSMinus5) :
    Tendsto γ atBot (𝓝 taubPoint1) ∧ ODE.alphaLimitSet γ = {taubPoint1} ∧
      Tendsto (fun t ↦ |γ t 3|) atTop atTop ∧ ODE.omegaLimitSet γ = ∅ := by
  have hform := lrsMinus5_coords_and_exp_of_isODE5On convex_univ (mem_univ t₀) hγ hm
  obtain ⟨hl_top, _, habs_bot, _⟩ := lrs_asymptotics_of_neg_rate
    (γ := fun s ↦ γ (-s)) (p := taubPoint1) (t₀ := -t₀) (rate := 4 * (v - 1 / 2))
    (by linarith [hv.2]) ⟨rfl, rfl, rfl, rfl⟩ (by simpa using hm.2.2.2.2)
    (fun s ↦ by
      obtain ⟨h0, h1, h2, h34, hexp⟩ := hform (-s) (mem_univ _)
      refine ⟨h0, h1, h2, h34, ?_⟩; simp only [neg_neg]; rw [hexp]; congr 2; ring)
  have hlim_bot : Tendsto γ atBot (𝓝 taubPoint1) := by
    simpa [Function.comp_def] using hl_top.comp tendsto_neg_atBot_atTop
  have habs_top : Tendsto (fun t ↦ |γ t 3|) atTop atTop := by
    simpa [Function.comp_def] using habs_bot.comp tendsto_neg_atTop_atBot
  exact ⟨hlim_bot, ODE.alphaLimitSet_eq_singleton_of_tendsto hlim_bot,
    habs_top, omegaLimitSet_empty_of_abs_coord_tendsto_atTop habs_top⟩

/-- Supercritical `v ∈ Ioo (1 / 2) 1` asymptotics on `LRSMinus5`. -/
theorem lrsMinus5_asymptotics_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsODE5On v γ univ) {t₀ : ℝ}
    (hm : γ t₀ ∈ LRSMinus5) :
    Tendsto γ atTop (𝓝 taubPoint1) ∧ ODE.omegaLimitSet γ = {taubPoint1} ∧
      Tendsto (fun t ↦ |γ t 3|) atBot atTop ∧ ODE.alphaLimitSet γ = ∅ :=
  lrs_asymptotics_of_neg_rate (by linarith [hv.1]) ⟨rfl, rfl, rfl, rfl⟩ hm.2.2.2.2
    fun t ↦ lrsMinus5_coords_and_exp_of_isODE5On convex_univ
      (mem_univ t₀) hγ hm t (mem_univ t)

end LRSBoundaryFlow

end Papers.arxiv_2603_13104
