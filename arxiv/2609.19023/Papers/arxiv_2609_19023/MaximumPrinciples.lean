module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Pointwise
   Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes",
   arXiv:2609.19023 (v1), https://arxiv.org/abs/2609.19023. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19023.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spatial Domain, Laplacian, and Maximum-Principle Infrastructure

Shared periodic-cell, Euclidean Laplacian, elliptic minimum-principle, and parabolic
minimum-principle results on periodic cells and smooth bounded homogeneous-Neumann domains for
Pansheng Li and Dongling Wang, *Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical
Limitations of Energy-Stable Schemes* (`arXiv:2609.19023v1`, Sections 2–4).

## Main declarations

* `isCompact_closedDomain`, `nonempty_closedDomain`, `openDomain_subset_closedDomain`,
  `closure_openDomain_eq`, `volume_real_openDomain_pos`: topological and measure-theoretic
  properties of periodic cells and smooth bounded homogeneous-Neumann domains.
* `exists_periodic_mem_closedBox`: translation of an arbitrary point in $\mathbb{R}^d$ into the
  closed fundamental period box modulo the lattice periods.
* `laplacianE_const`, `laplacianE_add`, `laplacianE_sub`, `laplacianE_smul`, `laplacianE_neg`,
  `laplacianE_of_real_fn`: linearity and 1D second-derivative formulas for `laplacianE`.
* `variable_coeff_elliptic_min_principle`, `elliptic_min_principle`, `elliptic_sup_norm_le`,
  `elliptic_var_sup_norm_le`: elliptic minimum principles and $L^\infty$ resolvent estimates.
* `parabolic_min_principle`, `parabolic_exp_damping_nonneg`: space-time parabolic minimum
  principles on $[0, T] \times \overline{\Omega}$.
-/

namespace Papers.arxiv_2609_19023

open scoped InnerProductSpace Laplacian
open Filter MeasureTheory TauCeti Topology

/-! ### Private helper lemmas for periodic boxes, Neumann barriers, and calculus -/

private theorem mem_pi_Icc_iff {d : ℕ} (P : PeriodicCell d) (x : EuclidSpace d) :
    (EuclideanSpace.equiv (Fin d) ℝ) x ∈
      Set.pi Set.univ (fun i : Fin d ↦ Set.Icc (0 : ℝ) (P.period i)) ↔
      ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ P.period i := by
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  rfl

private theorem mem_pi_Ioo_iff {d : ℕ} (P : PeriodicCell d) (x : EuclidSpace d) :
    (EuclideanSpace.equiv (Fin d) ℝ) x ∈
      Set.pi Set.univ (fun i : Fin d ↦ Set.Ioo (0 : ℝ) (P.period i)) ↔
      ∀ i, 0 < x.ofLp i ∧ x.ofLp i < P.period i := by
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
  rfl

private noncomputable def lineToEuclid1 : ℝ ≃ₗᵢ[ℝ] EuclidSpace 1 where
  toFun t := t • EuclideanSpace.single 0 1
  invFun x := x.ofLp 0
  left_inv t := by simp
  right_inv x := by
    ext i
    fin_cases i
    simp
  map_add' t₁ t₂ := add_smul t₁ t₂ _
  map_smul' c t := mul_smul c t _
  norm_map' t := by
    simp [norm_smul]

private theorem laplacianE_const_aux {d : ℕ} (c : ℝ) (x : EuclidSpace d) :
    laplacianE (fun _ : EuclidSpace d ↦ c) x = 0 := by
  rw [laplacianE_apply]
  exact congrFun InnerProductSpace.laplacian_const x

private theorem laplacianE_add_aux {d : ℕ} {f g : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacianE (f + g) x = laplacianE f x + laplacianE g x := by
  rw [laplacianE_apply, laplacianE_apply, laplacianE_apply]
  exact hf.laplacian_add hg

private theorem laplacianE_smul_aux {d : ℕ} (c : ℝ) {f : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hf : ContDiffAt ℝ 2 f x) :
    laplacianE (c • f) x = c * laplacianE f x := by
  rw [laplacianE_apply, laplacianE_apply, InnerProductSpace.laplacian_smul c hf, smul_eq_mul]

private theorem interior_min_of_neumann_barrier {d : ℕ} (D : NeumannDomain d)
    {f : EuclidSpace d → ℝ} (hcd : ContDiff ℝ 2 f) (hneu : D.HasHomogeneousNeumann f)
    {δ C_b : ℝ} (hδ : 0 < δ) {x₀ : EuclidSpace d} (hx₀ : x₀ ∈ closure D.carrier)
    (hmin : IsMinOn (fun x ↦ f x + δ * (D.barrier x + C_b)) (closure D.carrier) x₀) :
    x₀ ∈ D.carrier ∧ 0 ≤ laplacianE f x₀ + δ * laplacianE D.barrier x₀ := by
  let wδ : EuclidSpace d → ℝ := fun x ↦ f x + δ * (D.barrier x + C_b)
  have hx₀_not_fr : x₀ ∉ frontier D.carrier := by
    intro hxfr
    let p : frontier D.carrier := ⟨x₀, hxfr⟩
    let γ : ℝ → EuclidSpace d := fun h ↦ x₀ + h • D.outerNormal p
    have hγ : HasDerivAt γ (D.outerNormal p) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (D.outerNormal p)).const_add x₀
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hb_diff : DifferentiableAt ℝ D.barrier (γ 0) := by
      rw [hγ0]
      exact D.barrier_contDiff.differentiable (by decide) x₀
    have hb_ray : HasDerivWithinAt (fun h : ℝ ↦ D.barrier (γ h))
        (fderiv ℝ D.barrier x₀ (D.outerNormal p)) (Set.Iic 0) 0 := by
      have hcomp : HasDerivWithinAt (D.barrier ∘ γ)
          (fderiv ℝ D.barrier (γ 0) (D.outerNormal p)) (Set.Iic 0) 0 :=
        (hb_diff.hasFDerivAt.comp_hasDerivAt 0 hγ).hasDerivWithinAt
      rwa [hγ0] at hcomp
    have hg_deriv : HasDerivWithinAt (fun h : ℝ ↦ wδ (γ h))
        (δ * fderiv ℝ D.barrier x₀ (D.outerNormal p)) (Set.Iic 0) 0 := by
      have h1 : HasDerivWithinAt (fun h : ℝ ↦ f (γ h) + δ * (D.barrier (γ h) + C_b))
          (0 + δ * fderiv ℝ D.barrier x₀ (D.outerNormal p)) (Set.Iic 0) 0 :=
        (hneu p).add ((hb_ray.add_const C_b).const_mul δ)
      rw [zero_add] at h1
      exact h1
    set slope : ℝ := δ * fderiv ℝ D.barrier x₀ (D.outerNormal p)
    have hsl : 0 < slope := mul_pos hδ (D.barrier_normal_pos p)
    obtain ⟨r, hr, hin⟩ := D.inward_segment p
    obtain ⟨η, hη, hη_sub⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv) (slope / 2) (half_pos hsl)
    let h₀ : ℝ := -(min r η / 2)
    have hmin_pos : 0 < min r η := lt_min hr hη
    have hh₀_Ioo : h₀ ∈ Set.Ioo (-r) 0 := by
      have := min_le_left r η
      dsimp only [h₀]; exact ⟨by linarith, by linarith⟩
    have hh₀_dist : dist h₀ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hh₀_Ioo.2]
      have := min_le_right r η; dsimp only [h₀]; linarith
    have hpos_q : slope / 2 < h₀⁻¹ * (wδ (γ h₀) - wδ (γ 0)) := by
      have h1 := hη_sub ⟨hh₀_Ioo.2.le, ne_of_lt hh₀_Ioo.2⟩ hh₀_dist
      rw [slope_def_field, sub_zero, Real.dist_eq, abs_lt] at h1
      have h2 : slope / 2 < (wδ (γ h₀) - wδ (γ 0)) / h₀ := by linarith [h1.1]
      rwa [div_eq_inv_mul (wδ (γ h₀) - wδ (γ 0)) h₀] at h2
    have hlt : wδ (γ h₀) < wδ x₀ := by
      have hq_pos : 0 < h₀⁻¹ * (wδ (γ h₀) - wδ (γ 0)) := by linarith
      have hneg_inv : h₀⁻¹ < 0 := inv_lt_zero.mpr hh₀_Ioo.2
      have hsub_neg : wδ (γ h₀) - wδ (γ 0) < 0 := by
        nlinarith [mul_inv_cancel₀ (ne_of_lt hh₀_Ioo.2)]
      rw [hγ0] at hsub_neg; linarith
    exact not_lt_of_ge (hmin (subset_closure (hin h₀ hh₀_Ioo))) hlt
  have hx₀_int : x₀ ∈ D.carrier := by
    have hdiff : x₀ ∈ closure D.carrier \ frontier D.carrier := ⟨hx₀, hx₀_not_fr⟩
    rw [frontier, Set.sdiff_sdiff_right_self, D.isOpen.interior_eq] at hdiff
    exact hdiff.2
  have hloc : IsLocalMin wδ x₀ :=
    Filter.mem_of_superset (D.isOpen.mem_nhds hx₀_int) fun y hy ↦ hmin (subset_closure hy)
  have hbar_cd : ContDiff ℝ 2 (D.barrier + fun _ : EuclidSpace d ↦ C_b) :=
    D.barrier_contDiff.add contDiff_const
  have hwδ_cd : ContDiffAt ℝ 2 wδ x₀ := (hcd.add (hbar_cd.const_smul δ)).contDiffAt
  have hlap_nonneg : 0 ≤ laplacianE wδ x₀ := by
    by_contra hneg; push Not at hneg
    have h0 : Δ wδ x₀ + fderiv ℝ wδ x₀ 0 < 0 := by simpa [laplacianE_apply] using hneg
    exact TauCeti.not_isLocalMin_of_laplacian_add_fderiv_neg hwδ_cd h0 hloc
  have hlap_eq : laplacianE wδ x₀ = laplacianE f x₀ + δ * laplacianE D.barrier x₀ := by
    have hbar : laplacianE (D.barrier + fun _ : EuclidSpace d ↦ C_b) x₀ =
        laplacianE D.barrier x₀ := by
      rw [laplacianE_add_aux D.barrier_contDiff.contDiffAt contDiff_const.contDiffAt,
        laplacianE_const_aux, add_zero]
    have h1 : wδ = f + δ • (D.barrier + fun _ : EuclidSpace d ↦ C_b) := rfl
    have hadd := laplacianE_add_aux (f := f) (g := δ • (D.barrier + fun _ : EuclidSpace d ↦ C_b))
      hcd.contDiffAt (hbar_cd.const_smul δ).contDiffAt (x := x₀)
    rw [h1, hadd, laplacianE_smul_aux δ hbar_cd.contDiffAt, hbar]
  rw [hlap_eq] at hlap_nonneg
  exact ⟨hx₀_int, hlap_nonneg⟩

private theorem deriv_nonpos_of_isMinOn_Icc {f : ℝ → ℝ} {T' t₀ : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T') (hmin : IsMinOn f (Set.Icc 0 T') t₀)
    (hdiff : DifferentiableAt ℝ f t₀) :
    deriv f t₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt) (deriv f t₀) hpos
  let s : ℝ := t₀ - min (t₀ / 2) (δ / 2)
  have hmin_pos : 0 < min (t₀ / 2) (δ / 2) := lt_min (half_pos ht₀_pos) (half_pos hδ)
  have hs_lt : s < t₀ := by dsimp [s]; linarith
  have hs_nonneg : 0 ≤ s := by
    have : min (t₀ / 2) (δ / 2) ≤ t₀ / 2 := min_le_left _ _
    dsimp [s]; linarith
  have hs_dist : dist s t₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    have : min (t₀ / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    dsimp [s]; linarith
  have hslope_pos : 0 < (s - t₀)⁻¹ * (f s - f t₀) := by
    have h1 := hδ_sub (ne_of_lt hs_lt) hs_dist
    rw [slope_def_field, Real.dist_eq, abs_lt] at h1
    have h2 : 0 < (f s - f t₀) / (s - t₀) := by linarith [h1.1]
    rwa [div_eq_inv_mul] at h2
  have hprod_nonpos : (s - t₀)⁻¹ * (f s - f t₀) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr (sub_neg.mpr hs_lt)).le
      (sub_nonneg.mpr (hmin ⟨hs_nonneg, hs_lt.le.trans ht₀_le⟩))
  linarith

public section

/-! ### Topological, measure, and periodicity lemmas -/

/-- Compactness of the closed fundamental period box $\prod_{i=1}^d [0, L_i]$. -/
theorem isCompact_closedBox {d : ℕ} (P : PeriodicCell d) : IsCompact P.closedBox := by
  have hpi : IsCompact (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (0 : ℝ) (P.period i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : P.closedBox =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
        (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (0 : ℝ) (P.period i)) := by
    ext x
    exact (mem_pi_Icc_iff P x).symm
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr hpi

/-- The origin belongs to the closed fundamental period box. -/
theorem zero_mem_closedBox {d : ℕ} (P : PeriodicCell d) :
    (0 : EuclidSpace d) ∈ P.closedBox :=
  fun i ↦ ⟨le_rfl, (P.period_pos i).le⟩

/-- Compactness of `B.closedDomain` for any `DomainSetting d`. -/
theorem isCompact_closedDomain {d : ℕ} (B : DomainSetting d) :
    IsCompact B.closedDomain := by
  cases B with
  | periodic P => exact isCompact_closedBox P
  | neumann D => exact D.isCompact_closure

/-- Nonemptiness of `B.closedDomain` for any `DomainSetting d`. -/
theorem nonempty_closedDomain {d : ℕ} (B : DomainSetting d) :
    B.closedDomain.Nonempty := by
  cases B with
  | periodic P => exact ⟨0, zero_mem_closedBox P⟩
  | neumann D => exact D.nonempty.mono subset_closure

/-- Inclusion `B.openDomain ⊆ B.closedDomain` for any `DomainSetting d`. -/
theorem openDomain_subset_closedDomain {d : ℕ} (B : DomainSetting d) :
    B.openDomain ⊆ B.closedDomain := by
  cases B with
  | periodic P => intro x hx i; exact ⟨(hx i).1.le, (hx i).2.le⟩
  | neumann _ => exact subset_closure

/-- Closure identity `closure B.openDomain = B.closedDomain` for any `DomainSetting d`. -/
theorem closure_openDomain_eq {d : ℕ} (B : DomainSetting d) :
    closure B.openDomain = B.closedDomain := by
  cases B with
  | periodic P =>
    have hopen : P.openBox =
        (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
          (Set.pi Set.univ fun i : Fin d ↦ Set.Ioo (0 : ℝ) (P.period i)) := by
      ext x; exact (mem_pi_Ioo_iff P x).symm
    have hclosed : P.closedBox =
        (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
          (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (0 : ℝ) (P.period i)) := by
      ext x; exact (mem_pi_Icc_iff P x).symm
    change closure P.openBox = P.closedBox
    rw [hopen, hclosed, ← (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_closure,
      closure_pi_set]
    congr 1
    ext x
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, closure_Ioo (P.period_pos _).ne]
  | neumann _ => rfl

/-- Natural-number period translation invariance along coordinate `i`. -/
theorem periodic_shift_nat {d : ℕ} {P : PeriodicCell d} {u : EuclidSpace d → ℝ}
    (hper : P.IsPeriodic u) (i : Fin d) :
    ∀ (n : ℕ) (x : EuclidSpace d),
      u (x + ((n : ℝ) * P.period i) • EuclideanSpace.single i 1) = u x
  | 0, x => by simp
  | n + 1, x => by
    have hstep :
        x + (((n + 1 : ℕ) : ℝ) * P.period i) • EuclideanSpace.single i 1 =
          (x + ((n : ℝ) * P.period i) • EuclideanSpace.single i 1) +
            P.period i • EuclideanSpace.single i 1 := by
      push_cast; rw [add_mul, one_mul, add_smul, add_assoc]
    rw [hstep, hper i, periodic_shift_nat hper i n x]

/-- Integer period translation invariance along coordinate `i`. -/
theorem periodic_shift_int {d : ℕ} {P : PeriodicCell d} {u : EuclidSpace d → ℝ}
    (hper : P.IsPeriodic u) (i : Fin d) (k : ℤ) (x : EuclidSpace d) :
    u (x + ((k : ℝ) * P.period i) • EuclideanSpace.single i 1) = u x := by
  cases k with
  | ofNat n => simpa using periodic_shift_nat hper i n x
  | negSucc n =>
    set y := x + ((Int.negSucc n : ℝ) * P.period i) • EuclideanSpace.single i 1
    have hback : y + (((n + 1 : ℕ) : ℝ) * P.period i) • EuclideanSpace.single i 1 = x := by
      dsimp only [y]
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, add_assoc, ← add_smul, ← add_mul]; simp
    rw [← hback, periodic_shift_nat hper i (n + 1) y]

/-- Every point `y ∈ ℝ^d` has a period-equivalent representative inside `P.closedBox`. -/
theorem exists_periodic_mem_closedBox {d : ℕ} {P : PeriodicCell d}
    {u : EuclidSpace d → ℝ} (hper : P.IsPeriodic u) (y : EuclidSpace d) :
    ∃ y' ∈ P.closedBox, u y' = u y := by
  classical
  let k : Fin d → ℤ := fun i ↦ -⌊y.ofLp i / P.period i⌋
  have hshift : ∀ (s : Finset (Fin d)) (z : EuclidSpace d),
      u (z + ∑ i ∈ s, ((k i : ℝ) * P.period i) • EuclideanSpace.single i 1) = u z := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro z; simp
    | @insert a s ha ih =>
      intro z
      rw [Finset.sum_insert ha, ← add_assoc, ih, periodic_shift_int hper a (k a) z]
  refine ⟨y + ∑ i : Fin d, ((k i : ℝ) * P.period i) • EuclideanSpace.single i 1, ?_,
    hshift Finset.univ y⟩
  intro i
  have hcoord :
      (y + ∑ j : Fin d, ((k j : ℝ) * P.period j) • EuclideanSpace.single j 1).ofLp i =
        y.ofLp i - (⌊y.ofLp i / P.period i⌋ : ℝ) * P.period i := by
    simp [k, EuclideanSpace.single, Pi.single_apply, sub_eq_add_neg]
  rw [hcoord]
  have hL : 0 < P.period i := P.period_pos i
  have hlo : (⌊y.ofLp i / P.period i⌋ : ℝ) * P.period i ≤ y.ofLp i :=
    (le_div_iff₀ hL).mp (Int.floor_le _)
  have hhi : y.ofLp i < ((⌊y.ofLp i / P.period i⌋ : ℝ) + 1) * P.period i :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  exact ⟨by linarith, by linarith⟩

/-! ### Linearity and 1D formulas for `laplacianE` -/

/-- Spatial $C^2$ regularity projection from `IsBoundaryCompatible`. -/
theorem IsBoundaryCompatible.contDiff {d : ℕ} {B : DomainSetting d}
    {u : EuclidSpace d → ℝ} (hu : IsBoundaryCompatible B u) : ContDiff ℝ 2 u := by
  cases B with
  | periodic _ => exact hu.1
  | neumann _ => exact hu.1

/-- The spatial Laplacian of any constant field vanishes identically. -/
theorem laplacianE_const {d : ℕ} (c : ℝ) (x : EuclidSpace d) :
    laplacianE (fun _ : EuclidSpace d ↦ c) x = 0 := by
  rw [laplacianE_apply]; exact congrFun InnerProductSpace.laplacian_const x

/-- Pointwise additivity of `laplacianE` for $C^2$ functions. -/
theorem laplacianE_add {d : ℕ} {f g : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacianE (f + g) x = laplacianE f x + laplacianE g x := by
  rw [laplacianE_apply, laplacianE_apply, laplacianE_apply]; exact hf.laplacian_add hg

/-- Pointwise subtraction formula for `laplacianE` on $C^2$ functions. -/
theorem laplacianE_sub {d : ℕ} {f g : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacianE (f - g) x = laplacianE f x - laplacianE g x := by
  rw [laplacianE_apply, laplacianE_apply, laplacianE_apply]; exact hf.laplacian_sub hg

/-- Pointwise scalar homogeneity of `laplacianE` on $C^2$ functions. -/
theorem laplacianE_smul {d : ℕ} (c : ℝ) {f : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hf : ContDiffAt ℝ 2 f x) :
    laplacianE (c • f) x = c * laplacianE f x := by
  rw [laplacianE_apply, laplacianE_apply, InnerProductSpace.laplacian_smul c hf, smul_eq_mul]

/-- In dimension $d = 1$, `laplacianE (fun y ↦ g (y.ofLp 0)) x = deriv (deriv g) (x.ofLp 0)`. -/
theorem laplacianE_of_real_fn (g : ℝ → ℝ) (x : EuclidSpace 1) :
    laplacianE (fun y : EuclidSpace 1 ↦ g (y.ofLp 0)) x = deriv (deriv g) (x.ofLp 0) := by
  have hcomp : ((fun y : EuclidSpace 1 ↦ g (y.ofLp 0)) ∘ lineToEuclid1) = g := by
    ext t; simp [lineToEuclid1]
  have h1 := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right lineToEuclid1
    (fun y : EuclidSpace 1 ↦ g (y.ofLp 0))) (x.ofLp 0)
  rw [hcomp, InnerProductSpace.laplacian_eq_iteratedDeriv_real] at h1
  have hx : lineToEuclid1 (x.ofLp 0) = x := lineToEuclid1.right_inv x
  rw [laplacianE_apply]
  conv_lhs => rw [← hx]
  change (Δ (fun y : EuclidSpace 1 ↦ g (y.ofLp 0)) ∘ lineToEuclid1) (x.ofLp 0) = _
  rw [← h1, iteratedDeriv_succ, iteratedDeriv_one]

/-! ### Elliptic and parabolic minimum principles -/

/-- Variable-coefficient elliptic minimum principle: if $a(x) w(x) - \Delta w(x) \ge 0$ on
$\overline{\Omega}$ with $a(x) \ge \lambda > 0$ and boundary-compatible
$w \in C^2(\overline{\Omega})$, then $w \ge 0$ on $\overline{\Omega}$. -/
theorem variable_coeff_elliptic_min_principle {d : ℕ} {B : DomainSetting d}
    {w a : EuclidSpace d → ℝ} {lam : ℝ}
    (hcompat : IsBoundaryCompatible B w) (hlam : 0 < lam)
    (ha : ∀ x ∈ B.closedDomain, lam ≤ a x)
    (hpde : ∀ x ∈ B.closedDomain, 0 ≤ a x * w x - laplacianE w x) :
    ∀ x ∈ B.closedDomain, 0 ≤ w x := by
  cases B with
  | periodic P =>
    obtain ⟨hcd, hper⟩ := hcompat
    obtain ⟨x₀, hx₀, hmin⟩ :=
      (isCompact_closedBox P).exists_isMinOn ⟨0, zero_mem_closedBox P⟩ hcd.continuous.continuousOn
    have hmin_univ : ∀ y : EuclidSpace d, w x₀ ≤ w y := by
      intro y; obtain ⟨y', hy', heq⟩ := exists_periodic_mem_closedBox hper y
      rw [← heq]; exact hmin hy'
    have hlap : 0 ≤ laplacianE w x₀ := by
      by_contra hneg; push Not at hneg
      have h0 : Δ w x₀ + fderiv ℝ w x₀ 0 < 0 := by simpa [laplacianE_apply] using hneg
      exact TauCeti.not_isLocalMin_of_laplacian_add_fderiv_neg hcd.contDiffAt
        h0 (Filter.Eventually.of_forall hmin_univ)
    have hax₀ : 0 < a x₀ := lt_of_lt_of_le hlam (ha x₀ hx₀)
    have hwx₀ : 0 ≤ w x₀ := by have h1 := hpde x₀ hx₀; nlinarith
    exact fun x hx ↦ hwx₀.trans (hmin hx)
  | neumann D =>
    obtain ⟨hcd, hneu⟩ := hcompat
    have hne : (closure D.carrier).Nonempty := D.nonempty.mono subset_closure
    obtain ⟨C_b, hCb⟩ :=
      D.isCompact_closure.exists_bound_of_continuousOn D.barrier_contDiff.continuous.continuousOn
    have hCb0 : 0 ≤ C_b := (abs_nonneg _).trans (hCb _ hne.some_mem)
    obtain ⟨M_L, hML⟩ := D.isCompact_closure.exists_bound_of_continuousOn
      D.barrier_contDiff.continuous_laplacian.continuousOn
    have hML0 : 0 ≤ M_L := (abs_nonneg _).trans (hML _ hne.some_mem)
    intro x hx; by_contra hneg; push Not at hneg
    let K : ℝ := 4 * lam * (C_b + 1) + M_L + 1
    have hK : 0 < K := by positivity
    let δ : ℝ := (-lam * w x) / (2 * K)
    have hδ : 0 < δ := div_pos (by nlinarith) (by positivity)
    let wδ : EuclidSpace d → ℝ := fun y ↦ w y + δ * (D.barrier y + C_b)
    obtain ⟨x₀, hx₀, hmin⟩ := D.isCompact_closure.exists_isMinOn hne
      (hcd.continuous.add
        (continuous_const.mul (D.barrier_contDiff.continuous.add continuous_const))).continuousOn
    obtain ⟨_, hlap_wδ⟩ := interior_min_of_neumann_barrier D hcd hneu hδ hx₀ hmin
    have hmin_x : w x₀ + δ * (D.barrier x₀ + C_b) ≤ w x + δ * (D.barrier x + C_b) := hmin hx
    have hb_x₀ : 0 ≤ D.barrier x₀ + C_b := by linarith [(abs_le.mp (hCb x₀ hx₀)).1]
    have hb_x : D.barrier x + C_b ≤ 2 * C_b := by linarith [(abs_le.mp (hCb x hx)).2]
    have hδK : δ * K = -(lam * w x) / 2 := by dsimp [δ]; field_simp [hK.ne']
    have hK_ge : 2 * lam * C_b + M_L ≤ K := by dsimp [K]; nlinarith
    have hwx₀_le : w x₀ ≤ w x + δ * (2 * C_b) := by nlinarith
    have h1 : lam * w x₀ ≤ lam * w x + δ * (2 * lam * C_b) := by
      have hmul := mul_le_mul_of_nonneg_left hwx₀_le hlam.le
      linarith [show lam * (w x + δ * (2 * C_b)) = lam * w x + δ * (2 * lam * C_b) by ring]
    have h3 : δ * (2 * lam * C_b + M_L) ≤ δ * K := mul_le_mul_of_nonneg_left hK_ge hδ.le
    have h4 : δ * (2 * lam * C_b) + δ * M_L ≤ δ * K := by linarith
    have hlw_neg : lam * w x < 0 := mul_neg_of_pos_of_neg hlam hneg
    have hwx₀_neg : w x₀ < 0 := by
      have hlw0_neg : lam * w x₀ < 0 := by nlinarith
      nlinarith
    have haw : a x₀ * w x₀ ≤ lam * w x₀ := mul_le_mul_of_nonpos_right (ha x₀ hx₀) hwx₀_neg.le
    have hwx₀ : 0 ≤ lam * w x₀ + δ * laplacianE D.barrier x₀ := by linarith [hpde x₀ hx₀]
    have hlap_b : laplacianE D.barrier x₀ ≤ M_L := (abs_le.mp (hML x₀ hx₀)).2
    have h2 : δ * laplacianE D.barrier x₀ ≤ δ * M_L := mul_le_mul_of_nonneg_left hlap_b hδ.le
    linarith

/-- Constant-coefficient elliptic minimum principle: if $(\lambda I - \Delta) w \ge 0$ on
$\overline{\Omega}$ with $\lambda > 0$ and boundary-compatible $w \in C^2(\overline{\Omega})$,
then $w \ge 0$ on $\overline{\Omega}$. -/
theorem elliptic_min_principle {d : ℕ} {B : DomainSetting d} {w : EuclidSpace d → ℝ}
    {lam : ℝ} (hcompat : IsBoundaryCompatible B w) (hlam : 0 < lam)
    (hpde : ∀ x ∈ B.closedDomain, 0 ≤ lam * w x - laplacianE w x) :
    ∀ x ∈ B.closedDomain, 0 ≤ w x :=
  variable_coeff_elliptic_min_principle hcompat hlam (fun _ _ ↦ le_rfl) hpde

/-- Variable-coefficient elliptic $L^\infty$ resolvent estimate: if
$|(\lambda + q(x)) w(x) - \Delta w(x)| \le M$ on $\overline{\Omega}$ with $\lambda > 0$ and
$q(x) \ge 0$, then $|w(x)| \le M / \lambda$ on $\overline{\Omega}$. -/
theorem elliptic_var_sup_norm_le {d : ℕ} {B : DomainSetting d}
    {w q : EuclidSpace d → ℝ} {lam M : ℝ}
    (hcompat : IsBoundaryCompatible B w) (hlam : 0 < lam)
    (hq : ∀ x ∈ B.closedDomain, 0 ≤ q x)
    (hpde : ∀ x ∈ B.closedDomain, |(lam + q x) * w x - laplacianE w x| ≤ M) :
    ∀ x ∈ B.closedDomain, |w x| ≤ M / lam := by
  have hcd_w : ContDiff ℝ 2 w := hcompat.contDiff
  obtain ⟨x_ref, hx_ref⟩ := nonempty_closedDomain B
  have hMlam_nn : 0 ≤ M / lam := div_nonneg ((abs_nonneg _).trans (hpde x_ref hx_ref)) hlam.le
  have hlamM : lam * (M / lam) = M := mul_div_cancel₀ M hlam.ne'
  have hplus := variable_coeff_elliptic_min_principle (a := fun x ↦ lam + q x)
    (isBoundaryCompatible_sub (isBoundaryCompatible_const B (M / lam)) hcompat) hlam
    (fun x hx ↦ show lam ≤ lam + q x by linarith [hq x hx])
    fun x hx ↦ by
      have hlap_sub : laplacianE ((fun _ ↦ M / lam) - w) x = -laplacianE w x := by
        rw [laplacianE_sub contDiff_const.contDiffAt hcd_w.contDiffAt, laplacianE_const, zero_sub]
      have hM := (abs_le.mp (hpde x hx)).2
      have hq_nn : 0 ≤ q x * (M / lam) := mul_nonneg (hq x hx) hMlam_nn
      change 0 ≤ (lam + q x) * (M / lam - w x) - laplacianE ((fun _ ↦ M / lam) - w) x
      rw [hlap_sub]; nlinarith
  have hminus := variable_coeff_elliptic_min_principle (a := fun x ↦ lam + q x)
    (isBoundaryCompatible_add (isBoundaryCompatible_const B (M / lam)) hcompat) hlam
    (fun x hx ↦ show lam ≤ lam + q x by linarith [hq x hx])
    fun x hx ↦ by
      have hlap_add : laplacianE ((fun _ ↦ M / lam) + w) x = laplacianE w x := by
        rw [laplacianE_add contDiff_const.contDiffAt hcd_w.contDiffAt, laplacianE_const, zero_add]
      have hM := (abs_le.mp (hpde x hx)).1
      have hq_nn : 0 ≤ q x * (M / lam) := mul_nonneg (hq x hx) hMlam_nn
      change 0 ≤ (lam + q x) * (M / lam + w x) - laplacianE ((fun _ ↦ M / lam) + w) x
      rw [hlap_add]; nlinarith
  intro x hx
  have hp : 0 ≤ ((fun _ : EuclidSpace d ↦ M / lam) - w) x := hplus x hx
  have hm : 0 ≤ ((fun _ : EuclidSpace d ↦ M / lam) + w) x := hminus x hx
  simp only [Pi.sub_apply, Pi.add_apply] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Constant-coefficient elliptic $L^\infty$ resolvent estimate: if $|(\lambda I - \Delta) w| \le M$
on $\overline{\Omega}$ with $\lambda > 0$, then $|w| \le M / \lambda$ on $\overline{\Omega}$. -/
theorem elliptic_sup_norm_le {d : ℕ} {B : DomainSetting d} {w : EuclidSpace d → ℝ}
    {lam M : ℝ} (hcompat : IsBoundaryCompatible B w) (hlam : 0 < lam)
    (hpde : ∀ x ∈ B.closedDomain, |lam * w x - laplacianE w x| ≤ M) :
    ∀ x ∈ B.closedDomain, |w x| ≤ M / lam :=
  elliptic_var_sup_norm_le hcompat hlam (fun _ _ ↦ le_rfl)
    (fun x hx ↦ by simpa only [add_zero] using hpde x hx)

/-- Boundary-extension of interior time derivatives for space-time $C^1$ functions on
$[0, T] \times \overline{\Omega}$. -/
theorem hasDerivAt_of_openDomain_of_continuousOn {d : ℕ} {B : DomainSetting d} {T : ℝ}
    {g g' : ℝ → EuclidSpace d → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc 0 T ×ˢ B.closedDomain))
    (hg'_cont : ContinuousOn (Function.uncurry g') (Set.Icc 0 T ×ˢ B.closedDomain))
    (hg_open : ∀ t ∈ Set.Ioo 0 T, ∀ y ∈ B.openDomain,
      HasDerivAt (fun s ↦ g s y) (g' t y) t)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    HasDerivAt (fun s ↦ g s x) (g' t x) t := by
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hcont_at : ContinuousWithinAt (Function.uncurry g') (Set.Icc 0 T ×ˢ B.closedDomain) (t, x) :=
    hg'_cont (t, x) (Set.mk_mem_prod (Set.Ioo_subset_Icc_self ht) hx)
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := hcont_at (δ / 2) (half_pos hδ)
  let r : ℝ := min r₁ (min t (T - t))
  have hr : 0 < r := lt_min hr₁ (lt_min ht.1 (sub_pos.mpr ht.2))
  refine ⟨r, hr, fun s hs_ne hs_dist ↦ ?_⟩
  have hs_lt : |s - t| < r := by simpa [Real.dist_eq] using hs_dist
  have hs_Ioo : s ∈ Set.Ioo 0 T := by
    rw [abs_lt] at hs_lt
    have hr_t : r ≤ t := (min_le_right _ _).trans (min_le_left _ _)
    have hr_T : r ≤ T - t := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have h_open_bound : ∀ y ∈ B.openDomain, dist y x < r →
      ‖(g s y - g t y) - g' t x * (s - t)‖ ≤ (δ / 2) * |s - t| := by
    intro y hy hy_dist
    have huIcc_sub : Set.uIcc t s ⊆ Set.Ioo 0 T := by
      intro r' hr'
      rw [Set.mem_uIcc] at hr'
      rcases hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le ht.1 h1, lt_of_le_of_lt h2 hs_Ioo.2⟩
      · exact ⟨lt_of_lt_of_le hs_Ioo.1 h1, lt_of_le_of_lt h2 ht.2⟩
    have hdiff_seg : ∀ r' ∈ Set.uIcc t s,
        HasDerivWithinAt (fun τ ↦ g τ y - g' t x * τ) (g' r' y - g' t x) (Set.uIcc t s) r' := by
      intro r' hr'
      have h1 : HasDerivWithinAt (fun τ ↦ g τ y - g' t x * τ)
          (g' r' y - g' t x * 1) (Set.uIcc t s) r' :=
        ((hg_open r' (huIcc_sub hr') y hy).sub
          ((hasDerivAt_id r').const_mul (g' t x))).hasDerivWithinAt
      convert h1 using 1; ring
    have hbound_seg : ∀ r' ∈ Set.uIcc t s, ‖g' r' y - g' t x‖ ≤ δ / 2 := by
      intro r' hr'
      have hr'_Icc : r' ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self (huIcc_sub hr')
      have hy_cl : y ∈ B.closedDomain := openDomain_subset_closedDomain B hy
      have hr'_dist : dist (r', y) (t, x) < r₁ := by
        rw [Prod.dist_eq]
        refine max_lt ?_ (hy_dist.trans_le (min_le_left _ _))
        have hr'_abs : |r' - t| ≤ |s - t| := by
          rcases le_total t s with hts | hst
          · rw [Set.uIcc_of_le hts] at hr'
            rw [abs_of_nonneg (sub_nonneg.mpr hr'.1), abs_of_nonneg (sub_nonneg.mpr hts)]
            linarith [hr'.2]
          · rw [Set.uIcc_of_ge hst] at hr'
            rw [abs_of_nonpos (sub_nonpos.mpr hr'.2), abs_of_nonpos (sub_nonpos.mpr hst)]
            linarith [hr'.1]
        rw [Real.dist_eq]
        exact hr'_abs.trans_lt (hs_lt.trans_le (min_le_left _ _))
      exact (hr₁_sub (Set.mk_mem_prod hr'_Icc hy_cl) hr'_dist).le
    have hmvt := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff_seg hbound_seg Set.left_mem_uIcc Set.right_mem_uIcc
    have hsub_eq : (g s y - g' t x * s) - (g t y - g' t x * t) =
        (g s y - g t y) - g' t x * (s - t) := by ring
    rw [hsub_eq, Real.norm_eq_abs] at hmvt
    exact hmvt
  have hcont_y : ContinuousWithinAt
      (fun y : EuclidSpace d ↦ ‖(g s y - g t y) - g' t x * (s - t)‖) B.closedDomain x := by
    have hgs : ContinuousWithinAt (fun y ↦ g s y) B.closedDomain x :=
      (hg_cont (s, x) (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hs_Ioo) hx)).comp
        (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun y hy ↦ Set.mk_mem_prod (Set.Ioo_subset_Icc_self hs_Ioo) hy)
    have hgt : ContinuousWithinAt (fun y ↦ g t y) B.closedDomain x :=
      (hg_cont (t, x) (Set.mk_mem_prod (Set.Ioo_subset_Icc_self ht) hx)).comp
        (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun y hy ↦ Set.mk_mem_prod (Set.Ioo_subset_Icc_self ht) hy)
    exact ((hgs.sub hgt).sub continuousWithinAt_const).norm
  have hx_cl : x ∈ closure B.openDomain := by
    rw [closure_openDomain_eq]; exact hx
  have hbound_x : ‖(g s x - g t x) - g' t x * (s - t)‖ ≤ (δ / 2) * |s - t| := by
    have hnhds : ∀ᶠ y in nhdsWithin x B.openDomain,
        ‖(g s y - g t y) - g' t x * (s - t)‖ ≤ (δ / 2) * |s - t| :=
      (nhdsWithin_hasBasis Metric.nhds_basis_ball B.openDomain).eventually_iff.mpr
        ⟨r, hr, fun y ⟨hy_dist, hy⟩ ↦ h_open_bound y hy hy_dist⟩
    have hcont_open : ContinuousWithinAt
        (fun y : EuclidSpace d ↦ ‖(g s y - g t y) - g' t x * (s - t)‖) B.openDomain x :=
      hcont_y.mono (openDomain_subset_closedDomain B)
    have hne_bot : (nhdsWithin x B.openDomain).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    exact le_of_tendsto hcont_open.tendsto hnhds
  have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
  have hst_pos : 0 < |s - t| := abs_pos.mpr hst_ne
  have hslope_eq : dist (slope (fun r ↦ g r x) t s) (g' t x) =
      ‖(g s x - g t x) - g' t x * (s - t)‖ / |s - t| := by
    rw [slope_def_field, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : (g s x - g t x) / (s - t) - g' t x =
        ((g s x - g t x) - g' t x * (s - t)) / (s - t) := by
      field_simp [hst_ne]
    rw [h1, abs_div]
  rw [hslope_eq, div_lt_iff₀ hst_pos]
  calc
    ‖(g s x - g t x) - g' t x * (s - t)‖ ≤ (δ / 2) * |s - t| := hbound_x
    _ < δ * |s - t| := mul_lt_mul_of_pos_right (half_lt_self hδ) hst_pos

/-- Parabolic minimum principle on $[0, T] \times \overline{\Omega}$: if
$\partial_t w - \Delta w - c w \ge 0$ on $(0, T) \times \overline{\Omega}$ with $c \le -\gamma < 0$,
boundary-compatible $w(\cdot, t)$, and $w(\cdot, 0) \ge 0$, then $w \ge 0$ on
$[0, T] \times \overline{\Omega}$. -/
theorem parabolic_min_principle {d : ℕ} {B : DomainSetting d} {w c : ℝ → EuclidSpace d → ℝ}
    {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ B.closedDomain))
    (hw_compat : ∀ t ∈ Set.Ioo 0 T, IsBoundaryCompatible B (w t))
    (hw_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.closedDomain, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw0 : ∀ x ∈ B.closedDomain, 0 ≤ w 0 x)
    (hc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.closedDomain, c t x ≤ -γ)
    (hpde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.closedDomain,
      0 ≤ deriv (fun s ↦ w s x) t - laplacianE (w t) x - c t x * w t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ B.closedDomain, 0 ≤ w t x := by
  have hsub : ∀ T' ∈ Set.Ioo 0 T, ∀ t ∈ Set.Icc 0 T', ∀ x ∈ B.closedDomain, 0 ≤ w t x := by
    intro T' hT'
    have hIcc_sub : Set.Icc 0 T' ×ˢ B.closedDomain ⊆ Set.Icc 0 T ×ˢ B.closedDomain :=
      Set.prod_mono (Set.Icc_subset_Icc_right hT'.2.le) le_rfl
    have hw_cont' : ContinuousOn (Function.uncurry w) (Set.Icc 0 T' ×ˢ B.closedDomain) :=
      hw_cont.mono hIcc_sub
    cases B with
    | periodic P =>
      have hK : IsCompact (Set.Icc 0 T' ×ˢ P.closedBox) :=
        isCompact_Icc.prod (isCompact_closedBox P)
      have hne : (Set.Icc 0 T' ×ˢ P.closedBox).Nonempty :=
        ⟨(0, 0), Set.mk_mem_prod (Set.left_mem_Icc.mpr hT'.1.le) (zero_mem_closedBox P)⟩
      obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmin⟩ := hK.exists_isMinOn hne hw_cont'
      have hw_nonneg : 0 ≤ w t₀ x₀ := by
        by_contra hneg; push Not at hneg
        have ht₀_pos : 0 < t₀ := by
          rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
          · linarith [hw0 x₀ hx₀]
          · exact hpos
        have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T := ⟨ht₀_pos, lt_of_le_of_lt ht₀.2 hT'.2⟩
        obtain ⟨hcd, hper⟩ := hw_compat t₀ ht₀_Ioo
        have hdt : deriv (fun s ↦ w s x₀) t₀ ≤ 0 :=
          deriv_nonpos_of_isMinOn_Icc ht₀_pos ht₀.2
            (fun s hs ↦ hmin (Set.mk_mem_prod hs hx₀))
            (hw_diff t₀ ht₀_Ioo x₀ hx₀)
        have hmin_space : ∀ y : EuclidSpace d, w t₀ x₀ ≤ w t₀ y := by
          intro y; obtain ⟨y', hy', heq⟩ := exists_periodic_mem_closedBox hper y
          rw [← heq]; exact hmin (Set.mk_mem_prod ht₀ hy')
        have hlap : 0 ≤ laplacianE (w t₀) x₀ := by
          by_contra hlap_neg; push Not at hlap_neg
          have h0 : Δ (w t₀) x₀ + fderiv ℝ (w t₀) x₀ 0 < 0 := by
            simpa [laplacianE_apply] using hlap_neg
          exact TauCeti.not_isLocalMin_of_laplacian_add_fderiv_neg hcd.contDiffAt h0
            (Filter.Eventually.of_forall hmin_space)
        have hc_neg : 0 < c t₀ x₀ * w t₀ x₀ :=
          mul_pos_of_neg_of_neg (lt_of_le_of_lt (hc t₀ ht₀_Ioo x₀ hx₀) (neg_lt_zero.mpr hγ)) hneg
        linarith [hpde t₀ ht₀_Ioo x₀ hx₀]
      exact fun t ht x hx ↦ hw_nonneg.trans (hmin (Set.mk_mem_prod ht hx))
    | neumann D =>
      have hne_D : (closure D.carrier).Nonempty := D.nonempty.mono subset_closure
      obtain ⟨C_b, hCb⟩ := D.isCompact_closure.exists_bound_of_continuousOn
        D.barrier_contDiff.continuous.continuousOn
      have hCb_nonneg : 0 ≤ C_b := (abs_nonneg _).trans (hCb _ hne_D.some_mem)
      obtain ⟨M_L, hML⟩ := D.isCompact_closure.exists_bound_of_continuousOn
        D.barrier_contDiff.continuous_laplacian.continuousOn
      have hML_nonneg : 0 ≤ M_L := (abs_nonneg _).trans (hML _ hne_D.some_mem)
      have hK : IsCompact (Set.Icc 0 T' ×ˢ closure D.carrier) :=
        isCompact_Icc.prod D.isCompact_closure
      have hne : (Set.Icc 0 T' ×ˢ closure D.carrier).Nonempty :=
        ⟨(0, hne_D.some), Set.mk_mem_prod (Set.left_mem_Icc.mpr hT'.1.le) hne_D.some_mem⟩
      intro t₁ ht₁ x₁ hx₁
      by_contra hneg; push Not at hneg
      let K : ℝ := 4 * (C_b + 1) + 2 * (M_L + 1) / γ + 1
      have hK_pos : 0 < K := by positivity
      let δ : ℝ := (-w t₁ x₁) / (2 * K)
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      let wδ : ℝ → EuclidSpace d → ℝ := fun t x ↦ w t x + δ * (D.barrier x + C_b)
      have hwδ_cont : ContinuousOn (Function.uncurry wδ) (Set.Icc 0 T' ×ˢ closure D.carrier) :=
        hw_cont'.add (continuous_const.mul
          ((D.barrier_contDiff.continuous.add continuous_const).comp continuous_snd)).continuousOn
      obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmin⟩ := hK.exists_isMinOn hne hwδ_cont
      have hb_x₀ : 0 ≤ D.barrier x₀ + C_b := by linarith [(abs_le.mp (hCb x₀ hx₀)).1]
      have hb_x₁ : D.barrier x₁ + C_b ≤ 2 * C_b := by linarith [(abs_le.mp (hCb x₁ hx₁)).2]
      have hratio_nonneg : 0 ≤ 2 * (M_L + 1) / γ := by positivity
      have hwδ_x₁ : wδ t₁ x₁ ≤ w t₁ x₁ / 2 := by
        have h2C_le : 2 * C_b ≤ K := by dsimp [K]; linarith
        have h1 : δ * (2 * C_b) ≤ δ * K := mul_le_mul_of_nonneg_left h2C_le hδ.le
        have h2 : δ * K = (-w t₁ x₁) / 2 := by dsimp [δ]; field_simp [hK_pos.ne']
        dsimp [wδ]; nlinarith
      have hmin_x₁ : wδ t₀ x₀ ≤ wδ t₁ x₁ := hmin (Set.mk_mem_prod ht₁ hx₁)
      have hwδ_lt : wδ t₀ x₀ < 0 := by linarith
      have ht₀_pos : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
        · have : 0 ≤ wδ 0 x₀ := add_nonneg (hw0 x₀ hx₀) (mul_nonneg hδ.le hb_x₀)
          linarith
        · exact hpos
      have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T := ⟨ht₀_pos, lt_of_le_of_lt ht₀.2 hT'.2⟩
      obtain ⟨hcd, hneu⟩ := hw_compat t₀ ht₀_Ioo
      have hmin_space : IsMinOn (fun x ↦ w t₀ x + δ * (D.barrier x + C_b)) (closure D.carrier) x₀ :=
        fun x hx ↦ hmin (Set.mk_mem_prod ht₀ hx)
      obtain ⟨_, hlap_wδ⟩ := interior_min_of_neumann_barrier D hcd hneu hδ hx₀ hmin_space
      change 0 ≤ laplacianE (w t₀) x₀ + δ * laplacianE D.barrier x₀ at hlap_wδ
      have hmin_t : IsMinOn (fun s ↦ w s x₀) (Set.Icc 0 T') t₀ := by
        intro s hs
        have h1 : w t₀ x₀ + δ * (D.barrier x₀ + C_b) ≤ w s x₀ + δ * (D.barrier x₀ + C_b) :=
          hmin (Set.mk_mem_prod hs hx₀)
        exact le_of_add_le_add_right h1
      have hdt : deriv (fun s ↦ w s x₀) t₀ ≤ 0 :=
        deriv_nonpos_of_isMinOn_Icc ht₀_pos ht₀.2 hmin_t (hw_diff t₀ ht₀_Ioo x₀ hx₀)
      have hwt₀_le : w t₀ x₀ ≤ w t₁ x₁ / 2 := by
        have hnonneg_term : 0 ≤ δ * (D.barrier x₀ + C_b) := mul_nonneg hδ.le hb_x₀
        have : w t₀ x₀ ≤ wδ t₀ x₀ := by dsimp [wδ]; linarith
        linarith
      have hlap_b : laplacianE D.barrier x₀ ≤ M_L := (abs_le.mp (hML x₀ hx₀)).2
      have hδ_ML : δ * M_L < γ * (-w t₁ x₁ / 2) := by
        have h1 : δ * M_L < δ * (γ * K) := by
          refine mul_lt_mul_of_pos_left ?_ hδ
          have hK_ge : 2 * (M_L + 1) / γ ≤ K := by dsimp [K]; linarith
          have hmul : 2 * (M_L + 1) ≤ γ * K := (div_le_iff₀' hγ).mp hK_ge
          linarith
        have h2 : δ * (γ * K) = γ * (-w t₁ x₁ / 2) := by
          dsimp [δ]; field_simp [hK_pos.ne']
        linarith
      have hc_term : γ * (-w t₁ x₁ / 2) ≤ c t₀ x₀ * w t₀ x₀ := by
        have hc_le : c t₀ x₀ ≤ -γ := hc t₀ ht₀_Ioo x₀ hx₀
        nlinarith
      have hδ_lap : δ * laplacianE D.barrier x₀ ≤ δ * M_L := mul_le_mul_of_nonneg_left hlap_b hδ.le
      have hlt_rhs : δ * M_L < c t₀ x₀ * w t₀ x₀ := lt_of_lt_of_le hδ_ML hc_term
      linarith [hpde t₀ ht₀_Ioo x₀ hx₀]
  intro t ht x hx
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · rw [ht_eq]
    have hcont_t : ContinuousOn (fun s ↦ w s x) (Set.Icc 0 T) :=
      hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ Set.mk_mem_prod hs hx
    have hcl : T ∈ closure (Set.Ioo 0 T) := by
      rw [closure_Ioo hT.ne]; exact Set.right_mem_Icc.mpr hT.le
    have hne_bot : (nhdsWithin T (Set.Ioo 0 T)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hcont_at : ContinuousWithinAt (fun s ↦ w s x) (Set.Ioo 0 T) T :=
      (hcont_t T (Set.right_mem_Icc.mpr hT.le)).mono Set.Ioo_subset_Icc_self
    exact ge_of_tendsto hcont_at.tendsto
      (eventually_nhdsWithin_of_forall fun s hs ↦
        hsub s hs s (Set.right_mem_Icc.mpr hs.1.le) x hx)
  · let T' : ℝ := (t + T) / 2
    have hT' : T' ∈ Set.Ioo 0 T := ⟨by dsimp [T']; linarith [ht.1], by dsimp [T']; linarith⟩
    exact hsub T' hT' t ⟨ht.1, by dsimp [T']; linarith⟩ x hx

/-- Parabolic exponential-damping comparison principle on $[0, T] \times \overline{\Omega}$: if
$\partial_t f - \Delta f - c_0 f \ge 0$ on $(0, T) \times \overline{\Omega}$ with $c_0 \le M$,
boundary-compatible $f(\cdot, t)$, and $f(\cdot, 0) \ge 0$, then $f \ge 0$ on
$[0, T] \times \overline{\Omega}$. -/
theorem parabolic_exp_damping_nonneg {d : ℕ} {B : DomainSetting d}
    {f g c₀ : ℝ → EuclidSpace d → ℝ} {T M : ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ B.closedDomain))
    (hf_compat : ∀ t ∈ Set.Ioo 0 T, IsBoundaryCompatible B (f t))
    (hf_cd : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (f t))
    (hf_deriv : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.closedDomain,
      HasDerivAt (fun s ↦ f s x) (g t x) t)
    (hf0 : ∀ x ∈ B.closedDomain, 0 ≤ f 0 x)
    (hc_bound : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.closedDomain, c₀ t x ≤ M)
    (hpde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.closedDomain,
      0 ≤ g t x - laplacianE (f t) x - c₀ t x * f t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ B.closedDomain, 0 ≤ f t x := by
  let K : ℝ := max M 0 + 1
  let w : ℝ → EuclidSpace d → ℝ := fun t x ↦ Real.exp (-K * t) * f t x
  let c : ℝ → EuclidSpace d → ℝ := fun t x ↦ c₀ t x - K
  have hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ B.closedDomain) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul hf_cont
  have hw_compat : ∀ t ∈ Set.Ioo 0 T, IsBoundaryCompatible B (w t) := by
    intro t ht
    have heq : w t = Real.exp (-K * t) • f t := by
      ext x
      simp [w, smul_eq_mul]
    rw [heq]
    exact isBoundaryCompatible_smul _ (hf_compat t ht)
  have hw_deriv : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.closedDomain,
      HasDerivAt (fun s ↦ w s x)
        (-K * Real.exp (-K * t) * f t x + Real.exp (-K * t) * g t x) t := by
    intro t ht x hx
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-K * s))
        (Real.exp (-K * t) * (-K)) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ -K * s) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      exact (Real.hasDerivAt_exp (-K * t)).comp t hmul
    convert hexp.mul (hf_deriv t ht x hx) using 1
    ring
  have hw_ge := parabolic_min_principle (B := B) (w := w) (c := c) (γ := 1) hT zero_lt_one
    hw_cont hw_compat
    (fun t ht x hx ↦ (hw_deriv t ht x hx).differentiableAt)
    (fun x hx ↦ by simp [w, hf0 x hx])
    (fun t ht x hx ↦ by
      have hc0 := hc_bound t ht x hx
      have hM : M ≤ max M 0 := le_max_left M 0
      dsimp [c, K]
      linarith)
    (fun t ht x hx ↦ by
      rw [(hw_deriv t ht x hx).deriv]
      have heq_w : w t = Real.exp (-K * t) • f t := by
        ext y
        simp [w, smul_eq_mul]
      have hlap : laplacianE (w t) x = Real.exp (-K * t) * laplacianE (f t) x := by
        rw [heq_w, laplacianE_smul _ (hf_cd t ht).contDiffAt]
      rw [hlap, laplacianE_apply]
      have h1 : 0 ≤ Real.exp (-K * t) * (g t x - Δ (f t) x - c₀ t x * f t x) :=
        mul_nonneg (Real.exp_pos _).le (by simpa [laplacianE_apply] using hpde t ht x hx)
      have hid : -K * Real.exp (-K * t) * f t x + Real.exp (-K * t) * g t x -
          Real.exp (-K * t) * Δ (f t) x -
          (c₀ t x - K) * (Real.exp (-K * t) * f t x) =
          Real.exp (-K * t) * (g t x - Δ (f t) x - c₀ t x * f t x) := by ring
      dsimp [w, c]
      linarith)
  intro t ht x hx
  have h1 := hw_ge t ht x hx
  dsimp [w] at h1
  exact nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)

end

end Papers.arxiv_2609_19023
