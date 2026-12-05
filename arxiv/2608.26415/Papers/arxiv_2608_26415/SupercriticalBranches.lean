module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.SubcriticalBranches

/-!
# Supercritical Equilibrium Branches and General-Dimension Classification (`m > 2`)

Named upper (`equilSuper1`) and lower (`equilSuper2`) equilibrium branches for `m > 2`,
saddle-node (`κ = κ₃`), full-support transition (`κ = κ₂`), subcritical pitchfork (`κ = κ₁`), and
far-field (`κ → +∞`) asymptotics, and the complete classification of canonical equilibria in
general dimension `d ≥ 2` and in dimension `d = 2` on `S^d ⊆ ℝ^(d + 1)`, formalized under standard
Lean axioms.

## Main declarations

* **Upper supercritical strictly supported branch `ρ_{κ,1}`**:
  `phiSuperBranch1`, `phiSuperBranch1_spec`, `phiSuperBranch1_unique`, `equilSuper1`, `lamSuper1`,
  `isCanonicalEquilibrium_equilSuper1`.
* **Lower supercritical branch `ρ_{κ,2}`**:
  `phiSuperBranch2`, `phiSuperBranch2_spec`, `phiSuperBranch2_unique`, `etaSuperBranch2`,
  `etaSuperBranch2_spec`, `etaSuperBranch2_unique`, `equilSuper2`, `lamSuper2`,
  `equilSuper2_kappa3`, `equilSuper2_kappa2`, `isCanonicalEquilibrium_equilSuper2`.
* **Supercritical branch asymptotics**:
  `tendsto_phiSuperBranch1_nhdsGT_kappa3`, `tendsto_phiSuperBranch2_nhdsGT_kappa3`,
  `tendsto_phiSuperBranch2_nhdsLT_kappa2`, `tendsto_etaSuperBranch2_nhdsGT_kappa2`,
  `tendsto_etaSuperBranch2_nhdsLT_kappa1`, `tendsto_cmNorm_equilSuper2_nhdsLT_kappa1`,
  `tendsto_lamSuper2_nhdsLT_kappa1`, `tendsto_equilSuper2_uniform_nhdsLT_kappa1`,
  `tendsto_phiSuperBranch1_atTop`, `tendsto_cmNorm_equilSuper1_atTop`.
* **Complete equilibrium classifications**:
  `thm_equilibria_general_dim`, `prop_bifurcation_dim_two`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Subsection 2.2 and Section 3: Proposition 2.3 and Theorem 3.1.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

private theorem unitSphere_coe_ne_zero {d : ℕ} (x₀ : UnitSphere d) : (x₀ : AmbientSpace d) ≠ 0 :=
  fun h ↦ (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [h] using norm_coe_unitSphere x₀)

private theorem align_cm {d : ℕ} (ρ : UnitSphere d → ℝ) :
    ∃ x₀ : UnitSphere d, centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d) := by
  rcases eq_or_ne (centerOfMass d ρ) 0 with h0 | hne
  · exact ⟨northPole d, by simp [h0]⟩
  · have hn := norm_pos_iff.mpr hne
    exact ⟨⟨‖centerOfMass d ρ‖⁻¹ • centerOfMass d ρ, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
        inv_mul_cancel₀ hn.ne']⟩, by simp [smul_inv_smul₀ hn.ne']⟩

private theorem smul_norm_unitSphere {d : ℕ} {s : ℝ} (hs : 0 < s) (x₀ : UnitSphere d) :
    ‖s • (x₀ : AmbientSpace d)‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg hs.le, norm_coe_unitSphere, mul_one]

private theorem sInf_spec_of_existsUnique {P : ℝ → Prop} (h : ∃! x, P x) :
    P (sInf {x | P x}) ∧ ∀ y, P y → y = sInf {x | P x} := by
  obtain ⟨x₀, hx₀, huniq⟩ := h
  rw [show {x | P x} = {x₀} from Set.ext fun x ↦ ⟨huniq x, fun hx ↦ hx ▸ hx₀⟩, csInf_singleton]
  exact ⟨hx₀, huniq⟩

private theorem tendsto_inv_mono_left {f g : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (hmono : StrictMonoOn f (Icc a b)) (hab : a < b)
    (hg : ∀ᶠ κ in l, g κ ∈ Ioo a b ∧ f (g κ) = κ⁻¹)
    (hinv : ∀ y ∈ Ico a b, ∀ᶠ κ in l, f y < κ⁻¹) : Tendsto g l (𝓝 b) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let y := max a (b - ε / 2); have hy : y < b := max_lt hab (by linarith)
  filter_upwards [hg, hinv y ⟨le_max_left _ _, hy⟩] with κ ⟨hm, hfeq⟩ hgt
  have hlt : y < g κ := by
    by_contra! hle
    exact not_le_of_gt (hfeq ▸ hgt)
      (hmono.monotoneOn ⟨hm.1.le, hm.2.le⟩ ⟨le_max_left _ _, hy.le⟩ hle)
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hm.2), neg_sub]; linarith [le_max_right a (b - ε / 2)]

private theorem tendsto_inv_anti_right {f g : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn f (Icc a b)) (hab : a < b)
    (hg : ∀ᶠ κ in l, g κ ∈ Ioo a b ∧ f (g κ) = κ⁻¹)
    (hinv : ∀ y ∈ Ioc a b, ∀ᶠ κ in l, f y < κ⁻¹) : Tendsto g l (𝓝 a) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let y := min b (a + ε / 2); have hy : a < y := lt_min hab (by linarith)
  filter_upwards [hg, hinv y ⟨hy, min_le_left _ _⟩] with κ ⟨hm, hfeq⟩ hgt
  have hlt : g κ < y := by
    by_contra! hge
    exact not_le_of_gt (hfeq ▸ hgt)
      (hanti.antitoneOn ⟨hy.le, min_le_left _ _⟩ ⟨hm.1.le, hm.2.le⟩ hge)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hm.1)]; linarith [min_le_right b (a + ε / 2)]

private theorem tendsto_inv_anti_left {f g : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn f (Icc a b)) (hab : a < b)
    (hg : ∀ᶠ κ in l, g κ ∈ Ioo a b ∧ f (g κ) = κ⁻¹)
    (hinv : ∀ y ∈ Ico a b, ∀ᶠ κ in l, κ⁻¹ < f y) : Tendsto g l (𝓝 b) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let y := max a (b - ε / 2); have hy : y < b := max_lt hab (by linarith)
  filter_upwards [hg, hinv y ⟨le_max_left _ _, hy⟩] with κ ⟨hm, hfeq⟩ hlt
  have hgt : y < g κ := by
    by_contra! hle
    exact not_le_of_gt (hfeq ▸ hlt)
      (hanti.antitoneOn ⟨hm.1.le, hm.2.le⟩ ⟨le_max_left _ _, hy.le⟩ hle)
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hm.2), neg_sub]; linarith [le_max_right a (b - ε / 2)]

/-! ### 1. Supercritical Equilibrium Branches (`m > 2`) -/

/-- Branch-1 cap radius `φ_{κ,1}` (`m > 2`): `criticalAngle d m` at `κ₃`, unique root in
`(0, criticalAngle d m)` of `bifurcationF d m φ = κ⁻¹` for `κ₃ < κ`. -/
def phiSuperBranch1 (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ = kappa3 d m then criticalAngle d m
  else sInf {φ ∈ Ioo 0 (criticalAngle d m) | bifurcationF d m φ = κ⁻¹}
/-- Definitional unfolding of `phiSuperBranch1`. -/
theorem phiSuperBranch1_def (d : ℕ) (m κ : ℝ) : phiSuperBranch1 d m κ =
    if κ = kappa3 d m then criticalAngle d m
    else sInf {φ ∈ Ioo 0 (criticalAngle d m) | bifurcationF d m φ = κ⁻¹} := by rfl
@[simp] theorem phiSuperBranch1_kappa3 (d : ℕ) (m : ℝ) :
    phiSuperBranch1 d m (kappa3 d m) = criticalAngle d m := by simp [phiSuperBranch1_def]

private theorem existsUnique_phiSuperBranch1 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m < κ) : ∃! φ, φ ∈ Ioo 0 (criticalAngle d m) ∧ bifurcationF d m φ = κ⁻¹ :=
  (lt_or_ge κ (kappa2 d m)).elim
    (fun h ↦ (existsUnique_two_roots_bifurcationF_of_mem_Ioo hd hm ⟨hκ, h⟩).1)
    (fun h ↦ (existsUnique_phi_bifurcationF_of_kappa2_le hd hm h).1)

/-- Specification of `phiSuperBranch1` for `kappa3 d m < κ` (`2 ≤ d`, `2 < m`). -/
theorem phiSuperBranch1_spec {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 d m < κ) :
    phiSuperBranch1 d m κ ∈ Ioo 0 (criticalAngle d m) ∧
      bifurcationF d m (phiSuperBranch1 d m κ) = κ⁻¹ := by
  rw [phiSuperBranch1_def, ite_eq_right hκ.ne']
  exact (sInf_spec_of_existsUnique (existsUnique_phiSuperBranch1 hd hm hκ)).1

/-- Uniqueness of `phiSuperBranch1` in `(0, criticalAngle d m)` (`2 ≤ d`, `2 < m`). -/
theorem phiSuperBranch1_unique {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m < κ) (hφ : φ ∈ Ioo 0 (criticalAngle d m)) (hF : bifurcationF d m φ = κ⁻¹) :
    φ = phiSuperBranch1 d m κ := by
  rw [phiSuperBranch1_def, ite_eq_right hκ.ne']
  exact (sInf_spec_of_existsUnique (existsUnique_phiSuperBranch1 hd hm hκ)).2 φ ⟨hφ, hF⟩

/-- Upper supercritical strictly-supported equilibrium branch `ρ_{κ,1}` (`m > 2`, `κ ≥ κ₃`). -/
def equilSuper1 (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  strictSupportProfile d m κ (capCMNorm d m (phiSuperBranch1 d m κ)) (phiSuperBranch1 d m κ) x₀
/-- Definitional unfolding of `equilSuper1`. -/
theorem equilSuper1_def (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) :
    equilSuper1 d m κ x₀ = strictSupportProfile d m κ (capCMNorm d m (phiSuperBranch1 d m κ))
      (phiSuperBranch1 d m κ) x₀ := by rfl

/-- Euler–Lagrange constant `λ_{κ,1}` associated with `equilSuper1 d m κ x₀` (`m > 2`). -/
def lamSuper1 (d : ℕ) (m κ : ℝ) : ℝ :=
  -(κ * capCMNorm d m (phiSuperBranch1 d m κ) * Real.cos (phiSuperBranch1 d m κ))
/-- Definitional unfolding of `lamSuper1`. -/
theorem lamSuper1_def (d : ℕ) (m κ : ℝ) : lamSuper1 d m κ =
    -(κ * capCMNorm d m (phiSuperBranch1 d m κ) * Real.cos (phiSuperBranch1 d m κ)) := by rfl

private theorem phiSuperBranch1_spec_ge {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m ≤ κ) :
    phiSuperBranch1 d m κ ∈ Ioo 0 Real.pi ∧ bifurcationF d m (phiSuperBranch1 d m κ) = κ⁻¹ := by
  rcases eq_or_lt_of_le hκ with rfl | hlt
  · rw [phiSuperBranch1_kappa3, kappa3_def, inv_inv]; exact ⟨criticalAngle_mem_Ioo hd hm, rfl⟩
  · obtain ⟨h, hF⟩ := phiSuperBranch1_spec hd hm hlt
    exact ⟨⟨h.1, h.2.trans (criticalAngle_mem_Ioo hd hm).2⟩, hF⟩

/-- For `2 ≤ d`, `2 < m`, and `kappa3 d m ≤ κ`, `equilSuper1 d m κ x₀` is a canonical equilibrium
with Lagrange constant `lamSuper1 d m κ`. -/
theorem isCanonicalEquilibrium_equilSuper1 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m ≤ κ) (x₀ : UnitSphere d) :
    IsCanonicalEquilibrium d m κ (equilSuper1 d m κ x₀) (lamSuper1 d m κ) := by
  obtain ⟨hφ, hF⟩ := phiSuperBranch1_spec_ge hd hm hκ; rw [equilSuper1_def, lamSuper1_def]
  simpa [neg_mul] using isCanonicalEquilibrium_strictSupport_of_bifurcationF (by omega)
    (by linarith) ((kappa3_pos hd hm).trans_le hκ) hφ x₀ hF.symm

/-- Branch-2 cap radius `φ_{κ,2}` (`m > 2`): `criticalAngle d m` at `κ₃`, `π` at `κ₂`, unique root
in `(criticalAngle d m, π)` of `bifurcationF d m φ = κ⁻¹` on `(κ₃, κ₂)`. -/
def phiSuperBranch2 (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ = kappa3 d m then criticalAngle d m
  else if κ = kappa2 d m then Real.pi
  else sInf {φ ∈ Ioo (criticalAngle d m) Real.pi | bifurcationF d m φ = κ⁻¹}
/-- Definitional unfolding of `phiSuperBranch2`. -/
theorem phiSuperBranch2_def (d : ℕ) (m κ : ℝ) : phiSuperBranch2 d m κ =
    if κ = kappa3 d m then criticalAngle d m
    else if κ = kappa2 d m then Real.pi
    else sInf {φ ∈ Ioo (criticalAngle d m) Real.pi | bifurcationF d m φ = κ⁻¹} := by rfl
@[simp] theorem phiSuperBranch2_kappa3 (d : ℕ) (m : ℝ) :
    phiSuperBranch2 d m (kappa3 d m) = criticalAngle d m := by simp [phiSuperBranch2_def]

/-- Specification of `phiSuperBranch2` on `(kappa3 d m, kappa2 d m)` (`2 ≤ d`, `2 < m`). -/
theorem phiSuperBranch2_spec {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 d m) (kappa2 d m)) :
    phiSuperBranch2 d m κ ∈ Ioo (criticalAngle d m) Real.pi ∧
      bifurcationF d m (phiSuperBranch2 d m κ) = κ⁻¹ := by
  rw [phiSuperBranch2_def, ite_eq_right hκ.1.ne', ite_eq_right hκ.2.ne]
  exact (sInf_spec_of_existsUnique
    (existsUnique_two_roots_bifurcationF_of_mem_Ioo hd hm hκ).2.1).1

/-- Uniqueness of `phiSuperBranch2` in `(criticalAngle d m, π)` (`2 ≤ d`, `2 < m`). -/
theorem phiSuperBranch2_unique {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 d m) (kappa2 d m)) (hφ : φ ∈ Ioo (criticalAngle d m) Real.pi)
    (hF : bifurcationF d m φ = κ⁻¹) : φ = phiSuperBranch2 d m κ := by
  rw [phiSuperBranch2_def, ite_eq_right hκ.1.ne', ite_eq_right hκ.2.ne]
  exact (sInf_spec_of_existsUnique
    (existsUnique_two_roots_bifurcationF_of_mem_Ioo hd hm hκ).2.1).2 φ ⟨hφ, hF⟩

/-- Branch-2 full-support parameter `η_{κ,2}` (`m > 2`): `-1` at `κ₂`, unique root `< -1` of
`bifurcationH d m η = κ⁻¹` on `(κ₂, κ₁)`. -/
def etaSuperBranch2 (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ = kappa2 d m then -1 else sInf {η : ℝ | η < -1 ∧ bifurcationH d m η = κ⁻¹}
/-- Definitional unfolding of `etaSuperBranch2`. -/
theorem etaSuperBranch2_def (d : ℕ) (m κ : ℝ) : etaSuperBranch2 d m κ =
    if κ = kappa2 d m then -1 else sInf {η : ℝ | η < -1 ∧ bifurcationH d m η = κ⁻¹} := by rfl
@[simp] theorem etaSuperBranch2_kappa2 (d : ℕ) (m : ℝ) : etaSuperBranch2 d m (kappa2 d m) = -1 := by
  simp [etaSuperBranch2_def]

/-- Specification of `etaSuperBranch2` on `(kappa2 d m, kappa1 d m)` (`2 ≤ d`, `2 < m`). -/
theorem etaSuperBranch2_spec {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) :
    etaSuperBranch2 d m κ < -1 ∧ bifurcationH d m (etaSuperBranch2 d m κ) = κ⁻¹ := by
  rw [etaSuperBranch2_def, ite_eq_right hκ.1.ne']
  exact (sInf_spec_of_existsUnique (existsUnique_eta_bifurcationH_of_two_lt hd hm hκ)).1

/-- Uniqueness of `etaSuperBranch2` on `(kappa2 d m, kappa1 d m)` (`2 ≤ d`, `2 < m`). -/
theorem etaSuperBranch2_unique {d : ℕ} (hd : 2 ≤ d) {m κ η : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) (hη : η < -1) (hH : bifurcationH d m η = κ⁻¹) :
    η = etaSuperBranch2 d m κ := by
  rw [etaSuperBranch2_def, ite_eq_right hκ.1.ne']
  exact (sInf_spec_of_existsUnique (existsUnique_eta_bifurcationH_of_two_lt hd hm hκ)).2 η ⟨hη, hH⟩

/-- Lower supercritical equilibrium branch `ρ_{κ,2}` (`m > 2`) across `[κ₃, κ₁]`. -/
def equilSuper2 (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  if κ < kappa2 d m then
    strictSupportProfile d m κ (capCMNorm d m (phiSuperBranch2 d m κ)) (phiSuperBranch2 d m κ) x₀
  else if κ < kappa1 d m then
    fullSupportProfile d m κ (fullSupportCMNorm d m (etaSuperBranch2 d m κ))
      (etaSuperBranch2 d m κ) x₀
  else uniformDensity d
/-- Definitional unfolding of `equilSuper2`. -/
theorem equilSuper2_def (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) :
    equilSuper2 d m κ x₀ =
      if κ < kappa2 d m then
        strictSupportProfile d m κ (capCMNorm d m (phiSuperBranch2 d m κ))
          (phiSuperBranch2 d m κ) x₀
      else if κ < kappa1 d m then
        fullSupportProfile d m κ (fullSupportCMNorm d m (etaSuperBranch2 d m κ))
          (etaSuperBranch2 d m κ) x₀
      else uniformDensity d := by rfl

/-- Euler–Lagrange constant `λ_{κ,2}` associated with `equilSuper2 d m κ x₀` (`m > 2`). -/
def lamSuper2 (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ < kappa2 d m then
    -(κ * capCMNorm d m (phiSuperBranch2 d m κ) * Real.cos (phiSuperBranch2 d m κ))
  else if κ < kappa1 d m then
    -(κ * fullSupportCMNorm d m (etaSuperBranch2 d m κ) * etaSuperBranch2 d m κ)
  else lambdaUni d m
/-- Definitional unfolding of `lamSuper2`. -/
theorem lamSuper2_def (d : ℕ) (m κ : ℝ) : lamSuper2 d m κ =
    if κ < kappa2 d m then
      -(κ * capCMNorm d m (phiSuperBranch2 d m κ) * Real.cos (phiSuperBranch2 d m κ))
    else if κ < kappa1 d m then
      -(κ * fullSupportCMNorm d m (etaSuperBranch2 d m κ) * etaSuperBranch2 d m κ)
    else lambdaUni d m := by rfl

/-- At `κ = kappa3 d m` (`2 ≤ d`, `2 < m`), the two supercritical branches coincide. -/
theorem equilSuper2_kappa3 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere d) :
    equilSuper2 d m (kappa3 d m) x₀ = equilSuper1 d m (kappa3 d m) x₀ := by
  rw [equilSuper2_def, ite_eq_left (kappa3_lt_kappa2 hd hm), phiSuperBranch2_kappa3,
    equilSuper1_def, phiSuperBranch1_kappa3]

/-- At `κ = kappa2 d m` (`2 ≤ d`, `2 < m`), `equilSuper2` equals both the `η = -1` and `φ = π`
boundary profiles. -/
theorem equilSuper2_kappa2 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere d) :
    equilSuper2 d m (kappa2 d m) x₀ =
        fullSupportProfile d m (kappa2 d m) (fullSupportCMNorm d m (-1)) (-1) x₀ ∧
      equilSuper2 d m (kappa2 d m) x₀ =
        strictSupportProfile d m (kappa2 d m) (capCMNorm d m Real.pi) Real.pi x₀ := by
  have hfs : equilSuper2 d m (kappa2 d m) x₀ =
      fullSupportProfile d m (kappa2 d m) (fullSupportCMNorm d m (-1)) (-1) x₀ := by
    rw [equilSuper2_def, ite_eq_right (lt_irrefl _), ite_eq_left (kappa2_lt_kappa1_of_two_lt hd hm),
      etaSuperBranch2_kappa2]
  exact ⟨hfs, hfs.trans
    (strictSupportProfile_pi_capCMNorm_eq_fullSupportProfile_neg_one d m _ x₀).symm⟩

/-- For `2 ≤ d`, `2 < m`, and `kappa3 d m ≤ κ`, `equilSuper2 d m κ x₀` is a canonical equilibrium
with Lagrange constant `lamSuper2 d m κ`. -/
theorem isCanonicalEquilibrium_equilSuper2 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m ≤ κ) (x₀ : UnitSphere d) :
    IsCanonicalEquilibrium d m κ (equilSuper2 d m κ x₀) (lamSuper2 d m κ) := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 < m := by linarith
  rw [equilSuper2_def, lamSuper2_def]; split_ifs with hk2 hk1
  · rcases eq_or_lt_of_le hκ with rfl | hgt
    · rw [phiSuperBranch2_kappa3]; simpa [neg_mul] using
        isCanonicalEquilibrium_strictSupport_of_bifurcationF hd1 hm1 (kappa3_pos hd hm)
          (criticalAngle_mem_Ioo hd hm) x₀ (by rw [kappa3_def, inv_inv])
    · obtain ⟨hφ, hF⟩ := phiSuperBranch2_spec hd hm ⟨hgt, hk2⟩; simpa [neg_mul] using
        isCanonicalEquilibrium_strictSupport_of_bifurcationF hd1 hm1 ((kappa3_pos hd hm).trans hgt)
          ⟨(criticalAngle_mem_Ioo hd hm).1.trans hφ.1, hφ.2⟩ x₀ hF.symm
  · rcases eq_or_lt_of_le (not_lt.mp hk2) with rfl | hgt2
    · rw [etaSuperBranch2_kappa2]; simpa [neg_mul] using
        isCanonicalEquilibrium_fullSupport_of_bifurcationH hd1 hm1 (kappa2_pos hd1 hm1) le_rfl x₀
          (by rw [kappa2_def, inv_inv])
    · obtain ⟨hη, hH⟩ := etaSuperBranch2_spec hd hm ⟨hgt2, hk1⟩; simpa [neg_mul] using
        isCanonicalEquilibrium_fullSupport_of_bifurcationH hd1 hm1 ((kappa2_pos hd1 hm1).trans hgt2)
          hη.le x₀ hH.symm
  · exact isCanonicalEquilibrium_uniformDensity d hm1 κ

private theorem bifurcationH_gt_inv_kappa1_of_two_lt {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 2 < m)
    (hη : η ≤ -1) : (kappa1 d m)⁻¹ < bifurcationH d m η := by
  have hmono := bifurcationH_strictMonoOn_of_two_lt hd hm
  exact (le_of_tendsto (tendsto_bifurcationH_atBot (by omega) (by linarith))
    (Eventually.mono (eventually_le_atBot (η - 1)) fun y hy ↦
      hmono.monotoneOn (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by linarith)) hy)).trans_lt
    (hmono (mem_Iic.mpr (by linarith)) hη (by linarith))

/-! ### 2. Supercritical Branch Asymptotics and Equilibrium Classifications -/

/-- As `κ → (kappa3 d m)⁺` (`2 ≤ d`, `2 < m`), `phiSuperBranch1 d m κ → criticalAngle d m`. -/
theorem tendsto_phiSuperBranch1_nhdsGT_kappa3 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (phiSuperBranch1 d m) (𝓝[>] (kappa3 d m)) (𝓝 (criticalAngle d m)) :=
  tendsto_inv_mono_left (strictMonoOn_bifurcationF_Icc_criticalAngle hd hm)
    (criticalAngle_mem_Ioo hd hm).1
    (by filter_upwards [self_mem_nhdsWithin] with κ hκ; exact phiSuperBranch1_spec hd hm hκ)
    fun y hy ↦ ((continuousAt_inv₀ (kappa3_pos hd hm).ne').tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by
        rw [kappa3_def, inv_inv]
        exact strictMonoOn_bifurcationF_Icc_criticalAngle hd hm ⟨hy.1, hy.2.le⟩
          ⟨(criticalAngle_mem_Ioo hd hm).1.le, le_rfl⟩ hy.2))

/-- As `κ → (kappa3 d m)⁺` (`2 ≤ d`, `2 < m`), `phiSuperBranch2 d m κ → criticalAngle d m`. -/
theorem tendsto_phiSuperBranch2_nhdsGT_kappa3 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (phiSuperBranch2 d m) (𝓝[>] (kappa3 d m)) (𝓝 (criticalAngle d m)) :=
  tendsto_inv_anti_right (strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm)
    (criticalAngle_mem_Ioo hd hm).2
    (by filter_upwards [Ioo_mem_nhdsGT (kappa3_lt_kappa2 hd hm)] with κ hκ
        exact phiSuperBranch2_spec hd hm hκ)
    fun y hy ↦ ((continuousAt_inv₀ (kappa3_pos hd hm).ne').tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by
        rw [kappa3_def, inv_inv]
        exact strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm
          ⟨le_rfl, (criticalAngle_mem_Ioo hd hm).2.le⟩ ⟨hy.1.le, hy.2⟩ hy.1))

/-- As `κ → (kappa2 d m)⁻` (`2 ≤ d`, `2 < m`), `phiSuperBranch2 d m κ → π`. -/
theorem tendsto_phiSuperBranch2_nhdsLT_kappa2 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (phiSuperBranch2 d m) (𝓝[<] (kappa2 d m)) (𝓝 Real.pi) :=
  tendsto_inv_anti_left (strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm)
    (criticalAngle_mem_Ioo hd hm).2
    (by filter_upwards [Ioo_mem_nhdsLT (kappa3_lt_kappa2 hd hm)] with κ hκ
        exact phiSuperBranch2_spec hd hm hκ)
    fun y hy ↦ ((continuousAt_inv₀ (kappa2_pos (by omega) (by linarith)).ne').tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by
        rw [← inv_bifurcationF_pi_eq_kappa2, inv_inv]
        exact strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm ⟨hy.1, hy.2.le⟩
          ⟨(criticalAngle_mem_Ioo hd hm).2.le, le_rfl⟩ hy.2))

/-- As `κ → (kappa2 d m)⁺` (`2 ≤ d`, `2 < m`), `etaSuperBranch2 d m κ → -1`. -/
theorem tendsto_etaSuperBranch2_nhdsGT_kappa2 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (etaSuperBranch2 d m) (𝓝[>] (kappa2 d m)) (𝓝 (-1)) := by
  have hmono := bifurcationH_strictMonoOn_of_two_lt hd hm
  rw [Metric.tendsto_nhds]; intro ε hε
  let y : ℝ := -1 - ε / 2; have hy : y < -1 := by dsimp [y]; linarith
  have hev : ∀ᶠ κ in 𝓝[>] (kappa2 d m), bifurcationH d m y < κ⁻¹ :=
    ((continuousAt_inv₀ (kappa2_pos (by omega) (by linarith)).ne').tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by
        rw [kappa2_def, inv_inv]; exact hmono hy.le le_rfl hy))
  filter_upwards [Ioo_mem_nhdsGT (kappa2_lt_kappa1_of_two_lt hd hm), hev] with κ hκ hgt
  obtain ⟨hη, hH⟩ := etaSuperBranch2_spec hd hm hκ
  have : y < etaSuperBranch2 d m κ := by
    by_contra! hle; exact not_le_of_gt (hH ▸ hgt) (hmono.monotoneOn hη.le hy.le hle)
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hη), neg_sub]; dsimp [y] at this; linarith

/-- As `κ → (kappa1 d m)⁻` (`2 ≤ d`, `2 < m`), `etaSuperBranch2 d m κ` diverges to `-∞`. -/
theorem tendsto_etaSuperBranch2_nhdsLT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (etaSuperBranch2 d m) (𝓝[<] (kappa1 d m)) atBot := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 < m := by linarith
  rw [tendsto_atBot]; intro M
  let M' := min M (-2); have hM' : M' < -1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hmono := bifurcationH_strictMonoOn_of_two_lt hd hm
  have hHM := bifurcationH_pos hd1 hm1 hM'.le
  have hlt : (bifurcationH d m M')⁻¹ < kappa1 d m :=
    (inv_lt_comm₀ (kappa1_pos d hm1) hHM).mp (bifurcationH_gt_inv_kappa1_of_two_lt hd hm hM'.le)
  have hgt : kappa2 d m < (bifurcationH d m M')⁻¹ :=
    kappa2_def d m ▸ inv_strictAnti₀ hHM (hmono hM'.le le_rfl hM')
  filter_upwards [Ioo_mem_nhdsLT hlt] with κ hκ
  obtain ⟨hη, hHκ⟩ := etaSuperBranch2_spec hd hm ⟨hgt.trans hκ.1, hκ.2⟩
  have hHlt : bifurcationH d m (etaSuperBranch2 d m κ) < bifurcationH d m M' :=
    hHκ ▸ (inv_lt_comm₀ ((kappa2_pos hd1 hm1).trans (hgt.trans hκ.1)) hHM).mpr hκ.1
  exact (by by_contra! hge; exact not_le_of_gt hHlt (hmono.monotoneOn hM'.le hη.le hge) :
    etaSuperBranch2 d m κ < M').le.trans (min_le_left _ _)

/-- As `κ → (kappa1 d m)⁻` (`2 ≤ d`, `2 < m`), the centre-of-mass norm of
`equilSuper2 d m κ x₀` converges to `0`. -/
theorem tendsto_cmNorm_equilSuper2_nhdsLT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere d) :
    Tendsto (fun κ ↦ ‖centerOfMass d (equilSuper2 d m κ x₀)‖) (𝓝[<] (kappa1 d m)) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 < m := by linarith
  refine ((tendsto_fullSupportCMNorm_atBot hd1 hm1).comp
    (tendsto_etaSuperBranch2_nhdsLT_kappa1 hd hm)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (kappa2_lt_kappa1_of_two_lt hd hm)] with κ hκ
  obtain ⟨hη, hH⟩ := etaSuperBranch2_spec hd hm hκ; dsimp only [Function.comp_def]
  rw [equilSuper2_def, ite_eq_right (not_lt.mpr hκ.1.le), ite_eq_left hκ.2,
    centerOfMass_fullSupport_of_bifurcationH hd1 hm1 ((kappa2_pos hd1 hm1).trans hκ.1)
      hη.le x₀ hH.symm, smul_norm_unitSphere (fullSupportCMNorm_pos d hm1 hη.le)]

private theorem etaSuperBranch2_ev_H {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    ∀ᶠ κ in 𝓝[<] (kappa1 d m), 0 < κ ∧ bifurcationH d m (etaSuperBranch2 d m κ) = κ⁻¹ := by
  filter_upwards [Ioo_mem_nhdsLT (kappa2_lt_kappa1_of_two_lt hd hm)] with κ hκ
  exact ⟨(kappa2_pos (by omega) (by linarith)).trans hκ.1, (etaSuperBranch2_spec hd hm hκ).2⟩

/-- As `κ → (kappa1 d m)⁻` (`2 ≤ d`, `2 < m`), `lamSuper2 d m κ → lambdaUni d m`. -/
theorem tendsto_lamSuper2_nhdsLT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (lamSuper2 d m) (𝓝[<] (kappa1 d m)) (𝓝 (lambdaUni d m)) := by
  refine ((fullSupport_tendsto_uniform_of_tendsto_atBot (by omega) (by linarith)
    (tendsto_etaSuperBranch2_nhdsLT_kappa1 hd hm) (etaSuperBranch2_ev_H hd hm)).1).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (kappa2_lt_kappa1_of_two_lt hd hm)] with κ hκ
  rw [lamSuper2_def, ite_eq_right (not_lt.mpr hκ.1.le), ite_eq_left hκ.2]

/-- Uniform convergence `equilSuper2 d m κ x₀ → uniformDensity d` as `κ → (kappa1 d m)⁻`
(`2 ≤ d`, `2 < m`). -/
theorem tendsto_equilSuper2_uniform_nhdsLT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere d) :
    ∀ ε > 0, ∀ᶠ κ in 𝓝[<] (kappa1 d m), ∀ x : UnitSphere d,
      |equilSuper2 d m κ x₀ x - uniformDensity d x| < ε := fun ε hε ↦ by
  filter_upwards [(fullSupport_tendsto_uniform_of_tendsto_atBot (by omega) (by linarith)
      (tendsto_etaSuperBranch2_nhdsLT_kappa1 hd hm) (etaSuperBranch2_ev_H hd hm)).2 x₀ ε hε,
    Ioo_mem_nhdsLT (kappa2_lt_kappa1_of_two_lt hd hm)] with κ hbd hκ x
  rw [equilSuper2_def, ite_eq_right (not_lt.mpr hκ.1.le), ite_eq_left hκ.2]; exact hbd x

/-- As `κ → +∞` (`2 ≤ d`, `2 < m`), `phiSuperBranch1 d m κ → 0`. -/
theorem tendsto_phiSuperBranch1_atTop {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (phiSuperBranch1 d m) atTop (𝓝 0) :=
  (tendsto_nhdsGT_zero_of_strictMono_F (by omega) (by linarith)
    ⟨(criticalAngle_mem_Ioo hd hm).1, (criticalAngle_mem_Ioo hd hm).2.le⟩
    (strictMonoOn_bifurcationF_Icc_criticalAngle hd hm)
    (fun _ hκ ↦ phiSuperBranch1_spec hd hm hκ)).mono_right nhdsWithin_le_nhds

/-- As `κ → +∞` (`2 ≤ d`, `2 < m`), `‖centerOfMass d (equilSuper1 d m κ x₀)‖ → 1`. -/
theorem tendsto_cmNorm_equilSuper1_atTop {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere d) :
    Tendsto (fun κ ↦ ‖centerOfMass d (equilSuper1 d m κ x₀)‖) atTop (𝓝 1) := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 < m := by linarith
  refine ((tendsto_capCMNorm_nhdsGT_zero d hm1).comp (tendsto_nhdsGT_zero_of_strictMono_F hd1 hm1
    ⟨(criticalAngle_mem_Ioo hd hm).1, (criticalAngle_mem_Ioo hd hm).2.le⟩
    (strictMonoOn_bifurcationF_Icc_criticalAngle hd hm)
    (fun _ hκ ↦ phiSuperBranch1_spec hd hm hκ))).congr' ?_
  filter_upwards [eventually_gt_atTop (kappa3 d m)] with κ hκ
  obtain ⟨hφ, hF⟩ := phiSuperBranch1_spec_ge hd hm hκ.le; dsimp only [Function.comp_def]
  rw [equilSuper1_def, centerOfMass_strictSupport_of_bifurcationF hd1 hm1
      ((kappa3_pos hd hm).trans hκ) hφ x₀ hF.symm, smul_norm_unitSphere (capCMNorm_pos d hm1 hφ)]

/-- Complete general-dimension classification of canonical equilibria for `2 ≤ d` and `2 < m`
across `(0, κ₃)`, `κ = κ₃`, `(κ₃, κ₂)`, `κ = κ₂`, `(κ₂, κ₁)`, and `[κ₁, +∞)`. -/
theorem thm_equilibria_general_dim {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere d) :
    kappa3 d m < kappa2 d m ∧ kappa2 d m < kappa1 d m ∧
      (∀ κ ∈ Ioo 0 (kappa3 d m), ∀ ρ lam,
        IsCanonicalEquilibrium d m κ ρ lam ↔ ρ = uniformDensity d ∧ lam = lambdaUni d m) ∧
      (∀ ρ lam, (IsCanonicalEquilibrium d m (kappa3 d m) ρ lam ∧ ρ ≠ uniformDensity d ∧
          centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
        ρ = equilSuper1 d m (kappa3 d m) x₀ ∧ lam = lamSuper1 d m (kappa3 d m)) ∧
      (∀ κ ∈ Ioo (kappa3 d m) (kappa2 d m),
        0 < phiSuperBranch1 d m κ ∧ phiSuperBranch1 d m κ < criticalAngle d m ∧
        criticalAngle d m < phiSuperBranch2 d m κ ∧ phiSuperBranch2 d m κ < Real.pi ∧
        equilSuper1 d m κ x₀ ≠ equilSuper2 d m κ x₀ ∧
        ∀ ρ lam, (IsCanonicalEquilibrium d m κ ρ lam ∧ ρ ≠ uniformDensity d ∧
            centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
          (ρ = equilSuper1 d m κ x₀ ∧ lam = lamSuper1 d m κ) ∨
          (ρ = equilSuper2 d m κ x₀ ∧ lam = lamSuper2 d m κ)) ∧
      (equilSuper1 d m (kappa2 d m) x₀ ≠ equilSuper2 d m (kappa2 d m) x₀ ∧
        tsupport (equilSuper1 d m (kappa2 d m) x₀) =
          closedCap x₀ (phiSuperBranch1 d m (kappa2 d m)) ∧
        tsupport (equilSuper2 d m (kappa2 d m) x₀) = univ ∧
        ∀ ρ lam, (IsCanonicalEquilibrium d m (kappa2 d m) ρ lam ∧ ρ ≠ uniformDensity d ∧
            centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
          (ρ = equilSuper1 d m (kappa2 d m) x₀ ∧ lam = lamSuper1 d m (kappa2 d m)) ∨
          (ρ = equilSuper2 d m (kappa2 d m) x₀ ∧ lam = lamSuper2 d m (kappa2 d m))) ∧
      (∀ κ ∈ Ioo (kappa2 d m) (kappa1 d m),
        equilSuper1 d m κ x₀ ≠ equilSuper2 d m κ x₀ ∧
        tsupport (equilSuper1 d m κ x₀) = closedCap x₀ (phiSuperBranch1 d m κ) ∧
        tsupport (equilSuper2 d m κ x₀) = univ ∧
        ∀ ρ lam, (IsCanonicalEquilibrium d m κ ρ lam ∧ ρ ≠ uniformDensity d ∧
            centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
          (ρ = equilSuper1 d m κ x₀ ∧ lam = lamSuper1 d m κ) ∨
          (ρ = equilSuper2 d m κ x₀ ∧ lam = lamSuper2 d m κ)) ∧
      (∀ κ ≥ kappa1 d m,
        tsupport (equilSuper1 d m κ x₀) = closedCap x₀ (phiSuperBranch1 d m κ) ∧
        ∀ ρ lam, (IsCanonicalEquilibrium d m κ ρ lam ∧ ρ ≠ uniformDensity d ∧
            centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
          ρ = equilSuper1 d m κ x₀ ∧ lam = lamSuper1 d m κ) := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 < m := by linarith
  have hk32 := kappa3_lt_kappa2 hd hm; have hk21 := kappa2_lt_kappa1_of_two_lt hd hm
  have hk3p := kappa3_pos hd hm; have hk2p := kappa2_pos hd1 hm1
  have hcrit := criticalAngle_mem_Ioo hd hm
  have hok : ∀ {κ lam s : ℝ} {ρ : UnitSphere d → ℝ}, 0 < κ → 0 < s →
      IsCanonicalEquilibrium d m κ ρ lam → centerOfMass d ρ = s • (x₀ : AmbientSpace d) →
      IsCanonicalEquilibrium d m κ ρ lam ∧ ρ ≠ uniformDensity d ∧
        centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d) :=
    fun hκ hs hce hcm ↦ ⟨hce, (canonicalEquilibrium_eq_uniformDensity_iff hd hm1 hκ hce).not.mpr
      (by rw [hcm]; exact smul_ne_zero hs.ne' (unitSphere_coe_ne_zero x₀)),
      by rw [hcm, smul_norm_unitSphere hs]⟩
  have h1ok : ∀ κ ≥ kappa3 d m, IsCanonicalEquilibrium d m κ (equilSuper1 d m κ x₀)
      (lamSuper1 d m κ) ∧ equilSuper1 d m κ x₀ ≠ uniformDensity d ∧
      centerOfMass d (equilSuper1 d m κ x₀) =
        ‖centerOfMass d (equilSuper1 d m κ x₀)‖ • (x₀ : AmbientSpace d) := fun κ hκ ↦ by
    obtain ⟨hφ, hF⟩ := phiSuperBranch1_spec_ge hd hm hκ
    exact hok (hk3p.trans_le hκ) (capCMNorm_pos d hm1 hφ)
      (isCanonicalEquilibrium_equilSuper1 hd hm hκ x₀) (by
        rw [equilSuper1_def]; exact centerOfMass_strictSupport_of_bifurcationF hd1 hm1
          (hk3p.trans_le hκ) hφ x₀ hF.symm)
  have h2ok : ∀ κ ∈ Ico (kappa3 d m) (kappa1 d m), IsCanonicalEquilibrium d m κ
      (equilSuper2 d m κ x₀) (lamSuper2 d m κ) ∧ equilSuper2 d m κ x₀ ≠ uniformDensity d ∧
      centerOfMass d (equilSuper2 d m κ x₀) =
        ‖centerOfMass d (equilSuper2 d m κ x₀)‖ • (x₀ : AmbientSpace d) := fun κ hκ ↦ by
    have hce := isCanonicalEquilibrium_equilSuper2 hd hm hκ.1 x₀
    rcases lt_or_ge κ (kappa2 d m) with hlt2 | hge2
    · obtain ⟨hφ, hF⟩ : phiSuperBranch2 d m κ ∈ Ioo 0 Real.pi ∧
          bifurcationF d m (phiSuperBranch2 d m κ) = κ⁻¹ := by
        rcases eq_or_lt_of_le hκ.1 with rfl | hgt3
        · rw [phiSuperBranch2_kappa3, kappa3_def, inv_inv]; exact ⟨hcrit, rfl⟩
        · obtain ⟨h, hF⟩ := phiSuperBranch2_spec hd hm ⟨hgt3, hlt2⟩
          exact ⟨⟨hcrit.1.trans h.1, h.2⟩, hF⟩
      exact hok (hk3p.trans_le hκ.1) (capCMNorm_pos d hm1 hφ) hce (by
        rw [equilSuper2_def, ite_eq_left hlt2]
        exact centerOfMass_strictSupport_of_bifurcationF hd1 hm1 (hk3p.trans_le hκ.1) hφ x₀ hF.symm)
    · obtain ⟨hη, hH⟩ : etaSuperBranch2 d m κ ≤ -1 ∧
          bifurcationH d m (etaSuperBranch2 d m κ) = κ⁻¹ := by
        rcases eq_or_lt_of_le hge2 with rfl | hgt2
        · rw [etaSuperBranch2_kappa2, kappa2_def, inv_inv]; exact ⟨le_rfl, rfl⟩
        · obtain ⟨h, hH⟩ := etaSuperBranch2_spec hd hm ⟨hgt2, hκ.2⟩; exact ⟨h.le, hH⟩
      exact hok (hk3p.trans_le hκ.1) (fullSupportCMNorm_pos d hm1 hη) hce (by
        rw [equilSuper2_def, ite_eq_right (not_lt.mpr hge2), ite_eq_left hκ.2]
        exact centerOfMass_fullSupport_of_bifurcationH hd1 hm1 (hk3p.trans_le hκ.1) hη x₀ hH.symm)
  have hts1 : ∀ κ ≥ kappa3 d m, tsupport (equilSuper1 d m κ x₀) =
      closedCap x₀ (phiSuperBranch1 d m κ) := fun κ hκ ↦ by
    obtain ⟨hφ, _⟩ := phiSuperBranch1_spec_ge hd hm hκ; rw [equilSuper1_def]
    exact tsupport_strictSupportProfile hd1 hm1 (hk3p.trans_le hκ) (capCMNorm_pos d hm1 hφ)
      ⟨hφ.1, hφ.2.le⟩ x₀
  have hne_of_univ : ∀ κ ≥ kappa3 d m, tsupport (equilSuper2 d m κ x₀) = univ →
      equilSuper1 d m κ x₀ ≠ equilSuper2 d m κ x₀ := fun κ hκ hts2 heq ↦ by
    have hmem : -x₀ ∈ closedCap x₀ (phiSuperBranch1 d m κ) := by
      rw [← hts1 κ hκ, heq, hts2]; exact mem_univ _
    rw [mem_closedCap, colatitude_neg_right] at hmem
    linarith [(phiSuperBranch1_spec_ge hd hm hκ).1.2]
  have hno_fs : ∀ κ ∈ Ioo 0 (kappa2 d m), ∀ η ≤ -1, bifurcationH d m η ≠ κ⁻¹ :=
    fun κ hκ η hη hH ↦ by
      have := (bifurcationH_strictMonoOn_of_two_lt hd hm).monotoneOn hη le_rfl hη
      have h2 := (inv_lt_inv₀ hk2p hκ.1).mpr hκ.2; rw [kappa2_def, inv_inv] at h2; linarith
  have hphi_lt_k2 : ∀ {κ φ : ℝ}, kappa2 d m ≤ κ → φ ∈ Ioo 0 Real.pi → bifurcationF d m φ = κ⁻¹ →
      φ = phiSuperBranch1 d m κ := fun {κ φ} hk2 hφ hF ↦
    phiSuperBranch1_unique hd hm (hk32.trans_le hk2) ⟨hφ.1, by
      by_contra! hge
      exact (existsUnique_phi_bifurcationF_of_kappa2_le hd hm hk2).2 φ ⟨hge, hφ.2⟩ hF⟩ hF
  refine ⟨hk32, hk21, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ hκ ρ lam
    refine ⟨fun hρ ↦ ?_, by rintro ⟨rfl, rfl⟩; exact isCanonicalEquilibrium_uniformDensity d hm1 κ⟩
    obtain ⟨u, hcm⟩ := align_cm ρ
    rcases (canonicalEquilibrium_params_iff hd hm1 hκ.1).mp ⟨hρ, hcm⟩ with
      ⟨rfl, rfl, _⟩ | ⟨η, hη, hH, _⟩ | ⟨φ, hφ, hF, _⟩
    · exact ⟨rfl, rfl⟩
    · exact (hno_fs κ ⟨hκ.1, hκ.2.trans hk32⟩ η hη hH).elim
    · have hle : bifurcationF d m φ ≤ (kappa3 d m)⁻¹ := by
        rw [kappa3_def, inv_inv]
        exact (eq_or_ne φ (criticalAngle d m)).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
          (bifurcationF_lt_of_ne_criticalAngle hd hm ⟨hφ.1.le, hφ.2.le⟩ hne).le
      linarith [(inv_lt_inv₀ hk3p hκ.1).mpr hκ.2]
  · intro ρ lam
    refine ⟨?_, by rintro ⟨rfl, rfl⟩; exact h1ok (kappa3 d m) le_rfl⟩
    rintro ⟨hρ, hne, hcm⟩
    rcases (canonicalEquilibrium_params_iff hd hm1 hk3p).mp ⟨hρ, hcm⟩ with
      ⟨rfl, _⟩ | ⟨η, hη, hH, _⟩ | ⟨φ, hφ, hF, _, rfl, rfl⟩
    · exact (hne rfl).elim
    · exact (hno_fs _ ⟨hk3p, hk32⟩ η hη hH).elim
    · have := (existsUnique_phi_bifurcationF_kappa3 hd hm).unique ⟨hφ, hF⟩
        ⟨hcrit, by rw [kappa3_def, inv_inv]⟩
      subst this; rw [equilSuper1_def, lamSuper1_def, phiSuperBranch1_kappa3]; exact ⟨rfl, rfl⟩
  · intro κ hκ
    obtain ⟨hφ₁, hF₁⟩ := phiSuperBranch1_spec hd hm hκ.1
    obtain ⟨hφ₂, hF₂⟩ := phiSuperBranch2_spec hd hm hκ
    have hκp := hk3p.trans hκ.1
    have hne : equilSuper1 d m κ x₀ ≠ equilSuper2 d m κ x₀ := fun heq ↦ by
      have h1 : ‖centerOfMass d (equilSuper1 d m κ x₀)‖ =
          capCMNorm d m (phiSuperBranch1 d m κ) := by
        rw [equilSuper1_def, centerOfMass_strictSupport_of_bifurcationF hd1 hm1 hκp
            ⟨hφ₁.1, hφ₁.2.trans hcrit.2⟩ x₀ hF₁.symm,
          smul_norm_unitSphere (capCMNorm_pos d hm1 ⟨hφ₁.1, hφ₁.2.trans hcrit.2⟩)]
      have h2 : ‖centerOfMass d (equilSuper2 d m κ x₀)‖ =
          capCMNorm d m (phiSuperBranch2 d m κ) := by
        rw [equilSuper2_def, ite_eq_left hκ.2, centerOfMass_strictSupport_of_bifurcationF hd1 hm1
            hκp ⟨hcrit.1.trans hφ₂.1, hφ₂.2⟩ x₀ hF₂.symm,
          smul_norm_unitSphere (capCMNorm_pos d hm1 ⟨hcrit.1.trans hφ₂.1, hφ₂.2⟩)]
      have hgt := lemma_capCMNorm_strictAntiOn hd1 hm1 ⟨hφ₁.1, hφ₁.2.trans hcrit.2⟩
        ⟨hcrit.1.trans hφ₂.1, hφ₂.2⟩ (hφ₁.2.trans hφ₂.1)
      rw [heq] at h1; linarith
    refine ⟨hφ₁.1, hφ₁.2, hφ₂.1, hφ₂.2, hne, fun ρ lam ↦ ⟨?_, by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1ok κ hκ.1.le
        · exact h2ok κ ⟨hκ.1.le, hκ.2.trans hk21⟩⟩⟩
    rintro ⟨hρ, hne_u, hcm⟩
    rcases (canonicalEquilibrium_params_iff hd hm1 hκp).mp ⟨hρ, hcm⟩ with
      ⟨rfl, _⟩ | ⟨η, hη, hH, _⟩ | ⟨φ, hφ, hF, _, rfl, rfl⟩
    · exact (hne_u rfl).elim
    · exact (hno_fs κ ⟨hκp, hκ.2⟩ η hη hH).elim
    · rcases (existsUnique_two_roots_bifurcationF_of_mem_Ioo hd hm hκ).2.2 φ hφ hF with h1 | h2
      · have := phiSuperBranch1_unique hd hm hκ.1 h1 hF; subst this; exact Or.inl ⟨rfl, rfl⟩
      · have := phiSuperBranch2_unique hd hm hκ h2 hF; subst this
        rw [equilSuper2_def, lamSuper2_def, ite_eq_left hκ.2, ite_eq_left hκ.2]
        exact Or.inr ⟨rfl, rfl⟩
  · have hts2 : tsupport (equilSuper2 d m (kappa2 d m) x₀) = univ := by
      rw [(equilSuper2_kappa2 hd hm x₀).1]
      exact tsupport_fullSupportProfile hd1 hm1 hk2p (fullSupportCMNorm_pos d hm1 le_rfl) le_rfl x₀
    refine ⟨hne_of_univ _ hk32.le hts2, hts1 _ hk32.le, hts2, fun ρ lam ↦ ⟨?_, by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1ok _ hk32.le
        · exact h2ok _ ⟨hk32.le, hk21⟩⟩⟩
    rintro ⟨hρ, hne_u, hcm⟩
    rcases (canonicalEquilibrium_params_iff hd hm1 hk2p).mp ⟨hρ, hcm⟩ with
      ⟨rfl, _⟩ | ⟨η, hη, hH, _, rfl, rfl⟩ | ⟨φ, hφ, hF, _, rfl, rfl⟩
    · exact (hne_u rfl).elim
    · have : η = -1 := (bifurcationH_strictMonoOn_of_two_lt hd hm).injOn hη le_rfl
        (hH.trans (by rw [kappa2_def, inv_inv]))
      subst this; rw [(equilSuper2_kappa2 hd hm x₀).1, lamSuper2_def, ite_eq_right (lt_irrefl _),
        ite_eq_left hk21, etaSuperBranch2_kappa2]; exact Or.inr ⟨rfl, rfl⟩
    · have := hphi_lt_k2 le_rfl hφ hF; subst this; exact Or.inl ⟨rfl, rfl⟩
  · intro κ hκ
    have hκp := hk2p.trans hκ.1; obtain ⟨hη, _⟩ := etaSuperBranch2_spec hd hm hκ
    have hts2 : tsupport (equilSuper2 d m κ x₀) = univ := by
      rw [equilSuper2_def, ite_eq_right (not_lt.mpr hκ.1.le), ite_eq_left hκ.2]
      exact tsupport_fullSupportProfile hd1 hm1 hκp (fullSupportCMNorm_pos d hm1 hη.le) hη.le x₀
    refine ⟨hne_of_univ κ (hk32.trans hκ.1).le hts2, hts1 κ (hk32.trans hκ.1).le, hts2,
      fun ρ lam ↦ ⟨?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                          · exact h1ok κ (hk32.trans hκ.1).le
                          · exact h2ok κ ⟨(hk32.trans hκ.1).le, hκ.2⟩⟩⟩
    rintro ⟨hρ, hne_u, hcm⟩
    rcases (canonicalEquilibrium_params_iff hd hm1 hκp).mp ⟨hρ, hcm⟩ with
      ⟨rfl, _⟩ | ⟨η', hη', hH', _, rfl, rfl⟩ | ⟨φ, hφ, hF, _, rfl, rfl⟩
    · exact (hne_u rfl).elim
    · have := etaSuperBranch2_unique hd hm hκ (lt_of_le_of_ne hη' fun heq ↦ by
        rw [heq] at hH'; have := (inv_lt_inv₀ hκp hk2p).mpr hκ.1
        rw [kappa2_def, inv_inv] at this; linarith) hH'
      subst this; rw [equilSuper2_def, lamSuper2_def, ite_eq_right (not_lt.mpr hκ.1.le),
        ite_eq_left hκ.2, ite_eq_right (not_lt.mpr hκ.1.le), ite_eq_left hκ.2]
      exact Or.inr ⟨rfl, rfl⟩
    · have := hphi_lt_k2 hκ.1.le hφ hF; subst this; exact Or.inl ⟨rfl, rfl⟩
  · intro κ hκ
    have hκp := (kappa1_pos d hm1).trans_le hκ
    refine ⟨hts1 κ ((hk32.trans hk21).trans_le hκ).le, fun ρ lam ↦
      ⟨?_, by rintro ⟨rfl, rfl⟩; exact h1ok κ ((hk32.trans hk21).trans_le hκ).le⟩⟩
    rintro ⟨hρ, hne_u, hcm⟩
    rcases (canonicalEquilibrium_params_iff hd hm1 hκp).mp ⟨hρ, hcm⟩ with
      ⟨rfl, _⟩ | ⟨η, hη, hH, _⟩ | ⟨φ, hφ, hF, _, rfl, rfl⟩
    · exact (hne_u rfl).elim
    · linarith [(inv_le_inv₀ hκp (kappa1_pos d hm1)).mpr hκ,
        bifurcationH_gt_inv_kappa1_of_two_lt hd hm hη]
    · have := hphi_lt_k2 (hk21.le.trans hκ) hφ hF; subst this; exact ⟨rfl, rfl⟩

/-- Dimension `d = 2` specialization of `thm_equilibria_general_dim` on `UnitSphere 2` for `2 < m`.
-/
theorem prop_bifurcation_dim_two {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2) :
    kappa3 2 m < kappa2 2 m ∧ kappa2 2 m < kappa1 2 m ∧
      (∀ κ ∈ Ioo 0 (kappa3 2 m), ∀ ρ lam,
        IsCanonicalEquilibrium 2 m κ ρ lam ↔ ρ = uniformDensity 2 ∧ lam = lambdaUni 2 m) ∧
      (∀ ρ lam, (IsCanonicalEquilibrium 2 m (kappa3 2 m) ρ lam ∧ ρ ≠ uniformDensity 2 ∧
          centerOfMass 2 ρ = ‖centerOfMass 2 ρ‖ • (x₀ : AmbientSpace 2)) ↔
        ρ = equilSuper1 2 m (kappa3 2 m) x₀ ∧ lam = lamSuper1 2 m (kappa3 2 m)) ∧
      (∀ κ ∈ Ioo (kappa3 2 m) (kappa2 2 m),
        0 < phiSuperBranch1 2 m κ ∧ phiSuperBranch1 2 m κ < criticalAngle 2 m ∧
        criticalAngle 2 m < phiSuperBranch2 2 m κ ∧ phiSuperBranch2 2 m κ < Real.pi ∧
        equilSuper1 2 m κ x₀ ≠ equilSuper2 2 m κ x₀ ∧
        ∀ ρ lam, (IsCanonicalEquilibrium 2 m κ ρ lam ∧ ρ ≠ uniformDensity 2 ∧
            centerOfMass 2 ρ = ‖centerOfMass 2 ρ‖ • (x₀ : AmbientSpace 2)) ↔
          (ρ = equilSuper1 2 m κ x₀ ∧ lam = lamSuper1 2 m κ) ∨
          (ρ = equilSuper2 2 m κ x₀ ∧ lam = lamSuper2 2 m κ)) ∧
      (equilSuper1 2 m (kappa2 2 m) x₀ ≠ equilSuper2 2 m (kappa2 2 m) x₀ ∧
        tsupport (equilSuper1 2 m (kappa2 2 m) x₀) =
          closedCap x₀ (phiSuperBranch1 2 m (kappa2 2 m)) ∧
        tsupport (equilSuper2 2 m (kappa2 2 m) x₀) = univ ∧
        ∀ ρ lam, (IsCanonicalEquilibrium 2 m (kappa2 2 m) ρ lam ∧ ρ ≠ uniformDensity 2 ∧
            centerOfMass 2 ρ = ‖centerOfMass 2 ρ‖ • (x₀ : AmbientSpace 2)) ↔
          (ρ = equilSuper1 2 m (kappa2 2 m) x₀ ∧ lam = lamSuper1 2 m (kappa2 2 m)) ∨
          (ρ = equilSuper2 2 m (kappa2 2 m) x₀ ∧ lam = lamSuper2 2 m (kappa2 2 m))) ∧
      (∀ κ ∈ Ioo (kappa2 2 m) (kappa1 2 m),
        equilSuper1 2 m κ x₀ ≠ equilSuper2 2 m κ x₀ ∧
        tsupport (equilSuper1 2 m κ x₀) = closedCap x₀ (phiSuperBranch1 2 m κ) ∧
        tsupport (equilSuper2 2 m κ x₀) = univ ∧
        ∀ ρ lam, (IsCanonicalEquilibrium 2 m κ ρ lam ∧ ρ ≠ uniformDensity 2 ∧
            centerOfMass 2 ρ = ‖centerOfMass 2 ρ‖ • (x₀ : AmbientSpace 2)) ↔
          (ρ = equilSuper1 2 m κ x₀ ∧ lam = lamSuper1 2 m κ) ∨
          (ρ = equilSuper2 2 m κ x₀ ∧ lam = lamSuper2 2 m κ)) ∧
      (∀ κ ≥ kappa1 2 m,
        tsupport (equilSuper1 2 m κ x₀) = closedCap x₀ (phiSuperBranch1 2 m κ) ∧
        ∀ ρ lam, (IsCanonicalEquilibrium 2 m κ ρ lam ∧ ρ ≠ uniformDensity 2 ∧
            centerOfMass 2 ρ = ‖centerOfMass 2 ρ‖ • (x₀ : AmbientSpace 2)) ↔
          ρ = equilSuper1 2 m κ x₀ ∧ lam = lamSuper1 2 m κ) :=
  thm_equilibria_general_dim le_rfl hm x₀

end Papers.arxiv_2608_26415
