module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yonghui Xia, Meirong Zhang, "A
   dynamical system framework yielding quantitative inverse spectral results for Sturm-Liouville
   operators", arXiv:2603.19824, https://arxiv.org/abs/2603.19824. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.EigenvalueDerivative
public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.WeakContinuity
public import PaperLib.Analysis.PlanarHamiltonian.DirichletHalfWave
public import PaperLib.MeasureTheory.Function.LpSmooth

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Inverse Optimization Spectral Problem and the Critical System

Formalization of Problem `(IOSP)`, existence of optimal potentials in `L^p([0, 1])` for all
`1 < p ≤ ∞`, explicit resolution in `L^∞([0, 1])` for constant priors, and the Euler–Lagrange
reduction to the nonlinear Schrödinger critical boundary-value problem for `1 < p < ∞`, proved
under standard Lean axioms.

## Main declarations

- **Canonical domain measure, constant priors, and Problem `(IOSP)`**:
  `Papers.arxiv_2603_19824.μ01`, `Papers.arxiv_2603_19824.μ01_def`,
  `Papers.arxiv_2603_19824.constPotential`, `Papers.arxiv_2603_19824.slConstraintSet`,
  `Papers.arxiv_2603_19824.IsIOSPSolution`,
  `Papers.arxiv_2603_19824.isIOSPSolution_iff_eq_of_eigenvalue_eq`.
- **Existence of optimal potentials (`1 < p ≤ ∞`) and `L^∞` characterization**:
  `Papers.arxiv_2603_19824.exists_isIOSPSolution`,
  `Papers.arxiv_2603_19824.exists_isIOSPSolution_ofReal`,
  `Papers.arxiv_2603_19824.isIOSPSolution_top_constPotential_iff`,
  `Papers.arxiv_2603_19824.norm_sub_of_isIOSPSolution_top`.
- **Lagrange multiplier reduction and critical equation (`1 < p < ∞`)**:
  `Papers.arxiv_2603_19824.IsCriticalSLSol`,
  `Papers.arxiv_2603_19824.exists_critical_slSol_of_isIOSPSolution`,
  `Papers.arxiv_2603_19824.exists_critical_halfWave_of_isIOSPSolution_const`,
  `Papers.arxiv_2603_19824.slDirichletEigenvalue_of_isDirichletHalfWaveOn`.

## Source correspondence

- Source file: `isp2603014_final_arxiv.tex` (`arXiv:2603.19824`).
- Section 1, `\eqref{s-l}` & `\eqref{youhua}` (lines 178–194): `slConstraintSet`,
  `IsIOSPSolution`.
- Section 2.1, existence theorem (lines 310–339, `\eqref{1.5}`–`\eqref{RT}`):
  `exists_isIOSPSolution`, `exists_isIOSPSolution_ofReal`.
- Section 2.2, `\eqref{phi}`–`\eqref{cri}` and critical-equation theorem (lines 343–415):
  `isIOSPSolution_iff_eq_of_eigenvalue_eq`, `IsCriticalSLSol`,
  `exists_critical_slSol_of_isIOSPSolution`,
  `exists_critical_halfWave_of_isIOSPSolution_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19824

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Domain Measure, Constant Potentials, and Problem `(IOSP)` -/

/-- Lebesgue measure restricted to the unit interval `[0, 1]`. -/
noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

theorem μ01_def : μ01 = volume.restrict (Icc (0 : ℝ) 1) := rfl

/-- Local `Fact` wrapper `volume (Icc (0 : ℝ) 1) < ∞` for `Lp` constructions on `[0, 1]`. -/
local instance instFactVolumeIccZeroOneLtTop : Fact (volume (Icc (0 : ℝ) 1) < ∞) :=
  ⟨measure_Icc_lt_top⟩

/-- Constant potential `x ↦ q₀` on `[0, 1]` viewed as an element of `L^p([0, 1])`. -/
noncomputable def constPotential (p : ℝ≥0∞) (q₀ : ℝ) : Lp ℝ p μ01 :=
  (memLp_const q₀).toLp (fun _ ↦ q₀)

theorem constPotential_def (p : ℝ≥0∞) (q₀ : ℝ) :
    constPotential p q₀ = (memLp_const q₀).toLp (fun _ ↦ q₀) := by rfl

/-- Almost-everywhere evaluation of `constPotential p q₀` on `[0, 1]`. -/
theorem constPotential_coeFn_ae (p : ℝ≥0∞) (q₀ : ℝ) :
    (constPotential p q₀ : ℝ → ℝ) =ᵐ[μ01] fun _ ↦ q₀ :=
  (memLp_const q₀).coeFn_toLp

/-- Every `L^p([0, 1])` potential (`1 ≤ p`) is integrable on `Icc 0 1`. -/
theorem integrableOn_Icc_of_lp {p : ℝ≥0∞} (hp : 1 ≤ p) (q : Lp ℝ p μ01) :
    IntegrableOn q (Icc (0 : ℝ) 1) :=
  (Lp.memLp q).integrable hp

/-- Dirichlet `m`-th eigenvalue of a constant potential `q₀` in `L^p([0, 1])`. -/
@[simp]
theorem slDirichletEigenvalue_constPotential (p : ℝ≥0∞) (q₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ODE.slDirichletEigenvalue (constPotential p q₀) 0 1 m = q₀ + ((m : ℝ) * Real.pi) ^ 2 := by
  rw [ODE.slDirichletEigenvalue_congr_ae (constPotential_coeFn_ae p q₀),
    ODE.slDirichletEigenvalue_const zero_lt_one hm q₀]
  ring

/-- Iso-spectral level set `{q ∈ L^p([0, 1]) | λ_m(q) = lamStar}` for the `m`-th Dirichlet
Sturm–Liouville eigenvalue on `[0, 1]`. -/
def slConstraintSet (p : ℝ≥0∞) (m : ℕ) (lamStar : ℝ) : Set (Lp ℝ p μ01) :=
  {q : Lp ℝ p μ01 | ODE.slDirichletEigenvalue q 0 1 m = lamStar}

theorem slConstraintSet_def (p : ℝ≥0∞) (m : ℕ) (lamStar : ℝ) :
    slConstraintSet p m lamStar =
      {q : Lp ℝ p μ01 | ODE.slDirichletEigenvalue q 0 1 m = lamStar} := by rfl

@[simp, grind =]
theorem mem_slConstraintSet_iff {p : ℝ≥0∞} {m : ℕ} {lamStar : ℝ} {q : Lp ℝ p μ01} :
    q ∈ slConstraintSet p m lamStar ↔ ODE.slDirichletEigenvalue q 0 1 m = lamStar := by
  rw [slConstraintSet_def]; rfl

/-- `IsIOSPSolution p m lamStar q₀ qHat` states that `qHat ∈ L^p([0, 1])` has `m`-th Dirichlet
eigenvalue `lamStar` and minimizes the `L^p` deviation `‖q - q₀‖` over all potentials `q` in
`L^p([0, 1])` with `λ_m(q) = lamStar`. -/
def IsIOSPSolution (p : ℝ≥0∞) (m : ℕ) (lamStar : ℝ) (q₀ qHat : Lp ℝ p μ01) : Prop :=
  qHat ∈ slConstraintSet p m lamStar ∧
    IsMinOn (fun q ↦ ‖q - q₀‖) (slConstraintSet p m lamStar) qHat

theorem isIOSPSolution_def (p : ℝ≥0∞) (m : ℕ) (lamStar : ℝ) (q₀ qHat : Lp ℝ p μ01) :
    IsIOSPSolution p m lamStar q₀ qHat =
      (qHat ∈ slConstraintSet p m lamStar ∧
        IsMinOn (fun q ↦ ‖q - q₀‖) (slConstraintSet p m lamStar) qHat) := by rfl

@[simp, grind =]
theorem isIOSPSolution_iff {p : ℝ≥0∞} {m : ℕ} {lamStar : ℝ} {q₀ qHat : Lp ℝ p μ01} :
    IsIOSPSolution p m lamStar q₀ qHat ↔
      ODE.slDirichletEigenvalue qHat 0 1 m = lamStar ∧
        ∀ q : Lp ℝ p μ01, ODE.slDirichletEigenvalue q 0 1 m = lamStar →
          ‖qHat - q₀‖ ≤ ‖q - q₀‖ := by
  rw [isIOSPSolution_def, mem_slConstraintSet_iff, isMinOn_iff]
  rfl

/-- Nonemptiness of the iso-spectral level set `slConstraintSet p m lamStar` for `1 ≤ p` and
`1 ≤ m`, witnessed by shifting `q₀` by a constant. -/
theorem slConstraintSet_nonempty (p : ℝ≥0∞) (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (lamStar : ℝ) (q₀ : Lp ℝ p μ01) : (slConstraintSet p m lamStar).Nonempty := by
  let c : ℝ := lamStar - ODE.slDirichletEigenvalue q₀ 0 1 m
  refine ⟨q₀ + constPotential p c, ?_⟩
  rw [mem_slConstraintSet_iff]
  have hae : ((q₀ + constPotential p c : Lp ℝ p μ01) : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 1)]
      fun x ↦ q₀ x + c := by
    rw [← μ01_def]
    filter_upwards [Lp.coeFn_add q₀ (constPotential p c), constPotential_coeFn_ae p c] with x hx hc
    rw [hx, Pi.add_apply, hc]
  rw [ODE.slDirichletEigenvalue_congr_ae hae,
    ODE.slDirichletEigenvalue_add_const zero_lt_one (integrableOn_Icc_of_lp hp q₀) hm c]
  dsimp [c]
  ring

/-- When the prior potential `q₀` already satisfies `λ_m(q₀) = lamStar`, `q₀` is the unique
minimizer of `‖q - q₀‖` on the iso-spectral level set. -/
theorem isIOSPSolution_iff_eq_of_eigenvalue_eq {p : ℝ≥0∞} (hp : 1 ≤ p) {m : ℕ} {lamStar : ℝ}
    {q₀ qHat : Lp ℝ p μ01} (hq₀ : ODE.slDirichletEigenvalue q₀ 0 1 m = lamStar) :
    IsIOSPSolution p m lamStar q₀ qHat ↔ qHat = q₀ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [isIOSPSolution_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle : ‖qHat - q₀‖ ≤ 0 := by simpa using hmin q₀ hq₀
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · subst h
    exact ⟨hq₀, fun q _ ↦ by simp⟩

/-! ### 2. Existence of Optimal Potentials (`1 < p ≤ ∞`) and `L^∞` Resolution -/

private lemma exists_isIOSPSolution_top {m : ℕ} (hm : 1 ≤ m) (lamStar : ℝ)
    (q₀ : Lp ℝ ∞ μ01) : ∃ qHat : Lp ℝ ∞ μ01, IsIOSPSolution ∞ m lamStar q₀ qHat := by
  let S := slConstraintSet ∞ m lamStar
  obtain ⟨q_init, hq_init⟩ := slConstraintSet_nonempty ∞ le_top hm lamStar q₀
  let R : ℝ := sInf ((fun q ↦ ‖q - q₀‖) '' S)
  have hS_ne : ((fun q ↦ ‖q - q₀‖) '' S).Nonempty := ⟨‖q_init - q₀‖, q_init, hq_init, rfl⟩
  have hbdd : BddBelow ((fun q ↦ ‖q - q₀‖) '' S) := ⟨0, by rintro _ ⟨q, _, rfl⟩; positivity⟩
  have hR_nonneg : 0 ≤ R := le_csInf hS_ne (by rintro _ ⟨q, _, rfl⟩; positivity)
  have hseq : ∀ n : ℕ, ∃ q ∈ S, ‖q - q₀‖ < R + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : R < R + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right R (by positivity)
    obtain ⟨_, ⟨q, hqS, rfl⟩, hqR⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨q, hqS, hqR⟩
  choose qn hqn_S hqn_norm using hseq
  let d2 : ℕ → Lp ℝ 2 μ01 := fun n ↦
    ((Lp.memLp (qn n - q₀)).mono_exponent le_top).toLp (⇑(qn n - q₀))
  have hd2_ae : ∀ n, (d2 n : ℝ → ℝ) =ᵐ[μ01] fun x ↦ (qn n - q₀ : Lp ℝ ∞ μ01) x :=
    fun n ↦ ((Lp.memLp (qn n - q₀)).mono_exponent le_top).coeFn_toLp
  have hd2_bound : ∀ n, ‖d2 n‖ ≤ R + 1 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hae : ∀ᵐ x ∂μ01, ‖(d2 n : ℝ → ℝ) x‖ ≤ R + 1 := by
      filter_upwards [hd2_ae n, Lp.ae_norm_le_norm_top (qn n - q₀)] with x hx htop
      rw [hx]
      exact htop.trans ((hqn_norm n).le.trans (by linarith))
    have hμ : volume.real (Icc (0 : ℝ) 1) = 1 := by
      rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero]
    have hle := MemLp.norm_toLp_le_measureReal_rpow_mul (p := 2) (μ := volume) (s := Icc (0 : ℝ) 1)
      (by simp) measure_Icc_lt_top.ne (Lp.memLp (d2 n)) (M := R + 1) hae
    have htoLp : (Lp.memLp (d2 n)).toLp (d2 n) = d2 n := by
      ext1; exact (Lp.memLp (d2 n)).coeFn_toLp
    rw [htoLp, hμ, Real.one_rpow, one_mul] at hle
    exact hle
  obtain ⟨d0, _, φ, hφ_mono, hφ_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hd2_bound
  have hd0_ae_le : ∀ k : ℕ, ∀ᵐ x ∂μ01, ‖(d0 : ℝ → ℝ) x‖ ≤ R + 1 / ((k : ℝ) + 1) := fun k ↦ by
    apply TauCeti.ae_norm_le_of_tendsto_toWeakSpace_Lp (u := fun j ↦ d2 (φ (j + k)))
    · intro j
      have hsub : k ≤ φ (j + k) := (Nat.le_add_left k j).trans (hφ_mono.id_le _)
      have hinv : 1 / ((φ (j + k) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hsub 1)
      filter_upwards [hd2_ae (φ (j + k)), Lp.ae_norm_le_norm_top (qn (φ (j + k)) - q₀)]
        with x hx htop
      rw [hx]
      exact htop.trans ((hqn_norm (φ (j + k))).le.trans (by linarith))
    · exact hφ_weak.comp (tendsto_add_atTop_nat k)
  have hd0_ae_R : ∀ᵐ x ∂μ01, ‖(d0 : ℝ → ℝ) x‖ ≤ R := by
    filter_upwards [ae_all_iff.mpr hd0_ae_le] with x hx
    have hlim : Tendsto (fun k : ℕ ↦ R + 1 / ((k : ℝ) + 1)) atTop (𝓝 R) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hx
  have hd0_memTop : MemLp d0 ∞ μ01 :=
    memLp_top_of_bound (Lp.memLp d0).aestronglyMeasurable R hd0_ae_R
  let qHat : Lp ℝ ∞ μ01 := q₀ + hd0_memTop.toLp d0
  have hqHat_sub_ae : ((qHat - q₀ : Lp ℝ ∞ μ01) : ℝ → ℝ) =ᵐ[μ01] d0 := by
    simpa [qHat] using hd0_memTop.coeFn_toLp
  have hnorm_le : ‖qHat - q₀‖ ≤ R := by
    refine Lp.norm_top_le_of_ae_bound hR_nonneg ?_
    filter_upwards [hqHat_sub_ae, hd0_ae_R] with x hx hR
    rwa [hx]
  let q0_2 : Lp ℝ 2 μ01 := ((Lp.memLp q₀).mono_exponent le_top).toLp q₀
  have hq0_2_ae : (q0_2 : ℝ → ℝ) =ᵐ[μ01] q₀ := ((Lp.memLp q₀).mono_exponent le_top).coeFn_toLp
  have hweak_sum : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Icc 0 1)))
      (q0_2 + d2 (φ j))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Icc 0 1))) (q0_2 + d0))) := by
    change Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 2 μ01) q0_2 +
      toWeakSpace ℝ (Lp ℝ 2 μ01) (d2 (φ j))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ01) q0_2 + toWeakSpace ℝ (Lp ℝ 2 μ01) d0))
    exact tendsto_const_nhds.add hφ_weak
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hev_lim := ODE.tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace
    (p := 2) (by norm_num : (1 : ℝ≥0∞) < 2) zero_lt_one hm hweak_sum
  have hev_seq : ∀ j, ODE.slDirichletEigenvalue (⇑(q0_2 + d2 (φ j))) 0 1 m = lamStar := fun j ↦ by
    have hae : ((q0_2 + d2 (φ j) : Lp ℝ 2 μ01) : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 1)]
        qn (φ j) := by
      rw [← μ01_def]
      filter_upwards [Lp.coeFn_add q0_2 (d2 (φ j)), hq0_2_ae, hd2_ae (φ j),
        Lp.coeFn_sub (qn (φ j)) q₀] with x hadd h0 hd hsub
      rw [hadd, Pi.add_apply, h0, hd, hsub, Pi.sub_apply, add_sub_cancel]
    rw [ODE.slDirichletEigenvalue_congr_ae hae]
    exact hqn_S (φ j)
  have hev_qHat_eq : ODE.slDirichletEigenvalue (⇑(q0_2 + d0)) 0 1 m =
      ODE.slDirichletEigenvalue qHat 0 1 m := by
    refine ODE.slDirichletEigenvalue_congr_ae ?_
    rw [← μ01_def]
    filter_upwards [Lp.coeFn_add q0_2 d0, hq0_2_ae, Lp.coeFn_add q₀ (hd0_memTop.toLp d0),
      hd0_memTop.coeFn_toLp] with x h1 h0 h2 hd
    rw [h1, Pi.add_apply, h0, h2, Pi.add_apply, hd]
  have hqHat_ev : ODE.slDirichletEigenvalue qHat 0 1 m = lamStar := by
    rw [← hev_qHat_eq]
    exact tendsto_nhds_unique (hev_lim.congr hev_seq) tendsto_const_nhds
  refine ⟨qHat, isIOSPSolution_iff.mpr ⟨hqHat_ev, fun q hq ↦ ?_⟩⟩
  exact hnorm_le.trans (csInf_le hbdd ⟨q, hq, rfl⟩)

/-- For every `1 < p ≤ ∞`, mode `m ≥ 1`, target eigenvalue `lamStar : ℝ`, and prior potential
`q₀ ∈ L^p([0, 1])`, there exists an optimal potential `qHat ∈ L^p([0, 1])` solving Problem
`(IOSP)`. -/
theorem exists_isIOSPSolution {p : ℝ≥0∞} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (lamStar : ℝ) (q₀ : Lp ℝ p μ01) :
    ∃ qHat : Lp ℝ p μ01, IsIOSPSolution p m lamStar q₀ qHat := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  by_cases hp_top : p = ∞
  · subst hp_top
    exact exists_isIOSPSolution_top hm lamStar q₀
  · obtain ⟨qHat, hmem, hmin⟩ :=
      ODE.exists_isMinOn_norm_sub_slDirichletEigenvalue_eq hp hp_top zero_lt_one hm lamStar q₀
    exact ⟨qHat, hmem, hmin⟩

/-- Real-exponent specialization (`1 < p < ∞`) of `exists_isIOSPSolution`. -/
theorem exists_isIOSPSolution_ofReal {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (lamStar : ℝ) (q₀ : Lp ℝ (ENNReal.ofReal p) μ01) :
    ∃ qHat : Lp ℝ (ENNReal.ofReal p) μ01,
      IsIOSPSolution (ENNReal.ofReal p) m lamStar q₀ qHat :=
  exists_isIOSPSolution ((ENNReal.one_lt_ofReal).mpr hp) hm lamStar q₀

private lemma ae_eq_of_ae_le_of_slDirichletEigenvalue_eq {m : ℕ} (hm : 1 ≤ m)
    {q₁ q₂ : Lp ℝ 1 μ01} (hle : (q₁ : ℝ → ℝ) ≤ᵐ[μ01] q₂)
    (hev : ODE.slDirichletEigenvalue q₁ 0 1 m = ODE.slDirichletEigenvalue q₂ 0 1 m) :
    (q₁ : ℝ → ℝ) =ᵐ[μ01] q₂ := by
  set lam := ODE.slDirichletEigenvalue q₁ 0 1 m
  let γ : ℝ → Lp ℝ 1 μ01 := fun t ↦ q₁ + t • (q₂ - q₁)
  have hγ_const : ∀ t ∈ Icc (0 : ℝ) 1, ODE.slDirichletEigenvalue (γ t) 0 1 m = lam :=
      fun t ht ↦ by
    have h1 : (q₁ : ℝ → ℝ) ≤ᵐ[μ01] γ t := by
      filter_upwards [Lp.coeFn_add q₁ (t • (q₂ - q₁)), Lp.coeFn_smul t (q₂ - q₁),
        Lp.coeFn_sub q₂ q₁, hle] with x hadd hsmul hsub hx
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul]
      nlinarith [ht.1]
    have h2 : (γ t : ℝ → ℝ) ≤ᵐ[μ01] q₂ := by
      filter_upwards [Lp.coeFn_add q₁ (t • (q₂ - q₁)), Lp.coeFn_smul t (q₂ - q₁),
        Lp.coeFn_sub q₂ q₁, hle] with x hadd hsmul hsub hx
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul]
      nlinarith [ht.2]
    exact le_antisymm
      ((ODE.slDirichletEigenvalue_mono_ae zero_lt_one (integrableOn_Icc_of_lp le_rfl (γ t))
        (integrableOn_Icc_of_lp le_rfl q₂) hm h2).trans_eq hev.symm)
      (ODE.slDirichletEigenvalue_mono_ae zero_lt_one (integrableOn_Icc_of_lp le_rfl q₁)
        (integrableOn_Icc_of_lp le_rfl (γ t)) hm h1)
  have hγ_deriv : HasDerivAt (fun t ↦ ODE.slDirichletEigenvalue (γ t) 0 1 m)
      (ODE.slEigenvalueFDeriv 1 0 1 m q₁ (q₂ - q₁)) 0 := by
    have hγ0 : γ 0 = q₁ := by simp [γ]
    have hf : HasFDerivAt (fun v : Lp ℝ 1 μ01 ↦ ODE.slDirichletEigenvalue v 0 1 m)
        (ODE.slEigenvalueFDeriv 1 0 1 m q₁) (γ 0) :=
      hγ0 ▸ ODE.hasFDerivAt_slDirichletEigenvalue_l1 zero_lt_one hm q₁
    have hg : HasDerivAt γ (q₂ - q₁) 0 := by
      simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const (q₂ - q₁) |>.const_add q₁
    exact hf.comp_hasDerivAt 0 hg
  have hderiv_zero : ODE.slEigenvalueFDeriv 1 0 1 m q₁ (q₂ - q₁) = 0 := by
    have hwithin : HasDerivWithinAt (fun t ↦ ODE.slDirichletEigenvalue (γ t) 0 1 m) 0
        (Icc 0 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) lam).congr
        (fun t ht ↦ hγ_const t ht) (hγ_const 0 ⟨le_rfl, zero_le_one⟩)
    exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _
      hγ_deriv.hasDerivWithinAt hwithin
  rw [ODE.slEigenvalueFDeriv_apply] at hderiv_zero
  let g : ℝ → ℝ := fun x ↦
    (ODE.slDirichletEigenfun q₁ 0 1 m x) ^ 2 * ((q₂ - q₁ : Lp ℝ 1 μ01) x)
  have hg_nonneg : 0 ≤ᵐ[μ01] g := by
    filter_upwards [Lp.coeFn_sub q₂ q₁, hle] with x hsub hx
    dsimp only [g]
    rw [hsub, Pi.sub_apply]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)
  have hg_int : Integrable g μ01 := by
    have hcont : ContinuousOn (fun x ↦ (ODE.slDirichletEigenfun q₁ 0 1 m x) ^ 2) (Icc 0 1) :=
      (ODE.continuousOn_slDirichletEigenfun zero_lt_one (integrableOn_Icc_of_lp le_rfl q₁)).pow 2
    exact (MeasureTheory.IntegrableOn.mul_continuousOn
      ((Lp.memLp (q₂ - q₁)).integrable le_rfl) hcont isCompact_Icc).congr_fun
      (fun x _ ↦ mul_comm _ _) measurableSet_Icc
  have hg_ae_zero : g =ᵐ[μ01] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hderiv_zero
  have hzeros_null : ∀ᵐ x ∂μ01, ODE.slDirichletEigenfun q₁ 0 1 m x ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    have hsub : {x | ¬ODE.slDirichletEigenfun q₁ 0 1 m x ≠ 0} ∩ Icc 0 1 ⊆
        {x ∈ Ioo 0 1 | ODE.slDirichletEigenfun q₁ 0 1 m x = 0} ∪ {0, 1} := by
      rintro x ⟨hz, hx⟩
      push Not at hz
      rcases eq_or_lt_of_le hx.1 with rfl | h0
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h1
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨⟨h0, h1⟩, hz⟩
    have hfin : ({x ∈ Ioo 0 1 | ODE.slDirichletEigenfun q₁ 0 1 m x = 0} ∪ {0, 1}).Finite := by
      rw [ODE.setOf_mem_Ioo_slDirichletEigenfun_eq_zero zero_lt_one
        (integrableOn_Icc_of_lp le_rfl q₁) hm]
      exact ((Set.finite_Ico 1 m).image _).union (by simp)
    exact measure_mono_null hsub (hfin.measure_zero volume)
  filter_upwards [hg_ae_zero, hzeros_null, Lp.coeFn_sub q₂ q₁] with x hgx hnz hsub
  dsimp [g] at hgx
  have hdiff_zero : ((q₂ - q₁ : Lp ℝ 1 μ01) x) = 0 :=
    (mul_eq_zero.mp hgx).resolve_left (pow_ne_zero 2 hnz)
  rw [hsub, Pi.sub_apply] at hdiff_zero
  linarith

/-- In `L^∞([0, 1])`, for any constant prior `q₀` and `1 ≤ m`, the unique solution of Problem
`(IOSP)` is the constant potential `q₀ + (lamStar - q₀ - m^2 π^2)`. -/
theorem isIOSPSolution_top_constPotential_iff (q₀ lamStar : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (qHat : Lp ℝ ∞ μ01) :
    IsIOSPSolution ∞ m lamStar (constPotential ∞ q₀) qHat ↔
      qHat = constPotential ∞ (lamStar - ((m : ℝ) * Real.pi) ^ 2) := by
  set cStar : ℝ := lamStar - ((m : ℝ) * Real.pi) ^ 2
  set qStar : Lp ℝ ∞ μ01 := constPotential ∞ cStar
  have hqStar_ev : ODE.slDirichletEigenvalue qStar 0 1 m = lamStar := by
    rw [slDirichletEigenvalue_constPotential ∞ cStar hm]
    dsimp [cStar]; ring
  have hqStar_diff_ae : ((qStar - constPotential ∞ q₀ : Lp ℝ ∞ μ01) : ℝ → ℝ) =ᵐ[μ01]
      fun _ ↦ cStar - q₀ := by
    filter_upwards [Lp.coeFn_sub qStar (constPotential ∞ q₀), constPotential_coeFn_ae ∞ cStar,
      constPotential_coeFn_ae ∞ q₀] with x hsub hc h0
    rw [hsub, Pi.sub_apply, hc, h0]
  have hqStar_norm_le : ‖qStar - constPotential ∞ q₀‖ ≤ |cStar - q₀| := by
    refine Lp.norm_top_le_of_ae_bound (abs_nonneg _) ?_
    filter_upwards [hqStar_diff_ae] with x hx
    rw [hx, Real.norm_eq_abs]
  have hlower : ∀ q : Lp ℝ ∞ μ01, ODE.slDirichletEigenvalue q 0 1 m = lamStar →
      |cStar - q₀| ≤ ‖q - constPotential ∞ q₀‖ := fun q hq_ev ↦ by
    set R := ‖q - constPotential ∞ q₀‖
    have hq_bounds : ∀ᵐ x ∂μ01, q₀ - R ≤ q x ∧ q x ≤ q₀ + R := by
      filter_upwards [Lp.ae_norm_le_norm_top (q - constPotential ∞ q₀),
        Lp.coeFn_sub q (constPotential ∞ q₀), constPotential_coeFn_ae ∞ q₀] with x hle hsub h0
      rw [hsub, Pi.sub_apply, h0, Real.norm_eq_abs, abs_le] at hle
      exact ⟨by linarith, by linarith⟩
    have hlow := ODE.slDirichletEigenvalue_mono_ae zero_lt_one
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (integrableOn_Icc_of_lp le_top q) hm
      (hq_bounds.mono fun _ h ↦ h.1)
    have hhigh := ODE.slDirichletEigenvalue_mono_ae zero_lt_one
      (integrableOn_Icc_of_lp le_top q) (integrableOn_const (hs := measure_Icc_lt_top.ne)) hm
      (hq_bounds.mono fun _ h ↦ h.2)
    rw [ODE.slDirichletEigenvalue_const zero_lt_one hm, hq_ev] at hlow hhigh
    have h1 : (m : ℝ) * Real.pi / (1 - 0) = (m : ℝ) * Real.pi := by ring
    rw [h1] at hlow hhigh
    exact abs_le.mpr ⟨by dsimp [cStar]; linarith, by dsimp [cStar]; linarith⟩
  refine ⟨fun hsol ↦ ?_, fun hEq ↦ ?_⟩
  · obtain ⟨hq_ev, hmin⟩ := isIOSPSolution_iff.mp hsol
    have hR_eq : ‖qHat - constPotential ∞ q₀‖ = |cStar - q₀| :=
      le_antisymm ((hmin qStar hqStar_ev).trans hqStar_norm_le) (hlower qHat hq_ev)
    have hbounds : ∀ᵐ x ∂μ01, q₀ - |cStar - q₀| ≤ qHat x ∧ qHat x ≤ q₀ + |cStar - q₀| := by
      filter_upwards [Lp.ae_norm_le_norm_top (qHat - constPotential ∞ q₀),
        Lp.coeFn_sub qHat (constPotential ∞ q₀), constPotential_coeFn_ae ∞ q₀] with x hle hsub h0
      rw [hsub, Pi.sub_apply, h0, Real.norm_eq_abs, hR_eq, abs_le] at hle
      exact ⟨by linarith, by linarith⟩
    let qHat1 : Lp ℝ 1 μ01 := ((Lp.memLp qHat).mono_exponent le_top).toLp qHat
    let qStar1 : Lp ℝ 1 μ01 := constPotential 1 cStar
    have hqHat1_ae : (qHat1 : ℝ → ℝ) =ᵐ[μ01] qHat :=
      ((Lp.memLp qHat).mono_exponent le_top).coeFn_toLp
    have hqStar1_ae : (qStar1 : ℝ → ℝ) =ᵐ[μ01] qStar :=
      (constPotential_coeFn_ae 1 cStar).trans (constPotential_coeFn_ae ∞ cStar).symm
    have h1_ev : ODE.slDirichletEigenvalue qHat1 0 1 m =
        ODE.slDirichletEigenvalue qStar1 0 1 m := by
      rw [ODE.slDirichletEigenvalue_congr_ae hqHat1_ae, hq_ev,
        ODE.slDirichletEigenvalue_congr_ae hqStar1_ae, hqStar_ev]
    ext1
    rcases le_or_gt q₀ cStar with hle_c | hgt_c
    · have hle1 : (qHat1 : ℝ → ℝ) ≤ᵐ[μ01] qStar1 := by
        filter_upwards [hqHat1_ae, constPotential_coeFn_ae 1 cStar, hbounds] with x hq1 hs1 hb
        rw [hq1, hs1]
        have habs : |cStar - q₀| = cStar - q₀ := abs_of_nonneg (sub_nonneg.mpr hle_c)
        linarith [hb.2]
      exact hqHat1_ae.symm.trans ((ae_eq_of_ae_le_of_slDirichletEigenvalue_eq hm hle1 h1_ev).trans
        hqStar1_ae)
    · have hle1 : (qStar1 : ℝ → ℝ) ≤ᵐ[μ01] qHat1 := by
        filter_upwards [hqHat1_ae, constPotential_coeFn_ae 1 cStar, hbounds] with x hq1 hs1 hb
        rw [hq1, hs1]
        have habs : |cStar - q₀| = -(cStar - q₀) := abs_of_neg (sub_neg.mpr hgt_c)
        linarith [hb.1]
      exact hqHat1_ae.symm.trans
        ((ae_eq_of_ae_le_of_slDirichletEigenvalue_eq hm hle1 h1_ev.symm).symm.trans hqStar1_ae)
  · subst hEq
    exact isIOSPSolution_iff.mpr ⟨hqStar_ev, fun q hq ↦ hqStar_norm_le.trans (hlower q hq)⟩

/-- Exact `L^∞([0, 1])` optimal deviation norm `|(lamStar - q₀) - m^2 π^2|` for Problem `(IOSP)`
with constant prior `q₀`. -/
theorem norm_sub_of_isIOSPSolution_top {q₀ lamStar : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {qHat : Lp ℝ ∞ μ01} (hsol : IsIOSPSolution ∞ m lamStar (constPotential ∞ q₀) qHat) :
    ‖qHat - constPotential ∞ q₀‖ = |(lamStar - q₀) - ((m : ℝ) * Real.pi) ^ 2| := by
  rw [(isIOSPSolution_top_constPotential_iff q₀ lamStar hm qHat).mp hsol]
  set d : ℝ := (lamStar - q₀) - ((m : ℝ) * Real.pi) ^ 2
  have hdiff_ae :
      ((constPotential ∞ (lamStar - ((m : ℝ) * Real.pi) ^ 2) - constPotential ∞ q₀ :
        Lp ℝ ∞ μ01) : ℝ → ℝ) =ᵐ[μ01] fun _ ↦ d := by
    filter_upwards [Lp.coeFn_sub (constPotential ∞ (lamStar - ((m : ℝ) * Real.pi) ^ 2))
      (constPotential ∞ q₀), constPotential_coeFn_ae ∞ (lamStar - ((m : ℝ) * Real.pi) ^ 2),
      constPotential_coeFn_ae ∞ q₀] with x hsub hc h0
    rw [hsub, Pi.sub_apply, hc, h0]; dsimp [d]; ring
  refine le_antisymm ?_ ?_
  · refine Lp.norm_top_le_of_ae_bound (abs_nonneg d) ?_
    filter_upwards [hdiff_ae] with x hx
    rw [hx, Real.norm_eq_abs]
  · by_contra! hlt
    have hae_false : ∀ᵐ _ : ℝ ∂μ01, False := by
      filter_upwards [hdiff_ae, Lp.ae_norm_le_norm_top
        (constPotential ∞ (lamStar - ((m : ℝ) * Real.pi) ^ 2) - constPotential ∞ q₀)]
        with x hx htop
      rw [hx, Real.norm_eq_abs] at htop
      linarith
    have hzero : μ01 univ = 0 := by simpa using ae_iff.mp hae_false
    rw [Measure.restrict_apply_univ, Real.volume_Icc] at hzero
    norm_num at hzero

/-! ### 3. Euler–Lagrange Multiplier Reduction and the Critical Equation (`1 < p < ∞`) -/

/-- `IsCriticalSLSol p m lamStar q₀ qHat ε u u'` packages the Lagrange-multiplier critical system:
`ε ∈ {1, -1}`, `u` is a positive scalar multiple of the `m`-th Dirichlet eigenfunction of `qHat` on
`[0, 1]`, `qHat - q₀` satisfies the dual-power relations `φ_p(qHat - q₀) = ε u²` and
`qHat - q₀ = ε |u|^{2p^* - 2}` almost everywhere, and `(u, u')` solves the nonlinear Schrödinger
critical boundary-value problem `-u'' + q₀ u + ε φ_{2p^*}(u) = lamStar u`, `u(0) = u(1) = 0`. -/
def IsCriticalSLSol (p : ℝ) (m : ℕ) (lamStar : ℝ)
    (q₀ qHat : Lp ℝ (ENNReal.ofReal p) μ01) (ε : ℝ) (u u' : ℝ → ℝ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
    (∃ scale : ℝ, 0 < scale ∧
      EqOn u (fun x ↦ scale * ODE.slDirichletEigenfun qHat 0 1 m x) (Icc 0 1) ∧
      EqOn u' (fun x ↦ scale * ODE.slDirichletEigenfunDeriv qHat 0 1 m x) (Icc 0 1)) ∧
    ((fun x ↦ Real.lpDualPower p (qHat x - q₀ x)) =ᵐ[μ01] fun x ↦ ε * (u x) ^ 2) ∧
    ((fun x ↦ qHat x - q₀ x) =ᵐ[μ01] fun x ↦ ε * |u x| ^ (2 * p.conjExponent - 2)) ∧
    ODE.IsCaratheodorySLSolOn (fun x ↦ q₀ x + ε * |u x| ^ (2 * p.conjExponent - 2))
      lamStar 0 1 u u' ∧
    u 0 = 0 ∧ u 1 = 0

theorem isCriticalSLSol_def (p : ℝ) (m : ℕ) (lamStar : ℝ)
    (q₀ qHat : Lp ℝ (ENNReal.ofReal p) μ01) (ε : ℝ) (u u' : ℝ → ℝ) :
    IsCriticalSLSol p m lamStar q₀ qHat ε u u' =
      ((ε = 1 ∨ ε = -1) ∧
        (∃ scale : ℝ, 0 < scale ∧
          EqOn u (fun x ↦ scale * ODE.slDirichletEigenfun qHat 0 1 m x) (Icc 0 1) ∧
          EqOn u' (fun x ↦ scale * ODE.slDirichletEigenfunDeriv qHat 0 1 m x) (Icc 0 1)) ∧
        ((fun x ↦ Real.lpDualPower p (qHat x - q₀ x)) =ᵐ[μ01] fun x ↦ ε * (u x) ^ 2) ∧
        ((fun x ↦ qHat x - q₀ x) =ᵐ[μ01] fun x ↦ ε * |u x| ^ (2 * p.conjExponent - 2)) ∧
        ODE.IsCaratheodorySLSolOn (fun x ↦ q₀ x + ε * |u x| ^ (2 * p.conjExponent - 2))
          lamStar 0 1 u u' ∧
        u 0 = 0 ∧ u 1 = 0) := by rfl

/-- Critical equation for Problem `(IOSP)`: for `1 < p < ∞`, `1 ≤ m`, and any prior
`q₀ ∈ L^p([0, 1])` with `λ_m(q₀) ≠ lamStar`, every optimal potential `qHat` solving Problem
`(IOSP)` admits a sign `ε ∈ {1, -1}` and scaled eigenfunction pair `(u_m, u_m')` satisfying
`IsCriticalSLSol`. -/
theorem exists_critical_slSol_of_isIOSPSolution {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {lamStar : ℝ} {q₀ qHat : Lp ℝ (ENNReal.ofReal p) μ01}
    (hne_ev : ODE.slDirichletEigenvalue q₀ 0 1 m ≠ lamStar)
    (hsol : IsIOSPSolution (ENNReal.ofReal p) m lamStar q₀ qHat) :
    ∃ (ε : ℝ) (u u' : ℝ → ℝ), IsCriticalSLSol p m lamStar q₀ qHat ε u u' := by
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let q' : ℝ≥0∞ := ENNReal.ofReal p.conjExponent
  have hpq_real : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp1_le : 1 ≤ p' := ENNReal.one_le_ofReal.mpr hp.le
  have hp1 : Fact (1 ≤ p') := ⟨hp1_le⟩
  have hq1 : Fact (1 ≤ q') := ⟨ENNReal.one_le_ofReal.mpr hpq_real.symm.lt.le⟩
  have hpq : p'.HolderConjugate q' := by
    rw [ENNReal.holderConjugate_iff]
    dsimp [p', q']
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos hpq_real.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr (by positivity))
        (inv_nonneg.mpr hpq_real.symm.pos.le),
      hpq_real.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hp'_gt : 1 < p' := ENNReal.one_lt_ofReal.mpr hp
  have hp'_top : p' ≠ ∞ := ENNReal.ofReal_ne_top
  have hp'_toReal : p'.toReal = p := ENNReal.toReal_ofReal (by positivity)
  have hq'_toReal : q'.toReal = p.conjExponent :=
    ENNReal.toReal_ofReal hpq_real.symm.pos.le
  obtain ⟨hqHat_ev, hmin_raw⟩ := isIOSPSolution_iff.mp hsol
  have hq_ne : qHat ≠ q₀ := fun h ↦ hne_ev (by rw [← h, hqHat_ev])
  let Em : ℝ → ℝ := ODE.slDirichletEigenfun qHat 0 1 m
  let Em' : ℝ → ℝ := ODE.slDirichletEigenfunDeriv qHat 0 1 m
  let K : ℝ → ℝ := fun x ↦ (Em x) ^ 2
  have hEm_cont : ContinuousOn Em (Icc 0 1) :=
    ODE.continuousOn_slDirichletEigenfun zero_lt_one (integrableOn_Icc_of_lp hp1_le qHat)
  have hK_cont : ContinuousOn K (Icc 0 1) := hEm_cont.pow 2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont
  have hK_memLp : MemLp K q' μ01 := by
    refine MemLp.of_bound (hK_cont.aestronglyMeasurable measurableSet_Icc) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hM x hx
  have hmin : IsMinOn (fun u : Lp ℝ p' μ01 ↦ ‖u - q₀‖)
      {u | ODE.slDirichletEigenvalue u 0 1 m = ODE.slDirichletEigenvalue qHat 0 1 m} qHat := by
    intro u hu
    rw [Set.mem_ofPred_eq, hqHat_ev] at hu
    exact hmin_raw u hu
  obtain ⟨c, hc_ne, -, hae_dual, hae_inv⟩ :=
    MeasureTheory.Lp.exists_multiplier_of_isMinOn_norm_sub (p := p') (q := q')
      hp'_gt hp'_top hq_ne hK_memLp
      (fun h ↦ ODE.slEigenvalueFDeriv_apply p' 0 1 m qHat h)
      (ODE.hasStrictFDerivAt_slDirichletEigenvalue_lp p' zero_lt_one hm qHat)
      (ODE.slEigenvalueFDeriv_ne_zero p' zero_lt_one qHat) hmin
  have hnorm_pos : 0 < ‖qHat - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne)
  set cTilde : ℝ := ‖qHat - q₀‖ ^ (p - 1) * c
  have hcTilde_ne : cTilde ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hnorm_pos _).ne' hc_ne
  set ε : ℝ := if 0 < cTilde then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by
    dsimp [ε]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hcTilde_eq : cTilde = ε * |cTilde| := by
    dsimp [ε]
    split_ifs with hpos
    · rw [abs_of_pos hpos, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hcTilde_ne)]; ring
  set scale : ℝ := Real.sqrt |cTilde|
  have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (abs_pos.mpr hcTilde_ne)
  let u : ℝ → ℝ := fun x ↦ scale * Em x
  let u' : ℝ → ℝ := fun x ↦ scale * Em' x
  have hu_sq : ∀ x, cTilde * K x = ε * (u x) ^ 2 := fun x ↦ by
    dsimp only [u, K, scale]
    calc cTilde * Em x ^ 2 = (ε * |cTilde|) * Em x ^ 2 := by rw [← hcTilde_eq]
      _ = ε * ((Real.sqrt |cTilde|) ^ 2 * Em x ^ 2) := by
          rw [Real.sq_sqrt (abs_nonneg cTilde), mul_assoc]
      _ = ε * (Real.sqrt |cTilde| * Em x) ^ 2 := by rw [mul_pow]
  have hae_dual' : (fun x ↦ Real.lpDualPower p (qHat x - q₀ x)) =ᵐ[μ01] fun x ↦ ε * (u x) ^ 2 := by
    filter_upwards [hae_dual] with x hx
    rw [hp'_toReal] at hx
    have hmul : ‖qHat - q₀‖ ^ (p - 1) * ‖qHat - q₀‖ ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hnorm_pos, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
    calc Real.lpDualPower p (qHat x - q₀ x)
        = ‖qHat - q₀‖ ^ (p - 1) *
            (‖qHat - q₀‖ ^ (1 - p) * Real.lpDualPower p (qHat x - q₀ x)) := by
          rw [← mul_assoc, hmul, one_mul]
      _ = ‖qHat - q₀‖ ^ (p - 1) * (c * K x) := by rw [hx]
      _ = cTilde * K x := by dsimp [cTilde]; ring
      _ = ε * (u x) ^ 2 := hu_sq x
  have hae_inv' : (fun x ↦ qHat x - q₀ x) =ᵐ[μ01]
      fun x ↦ ε * |u x| ^ (2 * p.conjExponent - 2) := by
    filter_upwards [hae_inv] with x hx
    rw [hp'_toReal, hq'_toReal] at hx
    have harg : ‖qHat - q₀‖ ^ (p - 1) * c * K x = ε * (u x) ^ 2 := by
      simpa [cTilde, mul_assoc] using hu_sq x
    rw [hx, harg, Real.lpDualPower_mul]
    have hε_dual : Real.lpDualPower p.conjExponent ε = ε := by
      rcases hε_cases with h1 | h1 <;> simp [h1, Real.lpDualPower_apply]
    have hu2_dual : Real.lpDualPower p.conjExponent ((u x) ^ 2) =
        |u x| ^ (2 * p.conjExponent - 2) := by
      rw [Real.lpDualPower_of_nonneg hpq_real.symm.lt (sq_nonneg (u x)), ← sq_abs]
      by_cases hux : u x = 0
      · rw [hux]
        have hpos1 : 0 < p.conjExponent - 1 := sub_pos.mpr hpq_real.symm.lt
        have hpos2 : 0 < 2 * p.conjExponent - 2 := by linarith
        simp [Real.zero_rpow hpos1.ne', Real.zero_rpow hpos2.ne']
      · have habs : 0 < |u x| := abs_pos.mpr hux
        rw [show (|u x| ^ 2 : ℝ) = |u x| ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul habs.le, show 2 * (p.conjExponent - 1) = 2 * p.conjExponent - 2 by ring]
    rw [hε_dual, hu2_dual]
  have hsol_Em : ODE.IsCaratheodorySLSolOn qHat lamStar 0 1 Em Em' := by
    rw [← hqHat_ev]
    exact ODE.isCaratheodorySLSolOn_slDirichletEigenfun zero_lt_one
      (integrableOn_Icc_of_lp hp1_le qHat)
  have hsol_u : ODE.IsCaratheodorySLSolOn
      (fun x ↦ q₀ x + ε * |u x| ^ (2 * p.conjExponent - 2)) lamStar 0 1 u u' := by
    refine (hsol_Em.const_mul scale).congr ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    filter_upwards [hae_inv'] with x hx
    linarith
  refine ⟨ε, u, u', ?_⟩
  rw [isCriticalSLSol_def]
  exact ⟨hε_cases, ⟨scale, hscale_pos, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, hae_dual', hae_inv',
    hsol_u, by simp [u, Em], by simp [u, Em,
      ODE.slDirichletEigenfun_right zero_lt_one (integrableOn_Icc_of_lp hp1_le qHat) hm]⟩

/-- For a constant prior potential `q₀`, the scaled critical eigenfunction `u_m` of Problem
`(IOSP)` (`1 < p < ∞`, `lamStar ≠ q₀ + m^2 π^2`) upgrades to a classical `C²` Dirichlet half-wave
`ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p^* - 1) 0 1 m u_m` with `u_m'(0) > 0`. -/
theorem exists_critical_halfWave_of_isIOSPSolution_const {p : ℝ} (hp : 1 < p) {m : ℕ}
    (hm : 1 ≤ m) {q₀ lamStar : ℝ} (hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2)
    {qHat : Lp ℝ (ENNReal.ofReal p) μ01}
    (hsol : IsIOSPSolution (ENNReal.ofReal p) m lamStar
      (constPotential (ENNReal.ofReal p) q₀) qHat) :
    ∃ (ε : ℝ) (u : ℝ → ℝ),
      (ε = 1 ∨ ε = -1) ∧
      0 < derivWithin u (Icc 0 1) 0 ∧
      ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u ∧
      ((fun x ↦ qHat x - q₀) =ᵐ[μ01] fun x ↦ ε * |u x| ^ (2 * p.conjExponent - 2)) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hne_ev :
      ODE.slDirichletEigenvalue (constPotential (ENNReal.ofReal p) q₀) 0 1 m ≠ lamStar := by
    rw [slDirichletEigenvalue_constPotential _ q₀ hm]
    exact hne.symm
  obtain ⟨ε, u, u', hcrit⟩ := exists_critical_slSol_of_isIOSPSolution hp hm hne_ev hsol
  rw [isCriticalSLSol_def] at hcrit
  obtain ⟨hε, ⟨scale, hscale_pos, hu_eq, hu'_eq⟩, -, hae_inv, hsol_u, hu0, hu1⟩ := hcrit
  have hp1_le : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hpow_pos : 0 < 2 * p.conjExponent - 2 := by linarith [hpq.symm.lt]
  have hu_cont : ContinuousOn u (Icc 0 1) := hsol_u.continuousOn_left
  let qEff : ℝ → ℝ := fun x ↦ q₀ + ε * |u x| ^ (2 * p.conjExponent - 2)
  have hqEff_cont : ContinuousOn qEff (Icc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul
      (hu_cont.abs.rpow_const fun _ _ ↦ Or.inr hpow_pos.le))
  have hsol_eff : ODE.IsCaratheodorySLSolOn qEff lamStar 0 1 u u' := by
    refine hsol_u.congr ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    filter_upwards [constPotential_coeFn_ae (ENNReal.ofReal p) q₀] with x hx
    dsimp [qEff]; rw [hx]
  have hcd : ContDiffOn ℝ 2 u (Icc 0 1) := hsol_eff.contDiffOn_two zero_lt_one hqEff_cont
  have hode_char := (ODE.isCaratheodorySLSolOn_iff_contDiffOn_two zero_lt_one hqEff_cont).mp
    hsol_eff
  have hode : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (deriv u) x = ODE.planarForceQ (lamStar - q₀) ε (2 * p.conjExponent - 1) (u x) := by
    intro x hx
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdu_ev : deriv u =ᶠ[𝓝 x] u' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2),
        hode_char.2.1 y (Ioo_subset_Icc_self hy)]
    rw [hdu_ev.deriv_eq, ← derivWithin_of_mem_nhds hnhds,
      hode_char.2.2 x (Ioo_subset_Icc_self hx)]
    simp only [qEff, ODE.planarForceQ_apply, ODE.signedPow_apply,
      show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring]
    ring
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hdu0_pos : 0 < derivWithin u (Icc 0 1) 0 := by
    rw [hode_char.2.1 0 h0_mem, hu'_eq h0_mem]
    exact mul_pos hscale_pos
      (ODE.slDirichletEigenfunDeriv_left_pos zero_lt_one (integrableOn_Icc_of_lp hp1_le qHat))
  have hnot_zero : ¬ EqOn u 0 (Icc 0 1) := by
    intro h0
    have hd0 : derivWithin u (Icc 0 1) 0 = 0 := by
      have hw : HasDerivWithinAt u 0 (Icc 0 1) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).congr h0 (h0 h0_mem)
      exact hw.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0_mem)
    linarith
  have hzeros_eq : {x ∈ Ioo 0 1 | u x = 0} =
      {x ∈ Ioo 0 1 | ODE.slDirichletEigenfun qHat 0 1 m x = 0} := by
    ext x
    exact and_congr_right fun hx ↦ by
      rw [hu_eq (Ioo_subset_Icc_self hx), mul_eq_zero_iff_left hscale_pos.ne']
  have hzeros_fin : Set.Finite {x ∈ Ioo 0 1 | u x = 0} := by
    rw [hzeros_eq, ODE.setOf_mem_Ioo_slDirichletEigenfun_eq_zero zero_lt_one
      (integrableOn_Icc_of_lp hp1_le qHat) hm]
    exact (Set.finite_Ico 1 m).image _
  have hzeros_card : Set.ncard {x ∈ Ioo 0 1 | u x = 0} = m - 1 := by
    rw [hzeros_eq]
    exact ODE.ncard_setOf_mem_Ioo_slDirichletEigenfun_eq_zero zero_lt_one
      (integrableOn_Icc_of_lp hp1_le qHat) hm
  have hae_q : (fun x ↦ qHat x - q₀) =ᵐ[μ01]
      fun x ↦ ε * |u x| ^ (2 * p.conjExponent - 2) := by
    filter_upwards [hae_inv, constPotential_coeFn_ae (ENNReal.ofReal p) q₀] with x hx h0
    rwa [h0] at hx
  refine ⟨ε, u, hε, hdu0_pos, ?_, hae_q⟩
  rw [ODE.isDirichletHalfWaveOn_iff]
  exact ⟨zero_lt_one, hm, hcd, hode, hu0, hu1, hnot_zero, hzeros_fin, hzeros_card⟩

/-- Conversely, any classical `C²` Dirichlet half-wave `u` of mode `m` on `[0, 1]` for
`u'' + (lamStar - q₀) u = ε |u|^{2p^* - 2} u` induces a continuous potential
`x ↦ q₀ + ε |u(x)|^{2p^* - 2}` whose `m`-th Dirichlet eigenvalue equals `lamStar`. -/
theorem slDirichletEigenvalue_of_isDirichletHalfWaveOn {p : ℝ} (hp : 1 < p)
    {q₀ lamStar ε : ℝ} {m : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u) :
    ODE.slDirichletEigenvalue (fun x ↦ q₀ + ε * |u x| ^ (2 * p.conjExponent - 2)) 0 1 m =
      lamStar := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpow_pos : 0 < 2 * p.conjExponent - 2 := by linarith [hpq.symm.lt]
  have hcd : ContDiffOn ℝ 2 u (Icc 0 1) := hu.2.2.1
  obtain ⟨_, hm, _, hode, hu0, hu1, hnot_zero, _, hncard⟩ :=
    (ODE.isDirichletHalfWaveOn_iff _ _ _ _ _ _ _).mp hu
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let qEff : ℝ → ℝ := fun x ↦ q₀ + ε * |u x| ^ (2 * p.conjExponent - 2)
  have hqEff_cont : ContinuousOn qEff (Icc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul
      (hcd.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hpow_pos.le))
  let u' : ℝ → ℝ := derivWithin u (Icc 0 1)
  have hu_split := hcd
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin hs] at hu_split
  have hu''_cont : ContinuousOn (derivWithin u' (Icc 0 1)) (Icc 0 1) :=
    ((contDiffOn_one_iff_derivWithin hs).mp hu_split.2.2).2
  have hode_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, derivWithin u' (Icc 0 1) x = (qEff x - lamStar) * u x := by
    intro x hx
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdu_ev : u' =ᶠ[𝓝 x] deriv u := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    rw [derivWithin_of_mem_nhds hnhds, hdu_ev.deriv_eq, hode x hx]
    simp only [qEff, ODE.planarForceQ_apply, ODE.signedPow_apply,
      show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring]
    ring
  have hrhs_cont : ContinuousOn (fun x ↦ (qEff x - lamStar) * u x) (Icc 0 1) :=
    (hqEff_cont.sub continuousOn_const).mul hcd.continuousOn
  have hode_Icc : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin u' (Icc 0 1) x = (qEff x - lamStar) * u x := by
    intro x hx
    have hx_cl : x ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    have hne_bot : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hL : Tendsto (derivWithin u' (Icc 0 1)) (𝓝[Ioo 0 1] x)
        (𝓝 (derivWithin u' (Icc 0 1) x)) :=
      (hu''_cont x hx).mono Ioo_subset_Icc_self
    have hR : Tendsto (derivWithin u' (Icc 0 1)) (𝓝[Ioo 0 1] x)
        (𝓝 ((qEff x - lamStar) * u x)) :=
      ((hrhs_cont x hx).mono Ioo_subset_Icc_self).congr'
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hode_Ioo y hy).symm)
    exact tendsto_nhds_unique hL hR
  have hsol : ODE.IsCaratheodorySLSolOn qEff lamStar 0 1 u u' :=
    (ODE.isCaratheodorySLSolOn_iff_contDiffOn_two zero_lt_one hqEff_cont).mpr
      ⟨hcd, fun _ _ ↦ rfl, hode_Icc⟩
  have hne_ex : ∃ x ∈ Icc (0 : ℝ) 1, u x ≠ 0 := by
    by_contra! hall
    exact hnot_zero fun x hx ↦ hall x hx
  exact ((ODE.eq_slDirichletEigenvalue_iff_exists_dirichlet_ncard zero_lt_one
    hqEff_cont.integrableOn_Icc hm).mpr ⟨u, u', hsol, hu0, hu1, hne_ex, hncard⟩).symm

end Papers.arxiv_2603_19824

end
