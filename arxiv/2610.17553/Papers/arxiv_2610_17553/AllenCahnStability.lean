module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.ShallowRitz

import Mathlib.MeasureTheory.Function.Holder

/-!
# Convex-Splitting Shallow Ritz Method and Stability for 1D Allen–Cahn (Section 4.1–4.2a)

Ginzburg–Landau free energy and its convex splitting, temporal grids, continuous-in-space
convex-splitting scheme (CSS), discrete convex-splitting shallow Ritz (CSSR) time stepping,
single-step energy dissipation (Lemma 4.1), and unconditional stability in energy, `H¹(0, 1)`
seminorm, and `L^∞(0, 1)` norm (Theorem 4.2) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2610_17553`)

* `doubleWell`, `doubleWellConvex`, `doubleWellConcave`, `doubleWell_eq_sub`:
  double-well potential `F(v) = (1/4)(v² - 1)²` and its convex splitting `F_c - F_e`.
* `glEnergy`, `glEnergyConvex`, `glEnergyConcave`, `glEnergy_eq_sub`:
  Ginzburg–Landau free energy `E(v)` and its convex splitting `E_c(v) - E_e(v)`.
* `TimeGrid`, `TimeGrid.dt`, `TimeGrid.dt_pos`, `TimeGrid.sum_dt_eq`, `TimeGrid.sum_dt_from_eq`:
  strictly increasing temporal partition `0 = t₀ < t₁ < ⋯ < t_N = T`.
* `cssStepFunctional`, `isCssStepMinimizer`, `isCssrInitialLS`, `isCssrStepMinimizer`,
  `l2NormSqUnit`, `l2NormUnit`:
  continuous CSS and discrete CSSR step functionals, minimizers, and `L²(0, 1)` norms.
* `cssStepFunctional_sub_eq`, `cssr_step_energy_decay`:
  exact step energy identity and single-step energy decay inequality (Lemma 4.1).
* `cssr_telescoping_energy_bound`, `cssr_unconditional_energy_stability`, `h1Seminorm_le_glEnergy`,
  `cssr_h1_seminorm_bound`, `abs_h1Rep_le_of_h1Left`, `cssr_linfty_bound`:
  telescoping stability bound and unconditional energy, `H¹`, and `L^∞` stability (Theorem 4.2).
* `uniformTimeGrid`, `cssr_energy_stability_witness_exists`:
  non-vacuity witness on a uniform temporal grid and steady-state equilibrium `u ≡ 1`.

## Source correspondence

`main.tex` (Section 4.1–4.2a, lines 890–1121): `\label{AC_PDE}`, Lemma 4.1, Theorem 4.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitAC :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
local instance instIsFiniteMeasureOpensIooUnitAC :
    IsFiniteMeasure
      (volume.restrict ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-! ### 1. Double-Well Potential and Ginzburg–Landau Free Energy Splitting -/

/-- Double-well potential `F(v) = (1 / 4) (v² - 1)²`. -/
def doubleWell (v : ℝ) : ℝ := (1 / 4 : ℝ) * (v ^ 2 - 1) ^ 2
/-- Definitional unfolding of `doubleWell`. -/
theorem doubleWell_def (v : ℝ) : doubleWell v = (1 / 4 : ℝ) * (v ^ 2 - 1) ^ 2 := by rfl
/-- Nonnegativity of `doubleWell`. -/
theorem doubleWell_nonneg (v : ℝ) : 0 ≤ doubleWell v := by rw [doubleWell_def]; positivity

/-- Convex part `F_c(v) = (1 / 4) (v⁴ + 1)` of the double-well potential. -/
def doubleWellConvex (v : ℝ) : ℝ := (1 / 4 : ℝ) * (v ^ 4 + 1)
/-- Definitional unfolding of `doubleWellConvex`. -/
theorem doubleWellConvex_def (v : ℝ) :
    doubleWellConvex v = (1 / 4 : ℝ) * (v ^ 4 + 1) := by rfl
/-- Nonnegativity of `doubleWellConvex`. -/
theorem doubleWellConvex_nonneg (v : ℝ) : 0 ≤ doubleWellConvex v := by
  rw [doubleWellConvex_def]; positivity

/-- Concave (expansive) part `F_e(v) = (1 / 2) v²` of the double-well potential. -/
def doubleWellConcave (v : ℝ) : ℝ := (1 / 2 : ℝ) * v ^ 2
/-- Definitional unfolding of `doubleWellConcave`. -/
theorem doubleWellConcave_def (v : ℝ) : doubleWellConcave v = (1 / 2 : ℝ) * v ^ 2 := by rfl
/-- Nonnegativity of `doubleWellConcave`. -/
theorem doubleWellConcave_nonneg (v : ℝ) : 0 ≤ doubleWellConcave v := by
  rw [doubleWellConcave_def]; positivity

/-- Exact convex splitting `F(v) = F_c(v) - F_e(v)` of the double-well potential. -/
theorem doubleWell_eq_sub (v : ℝ) :
    doubleWell v = doubleWellConvex v - doubleWellConcave v := by
  rw [doubleWell_def, doubleWellConvex_def, doubleWellConcave_def]; ring

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh
private lemma iInt_nonneg {g : ℝ → ℝ} (hg : ∀ᵐ x ∂μ₀, 0 ≤ g x) :
    0 ≤ ∫ x in (0 : ℝ)..1, g x := by rw [iInt_eq]; exact integral_nonneg_of_ae hg
private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg
private lemma ae_abs_value_le (v : H1Unit) : ∀ᵐ x ∂μ₀, |TauCeti.W1p.value v x| ≤ ‖h1Rep v‖ := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with x hx
  rw [hx, ← h1Rep_def]; exact (h1Rep v).norm_coe_le_norm _
private lemma memLp_value_mul (u v : H1Unit) :
    MemLp (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x) ⊤ μ₀ := by
  refine MemLp.of_bound ((Lp.memLp (TauCeti.W1p.value u)).aestronglyMeasurable.mul
    (Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable) (‖h1Rep u‖ * ‖h1Rep v‖) ?_
  filter_upwards [ae_abs_value_le u, ae_abs_value_le v] with x hu hv
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)
private lemma memLp_value_pow (v : H1Unit) (k : ℕ) :
    MemLp (fun x ↦ (TauCeti.W1p.value v x) ^ k) ⊤ μ₀ := by
  refine MemLp.of_bound ((Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable.pow k)
    (‖h1Rep v‖ ^ k) ?_
  filter_upwards [ae_abs_value_le v] with x hv
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv k
private lemma ii_memLp_top {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) : IntervalIntegrable g volume 0 1 :=
  ii_Ioo (hg.integrable le_top)
private lemma ii_grad_sq_const (c : ℝ) (z : H1Unit) :
    IntervalIntegrable (fun x ↦ c * (TauCeti.W1p.gradient z x) ^ 2) volume 0 1 := by
  have h2 := ii_Ioo ((Lp.memLp (TauCeti.W1p.gradient z)).integrable_sq)
  simpa only [Real.norm_eq_abs, sq_abs] using h2.const_mul c
private lemma ii_doubleWellConvex (v : H1Unit) :
    IntervalIntegrable (fun x ↦ doubleWellConvex (TauCeti.W1p.value v x)) volume 0 1 := by
  have h4 := (memLp_value_pow v 4).add (memLp_const (1 : ℝ))
  simpa only [doubleWellConvex_def, Pi.add_apply] using (ii_memLp_top h4).const_mul (1 / 4 : ℝ)
private lemma ii_doubleWellConcave (v : H1Unit) :
    IntervalIntegrable (fun x ↦ doubleWellConcave (TauCeti.W1p.value v x)) volume 0 1 := by
  simpa only [doubleWellConcave_def] using
    (ii_memLp_top (memLp_value_pow v 2)).const_mul (1 / 2 : ℝ)

/-- Ginzburg–Landau free energy
`E(v) = (1 / 2) ∫₀¹ ε² v'(x)² dx + ∫₀¹ F(v(x)) dx`. -/
def glEnergy (ε : ℝ) (v : H1Unit) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, ε ^ 2 * (TauCeti.W1p.gradient v x) ^ 2) +
    ∫ x in (0 : ℝ)..1, doubleWell (TauCeti.W1p.value v x)
/-- Definitional unfolding of `glEnergy`. -/
theorem glEnergy_def (ε : ℝ) (v : H1Unit) : glEnergy ε v =
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, ε ^ 2 * (TauCeti.W1p.gradient v x) ^ 2) +
      ∫ x in (0 : ℝ)..1, doubleWell (TauCeti.W1p.value v x) := by rfl

/-- Nonnegativity of the Ginzburg–Landau free energy `glEnergy ε v`. -/
theorem glEnergy_nonneg (ε : ℝ) (v : H1Unit) : 0 ≤ glEnergy ε v := by
  rw [glEnergy_def]
  have h1 := iInt_nonneg (Filter.Eventually.of_forall fun x ↦
    mul_nonneg (sq_nonneg ε) (sq_nonneg (TauCeti.W1p.gradient v x)))
  have h2 := iInt_nonneg (Filter.Eventually.of_forall fun x ↦
    doubleWell_nonneg (TauCeti.W1p.value v x))
  linarith

/-- Convex part `E_c(v) = (1 / 2) ∫₀¹ ε² v'(x)² dx + ∫₀¹ F_c(v(x)) dx` of the
Ginzburg–Landau free energy. -/
def glEnergyConvex (ε : ℝ) (v : H1Unit) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, ε ^ 2 * (TauCeti.W1p.gradient v x) ^ 2) +
    ∫ x in (0 : ℝ)..1, doubleWellConvex (TauCeti.W1p.value v x)
/-- Definitional unfolding of `glEnergyConvex`. -/
theorem glEnergyConvex_def (ε : ℝ) (v : H1Unit) : glEnergyConvex ε v =
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, ε ^ 2 * (TauCeti.W1p.gradient v x) ^ 2) +
      ∫ x in (0 : ℝ)..1, doubleWellConvex (TauCeti.W1p.value v x) := by rfl

/-- Concave part `E_e(v) = ∫₀¹ F_e(v(x)) dx = (1 / 2) ∫₀¹ v(x)² dx` of the
Ginzburg–Landau free energy. -/
def glEnergyConcave (v : H1Unit) : ℝ :=
  ∫ x in (0 : ℝ)..1, doubleWellConcave (TauCeti.W1p.value v x)
/-- Definitional unfolding of `glEnergyConcave`. -/
theorem glEnergyConcave_def (v : H1Unit) : glEnergyConcave v =
    ∫ x in (0 : ℝ)..1, doubleWellConcave (TauCeti.W1p.value v x) := by rfl

/-- Exact convex splitting `E(v) = E_c(v) - E_e(v)` of the Ginzburg–Landau free energy. -/
theorem glEnergy_eq_sub (ε : ℝ) (v : H1Unit) :
    glEnergy ε v = glEnergyConvex ε v - glEnergyConcave v := by
  rw [glEnergy_def, glEnergyConvex_def, glEnergyConcave_def]
  have hsplit : ∫ x in (0 : ℝ)..1, doubleWell (TauCeti.W1p.value v x) =
      (∫ x in (0 : ℝ)..1, doubleWellConvex (TauCeti.W1p.value v x)) -
        ∫ x in (0 : ℝ)..1, doubleWellConcave (TauCeti.W1p.value v x) := by
    rw [← intervalIntegral.integral_sub (ii_doubleWellConvex v) (ii_doubleWellConcave v)]
    exact intervalIntegral.integral_congr fun x _ ↦ doubleWell_eq_sub _
  linarith

/-! ### 2. Temporal Grids, Continuous CSS Step, and Discrete CSSR Step -/

/-- Strictly increasing temporal grid `0 = t₀ < t₁ < ⋯ < t_N = T` on `[0, T]`. -/
@[ext]
structure TimeGrid (N : ℕ) (T : ℝ) where
  /-- Time nodes `t₀, t₁, ..., t_N`. -/
  nodes : Fin (N + 1) → ℝ
  /-- Strict monotonicity `t₀ < t₁ < ⋯ < t_N`. -/
  strictMono : StrictMono nodes
  /-- Left endpoint condition `t₀ = 0`. -/
  node_zero : nodes 0 = 0
  /-- Right endpoint condition `t_N = T`. -/
  node_last : nodes (Fin.last N) = T

/-- Time step size `Δ t_m = t_{m+1} - t_m` on subinterval `m : Fin N`. -/
def TimeGrid.dt {N : ℕ} {T : ℝ} (G : TimeGrid N T) (m : Fin N) : ℝ :=
  G.nodes m.succ - G.nodes m.castSucc
/-- Definitional unfolding of `TimeGrid.dt`. -/
theorem TimeGrid.dt_def {N : ℕ} {T : ℝ} (G : TimeGrid N T) (m : Fin N) :
    G.dt m = G.nodes m.succ - G.nodes m.castSucc := by rfl

/-- Strict positivity `0 < Δ t_m` of each temporal step size. -/
theorem TimeGrid.dt_pos {N : ℕ} {T : ℝ} (G : TimeGrid N T) (m : Fin N) : 0 < G.dt m :=
  sub_pos.mpr (G.strictMono Fin.castSucc_lt_succ)

/-- Prefix sum of time steps up to node `k` equals `t_k`. -/
theorem TimeGrid.sum_dt_from_eq {N : ℕ} {T : ℝ} (G : TimeGrid N T) (k : Fin (N + 1)) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (k : ℕ)), G.dt m) = G.nodes k := by
  refine Fin.induction ?_ ?_ k
  · have hemp : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < ((0 : Fin (N + 1)) : ℕ)) = ∅ := by
      ext m; simp
    rw [hemp, Finset.sum_empty, G.node_zero]
  · intro j ih
    have hins : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.succ : ℕ)) =
        insert j (Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.castSucc : ℕ))) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
        Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
      tauto
    have hnot : j ∉ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.castSucc : ℕ)) := by simp
    rw [hins, Finset.sum_insert hnot, ih, TimeGrid.dt_def]; ring

/-- Total sum of all time steps `∑_{m=0}^{N-1} Δ t_m = T`. -/
theorem TimeGrid.sum_dt_eq {N : ℕ} {T : ℝ} (G : TimeGrid N T) : ∑ m : Fin N, G.dt m = T := by
  have h := G.sum_dt_from_eq (Fin.last N)
  have hall : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < ((Fin.last N : Fin (N + 1)) : ℕ)) =
      Finset.univ := by
    ext m; simp
  rwa [hall, G.node_last] at h

/-- Continuous-in-space convex-splitting scheme (CSS) step energy functional `J^{(m)}(v)`. -/
def cssStepFunctional (ε dt : ℝ) (u_prev : H1Unit) (β : ℝ) (v : H1Unit) : ℝ :=
  ritzFunctional (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt)
    (fun x ↦ (1 + 1 / dt) * TauCeti.W1p.value u_prev x) β v
/-- Definitional unfolding of `cssStepFunctional`. -/
theorem cssStepFunctional_def (ε dt : ℝ) (u_prev : H1Unit) (β : ℝ) (v : H1Unit) :
    cssStepFunctional ε dt u_prev β v =
      ritzFunctional (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt)
        (fun x ↦ (1 + 1 / dt) * TauCeti.W1p.value u_prev x) β v := by rfl

/-- Variational characterization of a continuous-in-space CSS step minimizer `u^{(m)}`. -/
def isCssStepMinimizer (ε dt α β : ℝ) (u_prev u_curr : H1Unit) : Prop :=
  isRitzMinimizer (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt)
    (fun x ↦ (1 + 1 / dt) * TauCeti.W1p.value u_prev x) α β u_curr
/-- Definitional unfolding of `isCssStepMinimizer`. -/
theorem isCssStepMinimizer_def (ε dt α β : ℝ) (u_prev u_curr : H1Unit) :
    isCssStepMinimizer ε dt α β u_prev u_curr =
      isRitzMinimizer (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt)
        (fun x ↦ (1 + 1 / dt) * TauCeti.W1p.value u_prev x) α β u_curr := by rfl
/-- Characterization of `isCssStepMinimizer`. -/
theorem isCssStepMinimizer_iff (ε dt α β : ℝ) (u_prev u_curr : H1Unit) :
    isCssStepMinimizer ε dt α β u_prev u_curr ↔
      h1Left u_curr = α ∧ ∀ v : H1Unit, h1Left v = α →
        cssStepFunctional ε dt u_prev β u_curr ≤ cssStepFunctional ε dt u_prev β v := by
  rw [isCssStepMinimizer_def, isRitzMinimizer_iff]; rfl

/-- Discrete least-squares initialization `u_n^{(0)} ∈ M_n^{α₀}(I)` of initial datum `u₀`. -/
def isCssrInitialLS (n : ℕ) (α₀ : ℝ) (u₀ : ℝ → ℝ) (u_n0 : H1Unit) : Prop :=
  u_n0 ∈ shallowReLUDirichletSet n α₀ ∧ ∀ v ∈ shallowReLUDirichletSet n α₀,
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (TauCeti.W1p.value u_n0 x - u₀ x) ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (TauCeti.W1p.value v x - u₀ x) ^ 2)
/-- Definitional unfolding of `isCssrInitialLS`. -/
theorem isCssrInitialLS_def (n : ℕ) (α₀ : ℝ) (u₀ : ℝ → ℝ) (u_n0 : H1Unit) :
    isCssrInitialLS n α₀ u₀ u_n0 =
      (u_n0 ∈ shallowReLUDirichletSet n α₀ ∧ ∀ v ∈ shallowReLUDirichletSet n α₀,
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (TauCeti.W1p.value u_n0 x - u₀ x) ^ 2) ≤
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (TauCeti.W1p.value v x - u₀ x) ^ 2)) := by rfl
/-- Characterization of `isCssrInitialLS`. -/
theorem isCssrInitialLS_iff (n : ℕ) (α₀ : ℝ) (u₀ : ℝ → ℝ) (u_n0 : H1Unit) :
    isCssrInitialLS n α₀ u₀ u_n0 ↔
      u_n0 ∈ shallowReLUDirichletSet n α₀ ∧ ∀ v ∈ shallowReLUDirichletSet n α₀,
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (TauCeti.W1p.value u_n0 x - u₀ x) ^ 2) ≤
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (TauCeti.W1p.value v x - u₀ x) ^ 2) := by rfl

/-- Discrete convex-splitting shallow Ritz (CSSR) step minimizer `u_n^{(m)} ∈ M_n^α(I)`. -/
def isCssrStepMinimizer (n : ℕ) (ε dt α β : ℝ) (u_prev u_curr : H1Unit) : Prop :=
  isShallowRitzMinimizer n (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt)
    (fun x ↦ (1 + 1 / dt) * TauCeti.W1p.value u_prev x) α β u_curr
/-- Definitional unfolding of `isCssrStepMinimizer`. -/
theorem isCssrStepMinimizer_def (n : ℕ) (ε dt α β : ℝ) (u_prev u_curr : H1Unit) :
    isCssrStepMinimizer n ε dt α β u_prev u_curr =
      isShallowRitzMinimizer n (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt)
        (fun x ↦ (1 + 1 / dt) * TauCeti.W1p.value u_prev x) α β u_curr := by rfl
/-- Characterization of `isCssrStepMinimizer`. -/
theorem isCssrStepMinimizer_iff (n : ℕ) (ε dt α β : ℝ) (u_prev u_curr : H1Unit) :
    isCssrStepMinimizer n ε dt α β u_prev u_curr ↔
      u_curr ∈ shallowReLUDirichletSet n α ∧ ∀ v ∈ shallowReLUDirichletSet n α,
        cssStepFunctional ε dt u_prev β u_curr ≤ cssStepFunctional ε dt u_prev β v := by
  rw [isCssrStepMinimizer_def, isShallowRitzMinimizer_iff]; rfl

/-- Squared `L²(0, 1)` norm `‖w‖² = ∫₀¹ w(x)² dx`. -/
def l2NormSqUnit (w : H1Unit) : ℝ := ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value w x) ^ 2
/-- Definitional unfolding of `l2NormSqUnit`. -/
theorem l2NormSqUnit_def (w : H1Unit) :
    l2NormSqUnit w = ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value w x) ^ 2 := by rfl
/-- Nonnegativity of `l2NormSqUnit`. -/
theorem l2NormSqUnit_nonneg (w : H1Unit) : 0 ≤ l2NormSqUnit w :=
  iInt_nonneg (Filter.Eventually.of_forall fun x ↦ sq_nonneg (TauCeti.W1p.value w x))

/-- `L²(0, 1)` norm `‖w‖ = √(∫₀¹ w(x)² dx)`. -/
def l2NormUnit (w : H1Unit) : ℝ := Real.sqrt (l2NormSqUnit w)
/-- Definitional unfolding of `l2NormUnit`. -/
theorem l2NormUnit_def (w : H1Unit) : l2NormUnit w = Real.sqrt (l2NormSqUnit w) := by rfl
/-- Nonnegativity of `l2NormUnit`. -/
theorem l2NormUnit_nonneg (w : H1Unit) : 0 ≤ l2NormUnit w := Real.sqrt_nonneg _

/-! ### 3. Single-Step Energy Dissipation and Unconditional Stability (Lemma 4.1 & Theorem 4.2) -/

private lemma value_sub_ae (u v : H1Unit) : (TauCeti.W1p.value (u - v) : ℝ → ℝ) =ᵐ[μ₀]
    fun x ↦ TauCeti.W1p.value u x - TauCeti.W1p.value v x := by
  filter_upwards [TauCeti.W1p.value_sub_ae u v] with x hx; rw [hx, Pi.sub_apply]

private lemma cssStepFunctional_eq_glEnergy_add (ε dt : ℝ) (u_prev v : H1Unit) (β : ℝ) :
    cssStepFunctional ε dt u_prev β v = glEnergy ε v +
      (1 / 2 : ℝ) * (1 + 1 / dt) *
        (∫ x in (0 : ℝ)..1, ((TauCeti.W1p.value v x) ^ 2 -
          2 * TauCeti.W1p.value u_prev x * TauCeti.W1p.value v x)) -
      1 / 4 - β * h1Right v := by
  let V (z : H1Unit) := TauCeti.W1p.value z; let G (z : H1Unit) := TauCeti.W1p.gradient z
  have ig1 := ii_grad_sq_const (ε ^ 2) v
  have iv4 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * 1 * (V v x) ^ 4) volume 0 1 := by
    simpa only [V, mul_assoc] using (ii_memLp_top (memLp_value_pow v 4)).const_mul ((1 / 2 : ℝ) * 1)
  have iv2 : IntervalIntegrable (fun x ↦ (1 / dt) * (V v x) ^ 2) volume 0 1 := by
    simpa only [V] using (ii_memLp_top (memLp_value_pow v 2)).const_mul (1 / dt)
  have i_f : IntervalIntegrable (fun x ↦ ((1 + 1 / dt) * V u_prev x) * V v x) volume 0 1 := by
    simpa only [V, mul_assoc] using
      (ii_memLp_top (memLp_value_mul u_prev v)).const_mul (1 + 1 / dt)
  have i_dw : IntervalIntegrable (fun x ↦ doubleWell (V v x)) volume 0 1 :=
    ((ii_doubleWellConvex v).sub (ii_doubleWellConcave v)).congr
      (fun x _ ↦ (doubleWell_eq_sub _).symm)
  have i_quad : IntervalIntegrable (fun x ↦ (V v x) ^ 2 - 2 * V u_prev x * V v x) volume 0 1 :=
    (ii_memLp_top (memLp_value_pow v 2)).sub
      (by simpa only [V, mul_assoc] using (ii_memLp_top (memLp_value_mul u_prev v)).const_mul 2)
  rw [cssStepFunctional_def, ritzFunctional_def, ritzLinearForm_def, glEnergy_def]
  rw [intervalIntegral.integral_add (ig1.add iv4) iv2, intervalIntegral.integral_add ig1 iv4]
  have h14 : (1 / 4 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) := by simp
  have hL : (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..1, ε ^ 2 * (G v x) ^ 2) +
        (∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * 1 * (V v x) ^ 4) +
        ∫ x in (0 : ℝ)..1, (1 / dt) * (V v x) ^ 2) -
      ∫ x in (0 : ℝ)..1, ((1 + 1 / dt) * V u_prev x) * V v x =
      ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (ε ^ 2 * (G v x) ^ 2 +
        (1 / 2 : ℝ) * 1 * (V v x) ^ 4 + (1 / dt) * (V v x) ^ 2) -
        ((1 + 1 / dt) * V u_prev x) * V v x) := by
    rw [← intervalIntegral.integral_add ig1 iv4, ← intervalIntegral.integral_add (ig1.add iv4) iv2,
      ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_sub ((ig1.add iv4).add iv2 |>.const_mul (1 / 2 : ℝ)) i_f]
  have hR : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, ε ^ 2 * (G v x) ^ 2) +
        (∫ x in (0 : ℝ)..1, doubleWell (V v x)) +
      (1 / 2 : ℝ) * (1 + 1 / dt) *
        (∫ x in (0 : ℝ)..1, ((V v x) ^ 2 - 2 * V u_prev x * V v x)) -
      ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) =
      ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (ε ^ 2 * (G v x) ^ 2) + doubleWell (V v x) +
        (1 / 2 : ℝ) * (1 + 1 / dt) * ((V v x) ^ 2 - 2 * V u_prev x * V v x) - (1 / 4 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_const_mul ((1 / 2 : ℝ) * (1 + 1 / dt)),
      ← intervalIntegral.integral_add (ig1.const_mul (1 / 2 : ℝ)) i_dw,
      ← intervalIntegral.integral_add ((ig1.const_mul (1 / 2 : ℝ)).add i_dw)
        (i_quad.const_mul ((1 / 2 : ℝ) * (1 + 1 / dt))),
      ← intervalIntegral.integral_sub
        (((ig1.const_mul (1 / 2 : ℝ)).add i_dw).add
          (i_quad.const_mul ((1 / 2 : ℝ) * (1 + 1 / dt)))) intervalIntegrable_const]
  have heq_int : ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (ε ^ 2 * (G v x) ^ 2 +
        (1 / 2 : ℝ) * 1 * (V v x) ^ 4 + (1 / dt) * (V v x) ^ 2) -
        ((1 + 1 / dt) * V u_prev x) * V v x) =
      ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (ε ^ 2 * (G v x) ^ 2) + doubleWell (V v x) +
        (1 / 2 : ℝ) * (1 + 1 / dt) * ((V v x) ^ 2 - 2 * V u_prev x * V v x) - (1 / 4 : ℝ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp only [V, G]; rw [doubleWell_def]; ring
  calc (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..1, ε ^ 2 * (G v x) ^ 2) +
          (∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * 1 * (V v x) ^ 4) +
          ∫ x in (0 : ℝ)..1, (1 / dt) * (V v x) ^ 2) -
        ((∫ x in (0 : ℝ)..1, ((1 + 1 / dt) * V u_prev x) * V v x) + β * h1Right v)
      = ((1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..1, ε ^ 2 * (G v x) ^ 2) +
          (∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * 1 * (V v x) ^ 4) +
          ∫ x in (0 : ℝ)..1, (1 / dt) * (V v x) ^ 2) -
          ∫ x in (0 : ℝ)..1, ((1 + 1 / dt) * V u_prev x) * V v x) - β * h1Right v := by ring
    _ = ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, ε ^ 2 * (G v x) ^ 2) +
          (∫ x in (0 : ℝ)..1, doubleWell (V v x)) +
          (1 / 2 : ℝ) * (1 + 1 / dt) *
            (∫ x in (0 : ℝ)..1, ((V v x) ^ 2 - 2 * V u_prev x * V v x)) -
          ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ)) - β * h1Right v := by rw [hL, heq_int, ← hR]
    _ = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, ε ^ 2 * (G v x) ^ 2) +
          (∫ x in (0 : ℝ)..1, doubleWell (V v x)) +
          (1 / 2 : ℝ) * (1 + 1 / dt) *
            (∫ x in (0 : ℝ)..1, ((V v x) ^ 2 - 2 * V u_prev x * V v x)) -
          1 / 4 - β * h1Right v := by rw [← h14]

/-- **Lemma 4.1 (Exact step energy difference identity)**:
`J_n^{(m)}(v_n) - J_n^{(m)}(u_prev) = E(v_n) - E(u_prev) - β (v_n(1) - u_prev(1)) +
(1/2)(1 + 1/Δ t_m) ‖v_n - u_prev‖²`. -/
theorem cssStepFunctional_sub_eq (ε dt : ℝ) (u_prev v_n : H1Unit) (β : ℝ) :
    cssStepFunctional ε dt u_prev β v_n - cssStepFunctional ε dt u_prev β u_prev =
      glEnergy ε v_n - glEnergy ε u_prev - β * (h1Right v_n - h1Right u_prev) +
        (1 / 2 : ℝ) * (1 + 1 / dt) * l2NormSqUnit (v_n - u_prev) := by
  let V (z : H1Unit) := TauCeti.W1p.value z
  have iq_v : IntervalIntegrable (fun x ↦ (V v_n x) ^ 2 - 2 * V u_prev x * V v_n x) volume 0 1 :=
    (ii_memLp_top (memLp_value_pow v_n 2)).sub
      (by simpa only [V, mul_assoc] using (ii_memLp_top (memLp_value_mul u_prev v_n)).const_mul 2)
  have iq_u : IntervalIntegrable
      (fun x ↦ (V u_prev x) ^ 2 - 2 * V u_prev x * V u_prev x) volume 0 1 :=
    (ii_memLp_top (memLp_value_pow u_prev 2)).sub (by
      simpa only [V, mul_assoc] using (ii_memLp_top (memLp_value_mul u_prev u_prev)).const_mul 2)
  have hq_diff : (∫ x in (0 : ℝ)..1, ((V v_n x) ^ 2 - 2 * V u_prev x * V v_n x)) -
      (∫ x in (0 : ℝ)..1, ((V u_prev x) ^ 2 - 2 * V u_prev x * V u_prev x)) =
      l2NormSqUnit (v_n - u_prev) := by
    rw [← intervalIntegral.integral_sub iq_v iq_u, l2NormSqUnit_def]
    refine iInt_congr_ae <| (value_sub_ae v_n u_prev).mono fun x hx ↦ ?_
    dsimp only [V] at hx ⊢; rw [hx]; ring
  rw [cssStepFunctional_eq_glEnergy_add ε dt u_prev v_n β,
    cssStepFunctional_eq_glEnergy_add ε dt u_prev u_prev β]
  have hlin : (1 / 2 : ℝ) * (1 + 1 / dt) *
      (∫ x in (0 : ℝ)..1, ((V v_n x) ^ 2 - 2 * V u_prev x * V v_n x)) -
      (1 / 2 : ℝ) * (1 + 1 / dt) *
        (∫ x in (0 : ℝ)..1, ((V u_prev x) ^ 2 - 2 * V u_prev x * V u_prev x)) =
      (1 / 2 : ℝ) * (1 + 1 / dt) * l2NormSqUnit (v_n - u_prev) := by
    rw [← mul_sub, hq_diff]
  linarith

/-- **Lemma 4.1 (Single-step energy dissipation inequality)**: whenever
`J_n^{(m)}(v_n) ≤ J_n^{(m)}(u_prev)`, we have
`E(v_n) - E(u_prev) + (1/2)(1 + 1/Δ t_m) ‖v_n - u_prev‖² ≤ β (v_n(1) - u_prev(1))`. -/
theorem cssr_step_energy_decay {ε dt : ℝ} {u_prev v_n : H1Unit} {β : ℝ}
    (hJ : cssStepFunctional ε dt u_prev β v_n ≤ cssStepFunctional ε dt u_prev β u_prev) :
    glEnergy ε v_n - glEnergy ε u_prev +
      (1 / 2 : ℝ) * (1 + 1 / dt) * l2NormSqUnit (v_n - u_prev) ≤
        β * (h1Right v_n - h1Right u_prev) := by
  have hid := cssStepFunctional_sub_eq ε dt u_prev v_n β
  linarith

private lemma fin_sum_sub : ∀ {M : ℕ} (f : Fin (M + 1) → ℝ),
    ∑ m : Fin M, (f m.succ - f m.castSucc) = f (Fin.last M) - f 0
  | 0, f => by simp
  | M + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ]
    rw [fin_sum_sub (fun k : Fin (M + 1) ↦ f k.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

/-- **Theorem 4.2 (Telescoping discrete energy dissipation bound)**: summing Lemma 4.1 over
steps `m = 0, ..., N - 1` yields
`E(u_n^{(N)}) + (1/2) ∑_{m=0}^{N-1} (1 + 1/Δ t_m) ‖u_n^{(m+1)} - u_n^{(m)}‖² ≤
E(u_n^{(0)}) + β (u_n^{(N)}(1) - u_n^{(0)}(1))`. -/
theorem cssr_telescoping_energy_bound {N : ℕ} {T ε α β : ℝ} (G : TimeGrid N T)
    {n : ℕ} {u_n : Fin (N + 1) → H1Unit}
    (hu0 : u_n 0 ∈ shallowReLUDirichletSet n α)
    (hmin : ∀ m : Fin N,
      isCssrStepMinimizer n ε (G.dt m) α β (u_n m.castSucc) (u_n m.succ)) :
    glEnergy ε (u_n (Fin.last N)) +
      (1 / 2 : ℝ) * ∑ m : Fin N, (1 + 1 / G.dt m) * l2NormSqUnit (u_n m.succ - u_n m.castSucc) ≤
        glEnergy ε (u_n 0) + β * (h1Right (u_n (Fin.last N)) - h1Right (u_n 0)) := by
  have hmin' : ∀ m : Fin N, u_n m.succ ∈ shallowReLUDirichletSet n α ∧
      ∀ v ∈ shallowReLUDirichletSet n α,
        cssStepFunctional ε (G.dt m) (u_n m.castSucc) β (u_n m.succ) ≤
          cssStepFunctional ε (G.dt m) (u_n m.castSucc) β v := fun m ↦
    (isCssrStepMinimizer_iff _ _ _ _ _ _ _).mp (hmin m)
  have hu_mem : ∀ k : Fin (N + 1), u_n k ∈ shallowReLUDirichletSet n α := fun k ↦
    Fin.cases hu0 (fun m ↦ (hmin' m).1) k
  have hstep : ∀ m : Fin N,
      glEnergy ε (u_n m.succ) - glEnergy ε (u_n m.castSucc) +
        (1 / 2 : ℝ) * (1 + 1 / G.dt m) * l2NormSqUnit (u_n m.succ - u_n m.castSucc) ≤
          β * (h1Right (u_n m.succ) - h1Right (u_n m.castSucc)) := fun m ↦
    cssr_step_energy_decay ((hmin' m).2 (u_n m.castSucc) (hu_mem m.castSucc))
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hstep m
  rw [Finset.sum_add_distrib, fin_sum_sub (fun k ↦ glEnergy ε (u_n k)),
    ← Finset.mul_sum, fin_sum_sub (fun k ↦ h1Right (u_n k))] at hsum
  have hassoc : (∑ m : Fin N, (1 / 2 : ℝ) * (1 + 1 / G.dt m) *
        l2NormSqUnit (u_n m.succ - u_n m.castSucc)) =
      (1 / 2 : ℝ) * ∑ m : Fin N, (1 + 1 / G.dt m) * l2NormSqUnit (u_n m.succ - u_n m.castSucc) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

/-- **Theorem 4.2 (Unconditional energy stability)**: when `β = 0`, the CSSR iterates satisfy
`E(u_n^{(N)}) ≤ E(u_n^{(0)})` for every temporal grid `G`. -/
theorem cssr_unconditional_energy_stability {N : ℕ} {T ε α : ℝ} (G : TimeGrid N T)
    {n : ℕ} {u_n : Fin (N + 1) → H1Unit}
    (hu0 : u_n 0 ∈ shallowReLUDirichletSet n α)
    (hmin : ∀ m : Fin N,
      isCssrStepMinimizer n ε (G.dt m) α 0 (u_n m.castSucc) (u_n m.succ)) :
    glEnergy ε (u_n (Fin.last N)) ≤ glEnergy ε (u_n 0) := by
  have htel := cssr_telescoping_energy_bound G hu0 hmin
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ m : Fin N,
      (1 + 1 / G.dt m) * l2NormSqUnit (u_n m.succ - u_n m.castSucc) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ ?_)
    have hdt : 0 ≤ 1 + 1 / G.dt m := by linarith [one_div_pos.mpr (G.dt_pos m)]
    exact mul_nonneg hdt (l2NormSqUnit_nonneg _)
  linarith

/-- Lower bound `(ε² / 2) |v|_{H¹(0, 1)}² ≤ E(v)` for all `v ∈ H¹(0, 1)`. -/
theorem h1Seminorm_le_glEnergy {ε : ℝ} (hε : 0 < ε) (v : H1Unit) :
    (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient v x) ^ 2) ≤ glEnergy ε v := by
  have hε2 : 0 ≤ ε ^ 2 := (sq_pos_of_pos hε).le
  have hd : 0 ≤ ∫ x in (0 : ℝ)..1, doubleWell (TauCeti.W1p.value v x) :=
    iInt_nonneg (Filter.Eventually.of_forall fun x ↦ doubleWell_nonneg _)
  rw [glEnergy_def, intervalIntegral.integral_const_mul]
  have hmul : (1 / 2 : ℝ) * (ε ^ 2 * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient v x) ^ 2) =
      (ε ^ 2 / 2) * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient v x) ^ 2 := by ring
  have hnn : 0 ≤ (ε ^ 2 / 2) * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient v x) ^ 2 :=
    mul_nonneg (by positivity)
      (iInt_nonneg (Filter.Eventually.of_forall fun x ↦ sq_nonneg (TauCeti.W1p.gradient v x)))
  linarith

/-- **Theorem 4.2 (Unconditional `H¹(0, 1)` seminorm stability)**: when `β = 0` and `0 < ε`,
`ε |u_n^{(N)}|_{H¹(0, 1)} ≤ √(2 E(u_n^{(0)}))`. -/
theorem cssr_h1_seminorm_bound {N : ℕ} {T ε α : ℝ} (G : TimeGrid N T)
    {n : ℕ} {u_n : Fin (N + 1) → H1Unit}
    (hε : 0 < ε)
    (hu0 : u_n 0 ∈ shallowReLUDirichletSet n α)
    (hmin : ∀ m : Fin N,
      isCssrStepMinimizer n ε (G.dt m) α 0 (u_n m.castSucc) (u_n m.succ)) :
    ε * Real.sqrt (∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient (u_n (Fin.last N)) x) ^ 2) ≤
      Real.sqrt (2 * glEnergy ε (u_n 0)) := by
  set I_grad := ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient (u_n (Fin.last N)) x) ^ 2
  have hI_nn : 0 ≤ I_grad :=
    iInt_nonneg (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
  have h1 := h1Seminorm_le_glEnergy hε (u_n (Fin.last N))
  have h2 := cssr_unconditional_energy_stability G hu0 hmin
  have hE0_nn : 0 ≤ 2 * glEnergy ε (u_n 0) := by linarith [glEnergy_nonneg ε (u_n 0)]
  have hsq : (ε * Real.sqrt I_grad) ^ 2 ≤ (Real.sqrt (2 * glEnergy ε (u_n 0))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hI_nn, Real.sq_sqrt hE0_nn]
    linarith
  exact (sq_le_sq₀ (mul_nonneg hε.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hsq

/-- Pointwise bound `|v(x)| ≤ |α| + |v|_{H¹(0, 1)}` for any `v ∈ H¹(0, 1)` with `v(0) = α`,
obtained via the Sobolev fundamental theorem of calculus and Cauchy–Schwarz on `(0, x)`. -/
theorem abs_h1Rep_le_of_h1Left {α : ℝ} {v : H1Unit} (hv : h1Left v = α)
    (x : Set.Icc (0 : ℝ) 1) :
    |h1Rep v x| ≤ |α| + Real.sqrt (∫ s in (0 : ℝ)..1, (TauCeti.W1p.gradient v s) ^ 2) := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one v
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ x
  rw [← h1Rep_def, ← h1Left_def, hv] at hftc
  have hrep : h1Rep v x = α + ∫ s in (0 : ℝ)..x.1, TauCeti.W1p.gradient v s := by linarith
  have hgrad_mem : MemLp (TauCeti.W1p.gradient v) 2 μ₀ := by
    have h := Lp.memLp (TauCeti.W1p.gradient v)
    dsimp only [TopologicalSpace.Opens.coe_mk] at h
    exact h
  have habs_int : |∫ s in (0 : ℝ)..x.1, TauCeti.W1p.gradient v s| ≤
      ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient v s| := by
    have hint_g : IntegrableOn (fun s ↦ |TauCeti.W1p.gradient v s|) (Set.Ioc 0 1) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      simpa only [Real.norm_eq_abs] using hgrad_mem.norm.integrable (by norm_num)
    refine (intervalIntegral.abs_integral_le_integral_abs x.2.1).trans ?_
    rw [intervalIntegral.integral_of_le x.2.1, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hint_g
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right x.2.2))
  have hg2 : MemLp (fun s ↦ |TauCeti.W1p.gradient v s|) (ENNReal.ofReal 2) μ₀ := by
    rw [ENNReal.ofReal_ofNat]
    simpa only [Real.norm_eq_abs] using hgrad_mem.norm
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ₀ := by
    rw [ENNReal.ofReal_ofNat]; exact memLp_const 1
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) h1_mem hg2
  have h1_norm : (∫ s, (1 : ℝ) ^ (2 : ℝ) ∂μ₀) ^ (1 / 2 : ℝ) = 1 := by
    simp [μ₀, measureReal_def]
  have hg_norm : (∫ s, |TauCeti.W1p.gradient v s| ^ (2 : ℝ) ∂μ₀) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ s in (0 : ℝ)..1, (TauCeti.W1p.gradient v s) ^ 2) := by
    rw [Real.sqrt_eq_rpow, iInt_eq]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [Real.rpow_two, sq_abs]
  rw [h1_norm, hg_norm, one_mul] at hcs
  have hcs' : ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient v s| ≤
      Real.sqrt (∫ s in (0 : ℝ)..1, (TauCeti.W1p.gradient v s) ^ 2) := by
    rw [iInt_eq]; simpa only [one_mul] using hcs
  calc |h1Rep v x|
      = |α + ∫ s in (0 : ℝ)..x.1, TauCeti.W1p.gradient v s| := by rw [hrep]
    _ ≤ |α| + |∫ s in (0 : ℝ)..x.1, TauCeti.W1p.gradient v s| := abs_add_le _ _
    _ ≤ |α| + ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient v s| := by linarith
    _ ≤ |α| + Real.sqrt (∫ s in (0 : ℝ)..1, (TauCeti.W1p.gradient v s) ^ 2) := by linarith

/-- **Theorem 4.2 (Unconditional `L^∞(0, 1)` stability)**: when `β = 0` and `0 < ε`,
`‖u_n^{(N)}‖_{L^∞(0, 1)} ≤ |α| + (1 / ε) √(2 E(u_n^{(0)}))`. -/
theorem cssr_linfty_bound {N : ℕ} {T ε α : ℝ} (G : TimeGrid N T)
    {n : ℕ} {u_n : Fin (N + 1) → H1Unit}
    (hε : 0 < ε)
    (hu0 : u_n 0 ∈ shallowReLUDirichletSet n α)
    (hmin : ∀ m : Fin N,
      isCssrStepMinimizer n ε (G.dt m) α 0 (u_n m.castSucc) (u_n m.succ))
    (x : Set.Icc (0 : ℝ) 1) :
    |h1Rep (u_n (Fin.last N)) x| ≤ |α| + (1 / ε) * Real.sqrt (2 * glEnergy ε (u_n 0)) := by
  have huN_mem : u_n (Fin.last N) ∈ shallowReLUDirichletSet n α := by
    cases N with
    | zero => exact hu0
    | succ k => exact ((isCssrStepMinimizer_iff _ _ _ _ _ _ _).mp (hmin (Fin.last k))).1
  have huN_left : h1Left (u_n (Fin.last N)) = α :=
    shallowReLUDirichletSet_subset_dirichlet n α huN_mem
  have h1 := abs_h1Rep_le_of_h1Left huN_left x
  have h2 := cssr_h1_seminorm_bound G hε hu0 hmin
  have h3 : Real.sqrt (∫ s in (0 : ℝ)..1, (TauCeti.W1p.gradient (u_n (Fin.last N)) s) ^ 2) ≤
      (1 / ε) * Real.sqrt (2 * glEnergy ε (u_n 0)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
    exact h2
  linarith

/-! ### 4. Non-Vacuity Witness on a Uniform Temporal Grid -/

/-- Uniform temporal partition `t_k = (k / N) T` on `[0, T]` for `0 < N` and `0 < T`. -/
def uniformTimeGrid {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) : TimeGrid N T where
  nodes k := (k : ℝ) / (N : ℝ) * T
  strictMono i j hij := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN_pos) hT
  node_zero := by simp
  node_last := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [div_self hN_ne]

/-- Definitional unfolding of `uniformTimeGrid`. -/
theorem uniformTimeGrid_def {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (uniformTimeGrid hN hT).nodes = fun k : Fin (N + 1) ↦ (k : ℝ) / (N : ℝ) * T := by rfl

private lemma exists_shallowReLU_const_one (n : ℕ) :
    ∃ u₁ : H1Unit, u₁ ∈ shallowReLUDirichletSet n 1 ∧
      (TauCeti.W1p.value u₁ : ℝ → ℝ) =ᵐ[μ₀] (fun _ ↦ 1) ∧
      (TauCeti.W1p.gradient u₁ : ℝ → ℝ) =ᵐ[μ₀] (fun _ ↦ 0) := by
  let b : Fin n → ℝ := fun i ↦ FreeKnotSpline.uniformKnots 0 1 n i.castSucc.succ
  have hb_eq : mkKnotVec b = FreeKnotSpline.uniformKnots 0 1 n := by
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · exact (mkKnotVec_zero b).trans (FreeKnotSpline.uniformKnots_zero 0 1 n).symm
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.succ_last]
        exact (mkKnotVec_last b).trans (FreeKnotSpline.uniformKnots_last 0 1 n).symm
      · exact mkKnotVec_interior b i
  have hsub : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 := by
    rw [hb_eq]; exact FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots zero_lt_one n
  have hexp1 : FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 1 0) = fun _ ↦ 1 := by
    funext x
    rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero]
    simp only [mkCoeffVec_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine ⟨shallowReLUH1 (mkKnotVec b) (mkCoeffVec 1 0), ?_, ?_, ?_⟩
  · rw [mem_shallowReLUDirichletSet_iff]; exact ⟨b, 0, hsub, rfl⟩
  · filter_upwards [value_ae_eq_shallowReLUH1 (mkKnotVec b) (mkCoeffVec 1 0)] with x hx
    rw [hx, hexp1]
  · filter_upwards [gradient_ae_eq_deriv_shallowReLUH1 (mkKnotVec b) (mkCoeffVec 1 0)] with x hx
    rw [hx, hexp1, deriv_const]

private lemma constOne_isCssrStepMinimizer {n : ℕ} {ε dt : ℝ} (hdt : 0 < dt) {u₁ : H1Unit}
    (hu₁_mem : u₁ ∈ shallowReLUDirichletSet n 1) (hE0 : glEnergy ε u₁ = 0) :
    isCssrStepMinimizer n ε dt 1 0 u₁ u₁ := by
  rw [isCssrStepMinimizer_iff]
  refine ⟨hu₁_mem, fun v _ ↦ ?_⟩
  have hid := cssStepFunctional_sub_eq ε dt u₁ v 0
  have hdt_nn : 0 ≤ (1 / 2 : ℝ) * (1 + 1 / dt) * l2NormSqUnit (v - u₁) := by
    have hdt1 : 0 ≤ 1 + 1 / dt := by linarith [one_div_pos.mpr hdt]
    exact mul_nonneg (mul_nonneg (by norm_num) hdt1) (l2NormSqUnit_nonneg _)
  have hEv_nn := glEnergy_nonneg ε v
  linarith

private lemma constOne_witness_on_grid {N : ℕ} {T ε : ℝ} (G : TimeGrid N T) (hε : 0 < ε) (n : ℕ) :
    ∃ u_n : Fin (N + 1) → H1Unit,
      isCssrInitialLS n 1 (fun _ ↦ 1) (u_n 0) ∧
      (∀ m : Fin N, isCssrStepMinimizer n ε (G.dt m) 1 0 (u_n m.castSucc) (u_n m.succ)) ∧
      glEnergy ε (u_n (Fin.last N)) ≤ glEnergy ε (u_n 0) ∧
      ∀ x : Set.Icc (0 : ℝ) 1,
        |h1Rep (u_n (Fin.last N)) x| ≤ 1 + (1 / ε) * Real.sqrt (2 * glEnergy ε (u_n 0)) := by
  obtain ⟨u₁, hu₁_mem, hu₁_val, hu₁_grad⟩ := exists_shallowReLU_const_one n
  have hE0 : glEnergy ε u₁ = 0 := by
    rw [glEnergy_def]
    have hg0 : ∫ x in (0 : ℝ)..1, ε ^ 2 * (TauCeti.W1p.gradient u₁ x) ^ 2 = 0 := by
      trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
      · exact iInt_congr_ae <| hu₁_grad.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring
      · exact intervalIntegral.integral_zero
    have hf0 : ∫ x in (0 : ℝ)..1, doubleWell (TauCeti.W1p.value u₁ x) = 0 := by
      trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
      · exact iInt_congr_ae <| hu₁_val.mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx, doubleWell_def]; norm_num
      · exact intervalIntegral.integral_zero
    rw [hg0, hf0]; ring
  have hls : isCssrInitialLS n 1 (fun _ ↦ 1) u₁ := by
    rw [isCssrInitialLS_iff]
    refine ⟨hu₁_mem, fun v _ ↦ ?_⟩
    have hl0 : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value u₁ x - 1) ^ 2 = 0 := by
      trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
      · exact iInt_congr_ae <| hu₁_val.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring
      · exact intervalIntegral.integral_zero
    have hr_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value v x - 1) ^ 2 :=
      mul_nonneg (by norm_num) (iInt_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))
    rw [hl0, mul_zero]; exact hr_nn
  have hstep : ∀ m : Fin N, isCssrStepMinimizer n ε (G.dt m) 1 0 u₁ u₁ := fun m ↦
    constOne_isCssrStepMinimizer (G.dt_pos m) hu₁_mem hE0
  let u_n : Fin (N + 1) → H1Unit := fun _ ↦ u₁
  exact ⟨u_n, hls, hstep,
    cssr_unconditional_energy_stability G (u_n := u_n) hu₁_mem hstep,
    by simpa using cssr_linfty_bound G (u_n := u_n) hε hu₁_mem hstep⟩

/-- Joint non-vacuity witness for `TimeGrid`, `isCssrInitialLS`, `isCssrStepMinimizer`,
`cssr_telescoping_energy_bound`, `cssr_unconditional_energy_stability`,
`cssr_h1_seminorm_bound`, and `cssr_linfty_bound` at the homogeneous equilibrium `u ≡ 1`. -/
theorem cssr_energy_stability_witness_exists {N : ℕ} (hN : 0 < N) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (n : ℕ) :
    ∃ (G : TimeGrid N T) (u_n : Fin (N + 1) → H1Unit),
      isCssrInitialLS n 1 (fun _ ↦ 1) (u_n 0) ∧
      (∀ m : Fin N, isCssrStepMinimizer n ε (G.dt m) 1 0 (u_n m.castSucc) (u_n m.succ)) ∧
      glEnergy ε (u_n (Fin.last N)) ≤ glEnergy ε (u_n 0) ∧
      ∀ x : Set.Icc (0 : ℝ) 1,
        |h1Rep (u_n (Fin.last N)) x| ≤ 1 + (1 / ε) * Real.sqrt (2 * glEnergy ε (u_n 0)) :=
  ⟨uniformTimeGrid hN hT, constOne_witness_on_grid (uniformTimeGrid hN hT) hε n⟩

end Papers.arxiv_2610_17553
