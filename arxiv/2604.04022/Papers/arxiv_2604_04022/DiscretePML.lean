module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, "A
   Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator", arXiv:2604.04022,
   https://arxiv.org/abs/2604.04022. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2604_04022.RegularizedDirac
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Discretized Staggered Space-Time PML Algorithm and Multi-Step Duality (`arXiv:2604.04022`)

Formalizes the fully discretized staggered space-time Perfectly Matched Layer (PML) wave-marching
algorithm (Section 3.5, Algorithm 1), concrete non-degenerate 2D grid instantiations, the exact
energy-weighted discrete forward–adjoint single-step duality identity (`energyInner_alg1Step`),
and the multi-step telescoping duality theorem (`energyInner_runAlg1`).

## Main declarations

- `Papers.arxiv_2604_04022.pmlFactor`: direction-dependent PML damping factor
  $\Lambda^\zeta_i = e^{-\alpha^\zeta_i \Delta t / 2}$.
- `Papers.arxiv_2604_04022.DiscretePATGrid`, `unitDiscretePATGrid2D`,
  `sampleDiscretePATGrid2D`: discrete spatial grid, PML damping, skew-adjoint directional
  derivative matrices $D^\zeta$, and self-adjoint smoothing matrix $\mathfrak{S}$.
- `Papers.arxiv_2604_04022.StaggeredState`, `alg1Step`, `runAlg1`: staggered space-time
  leapfrog PML time-stepping update (Algorithm 1).
- `Papers.arxiv_2604_04022.energyInner_alg1Step`, `alg1AdjHomStep`, `runAlg1AdjHom`,
  `energyInner_runAlg1`: single-step and multi-step energy-weighted discrete forward–adjoint
  duality identities for Algorithm 1.

## Source correspondence

- `main.tex`, Section 3.5 (Eq. (24) and Algorithm 1):
  `pmlFactor`, `DiscretePATGrid`, `StaggeredState`, `alg1Step`, `runAlg1`,
  `energyInner_alg1Step`, `energyInner_runAlg1`.
-/

@[expose] public section

namespace Papers.arxiv_2604_04022

open scoped Matrix

/-! ### Direction-Dependent PML Operator (Eq. 24) -/

/-- Direction-dependent Perfectly Matched Layer (PML) damping factor along coordinate $\zeta$:
$$\Lambda^\zeta_i = e^{-\alpha^\zeta_i \Delta t / 2}.$$ -/
noncomputable def pmlFactor {d N_i : ℕ} (α : Fin d → Fin N_i → ℝ) (dt : ℝ)
    (ζ : Fin d) (i : Fin N_i) : ℝ :=
  Real.exp (-α ζ i * dt / 2)

/-- Strict positivity of `pmlFactor`. -/
theorem pmlFactor_pos {d N_i : ℕ} (α : Fin d → Fin N_i → ℝ) (dt : ℝ)
    (ζ : Fin d) (i : Fin N_i) :
    0 < pmlFactor α dt ζ i :=
  Real.exp_pos _

/-- In the interior domain where the PML absorption $\alpha^\zeta_i = 0$, $\Lambda^\zeta_i = 1$. -/
theorem pmlFactor_eq_one_of_zero {d N_i : ℕ} {α : Fin d → Fin N_i → ℝ} {dt : ℝ}
    {ζ : Fin d} {i : Fin N_i} (hα : α ζ i = 0) :
    pmlFactor α dt ζ i = 1 := by
  simp [pmlFactor, hα]

/-- In absorbing PML layers ($\alpha^\zeta_i \ge 0$, $\Delta t \ge 0$), $\Lambda^\zeta_i \le 1$. -/
theorem pmlFactor_le_one {d N_i : ℕ} {α : Fin d → Fin N_i → ℝ} {dt : ℝ}
    {ζ : Fin d} {i : Fin N_i} (hα : 0 ≤ α ζ i) (hdt : 0 ≤ dt) :
    pmlFactor α dt ζ i ≤ 1 := by
  unfold pmlFactor
  rw [Real.exp_le_one_iff]
  have hmul : 0 ≤ α ζ i * dt := mul_nonneg hα hdt
  linarith

/-! ### Discretized Grid, Staggered State, and Algorithm 1 -/

/-- Discretized spatial grid and operator parameters for the staggered space-time PML wave
solver (Section 3.5, Algorithm 1). -/
structure DiscretePATGrid (d N_i : ℕ) where
  /-- Discrete sound speed $\bar{c}(\bX_i) > 0$. -/
  cBar : Fin N_i → ℝ
  /-- Positivity of $\bar{c}(\bX_i)$. -/
  cBar_pos : ∀ i, 0 < cBar i
  /-- Discrete ambient density $\bar{\rho}_0(\bX_i) > 0$. -/
  ρ₀Bar : Fin N_i → ℝ
  /-- Positivity of $\bar{\rho}_0(\bX_i)$. -/
  ρ₀Bar_pos : ∀ i, 0 < ρ₀Bar i
  /-- Uniform time step $\Delta t > 0$. -/
  dt : ℝ
  /-- Positivity of $\Delta t$. -/
  dt_pos : 0 < dt
  /-- Direction-dependent PML damping factors $\Lambda^\zeta(\bX_i)$. -/
  Lambda : Fin d → Fin N_i → ℝ
  /-- Directional spatial derivative matrices $\partial / \partial \zeta$, skew-adjoint on the
  periodic/PML computational grid: $(D^\zeta)^T = -D^\zeta$. -/
  D : Fin d → Matrix (Fin N_i) (Fin N_i) ℝ
  /-- Skew-adjointness of $D^\zeta$. -/
  D_skew : ∀ ζ, (D ζ)ᵀ = -D ζ
  /-- Self-adjoint spatial smoothing matrix $\mathfrak{S}$ ($\mathfrak{S}^T = \mathfrak{S}$). -/
  S : Matrix (Fin N_i) (Fin N_i) ℝ
  /-- Self-adjointness of $\mathfrak{S}$. -/
  S_symm : Sᵀ = S

/-- Concrete 2D instantiation of `DiscretePATGrid` on a single interior cell ($d = 2, N_i = 1$)
with unit wave speed, unit density, $\Delta t = 1$, zero spatial derivative, and identity
smoothing. -/
def unitDiscretePATGrid2D : DiscretePATGrid 2 1 where
  cBar _ := 1
  cBar_pos _ := zero_lt_one
  ρ₀Bar _ := 1
  ρ₀Bar_pos _ := zero_lt_one
  dt := 1
  dt_pos := zero_lt_one
  Lambda _ _ := 1
  D _ := 0
  D_skew _ := by simp
  S := 1
  S_symm := Matrix.transpose_one

/-- Non-degenerate 2D instantiation of `DiscretePATGrid` on a $4$-node grid ($d = 2, N_i = 4$)
with active PML boundary damping (`pmlFactor`), non-zero skew-symmetric central-difference
spatial derivative matrices $D^0, D^1$, and non-identity symmetric smoothing matrix
$\mathfrak{S}$. -/
noncomputable def sampleDiscretePATGrid2D : DiscretePATGrid 2 4 where
  cBar := ![1.5, 1.5, 1.5, 1.5]
  cBar_pos i := by fin_cases i <;> simp <;> norm_num
  ρ₀Bar := ![1.0, 1.0, 1.0, 1.0]
  ρ₀Bar_pos i := by fin_cases i <;> simp <;> norm_num
  dt := 0.08
  dt_pos := by norm_num
  Lambda := pmlFactor (fun _ i ↦ if i = 0 ∨ i = 3 then 2.0 else 0) 0.08
  D ζ :=
    if ζ = 0 then
      !![0, 1 / 2, 0, -1 / 2;
        -1 / 2, 0, 1 / 2, 0;
        0, -1 / 2, 0, 1 / 2;
        1 / 2, 0, -1 / 2, 0]
    else
      !![0, 0, 1 / 2, -1 / 2;
        0, 0, -1 / 2, 1 / 2;
        -1 / 2, 1 / 2, 0, 0;
        1 / 2, -1 / 2, 0, 0]
  D_skew ζ := by
    fin_cases ζ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  S :=
    !![1, 1 / 4, 0, 1 / 4;
      1 / 4, 1, 1 / 4, 0;
      0, 1 / 4, 1, 1 / 4;
      1 / 4, 0, 1 / 4, 1]
  S_symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Verification that `sampleDiscretePATGrid2D` has non-zero directional derivative operator
$D^0 \neq 0$. -/
theorem sampleDiscretePATGrid2D_D_ne_zero :
    sampleDiscretePATGrid2D.D 0 ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sampleDiscretePATGrid2D] at h01

/-- Staggered space-time wavefield state $(\bar{\bu}, \bar{\bro}, \bar{p})$ at a discrete step
of Algorithm 1. -/
structure StaggeredState (d N_i : ℕ) where
  /-- Directional particle velocity field $\bar{u}^\zeta(\bX_i)$. -/
  u : Fin d → Fin N_i → ℝ
  /-- Split directional acoustic density field $\bar{\rho}^\zeta(\bX_i)$. -/
  ρ : Fin d → Fin N_i → ℝ
  /-- Scalar acoustic pressure field $\bar{p}(\bX_i)$. -/
  p : Fin N_i → ℝ

/-- Zero initial Cauchy state $\bar{p} = 0$, $\bar{\bro} = 0$, $\bar{\bu} = 0$
(Algorithm 1, line 2). -/
def zeroStaggeredState (d N_i : ℕ) : StaggeredState d N_i where
  u _ _ := 0
  ρ _ _ := 0
  p _ := 0

/-- Velocity update half-step of Algorithm 1 (line 4):
$$\bar{u}^\zeta_{\mathrm{next}}(\bX) = \Lambda^\zeta \left[\Lambda^\zeta \bar{u}^\zeta(\bX) -
\Delta t\,\frac{1}{\bar{\rho}_0(\bX)} (D^\zeta \bar{p})(\bX)\right] +
\Delta t\,\bar{\mathcal{S}}_f^\zeta(\bX).$$ -/
noncomputable def alg1VelocityUpdate {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (st : StaggeredState d N_i) (Sf : Fin d → Fin N_i → ℝ) :
    Fin d → Fin N_i → ℝ :=
  fun ζ i ↦
    G.Lambda ζ i * (G.Lambda ζ i * st.u ζ i -
      G.dt * (1 / G.ρ₀Bar i) * (G.D ζ *ᵥ st.p) i) + G.dt * Sf ζ i

/-- One complete time step of Algorithm 1 (lines 4–6) advancing $(\bar{\bu}, \bar{\bro}, \bar{p})$
with force source $\bar{\mathcal{S}}_f$ and split mass source $\bar{\mathcal{S}}_m$. -/
noncomputable def alg1Step {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (st : StaggeredState d N_i)
    (Sf : Fin d → Fin N_i → ℝ) (Sm : Fin d → Fin N_i → ℝ) :
    StaggeredState d N_i :=
  let uNext := alg1VelocityUpdate G st Sf
  let ρNext : Fin d → Fin N_i → ℝ := fun ζ i ↦
    G.Lambda ζ i * (G.Lambda ζ i * st.ρ ζ i -
      G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ uNext ζ) i) + G.dt * Sm ζ i
  { u := uNext
    ρ := ρNext
    p := fun i ↦ G.cBar i ^ 2 * ∑ ζ : Fin d, ρNext ζ i }

/-- Trajectory generated by running Algorithm 1 for $n$ steps starting from `zeroStaggeredState`
given time-indexed sources `(Sf_seq, Sm_seq)`. -/
noncomputable def runAlg1 {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (Sf_seq Sm_seq : ℕ → Fin d → Fin N_i → ℝ) : ℕ → StaggeredState d N_i
  | 0 => zeroStaggeredState d N_i
  | n + 1 => alg1Step G (runAlg1 G Sf_seq Sm_seq n) (Sf_seq n) (Sm_seq n)

/-! ### Acoustic Energy Inner Product and Single-Step Discrete Adjointness -/

/-- Acoustic energy-weighted inner product between two staggered wavefield states
$(\bu, \bro, p)$ and $(\tilde{\bu}, \tilde{\bro}, \tilde{p})$:
$$\langle (\bu, \bro, p), (\tilde{\bu}, \tilde{\bro}, \tilde{p}) \rangle_E =
\sum_{\zeta, i} \bar{\rho}_{0,i}\,u^\zeta_i\,\tilde{u}^\zeta_i +
\sum_{\zeta, i} \frac{1}{\bar{\rho}_{0,i}}\,\rho^\zeta_i\,\tilde{\rho}^\zeta_i +
\sum_i \frac{1}{\bar{c}_i^2 \bar{\rho}_{0,i}}\,p_i\,\tilde{p}_i.$$ -/
noncomputable def energyInner {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (a b : StaggeredState d N_i) : ℝ :=
  (∑ ζ : Fin d, ∑ i : Fin N_i, G.ρ₀Bar i * a.u ζ i * b.u ζ i) +
  (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) * a.ρ ζ i * b.ρ ζ i) +
  (∑ i : Fin N_i, (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) * a.p i * b.p i)

/-- Left vanishing of `energyInner` at `zeroStaggeredState`. -/
@[simp]
theorem energyInner_zero_left {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (b : StaggeredState d N_i) :
    energyInner G (zeroStaggeredState d N_i) b = 0 := by
  simp [energyInner, zeroStaggeredState]

/-- Right vanishing of `energyInner` at `zeroStaggeredState`. -/
@[simp]
theorem energyInner_zero_right {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (a : StaggeredState d N_i) :
    energyInner G a (zeroStaggeredState d N_i) = 0 := by
  simp [energyInner, zeroStaggeredState]

/-- Source-free homogeneous velocity half-step. -/
noncomputable def halfStepA {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (st : StaggeredState d N_i) : StaggeredState d N_i where
  u := alg1VelocityUpdate G st (fun _ _ ↦ 0)
  ρ := st.ρ
  p := st.p

/-- Exact transpose of `halfStepA` with respect to `energyInner G`. -/
noncomputable def halfStepA_adj {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (st : StaggeredState d N_i) : StaggeredState d N_i where
  u ζ i := G.Lambda ζ i ^ 2 * st.u ζ i
  ρ := st.ρ
  p i := st.p i + G.dt * G.cBar i ^ 2 * G.ρ₀Bar i *
    ∑ ζ : Fin d, (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * st.u ζ k)) i

/-- Source-free homogeneous density-and-pressure half-step. -/
noncomputable def halfStepB {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (st : StaggeredState d N_i) : StaggeredState d N_i :=
  let ρNext : Fin d → Fin N_i → ℝ := fun ζ i ↦
    G.Lambda ζ i * (G.Lambda ζ i * st.ρ ζ i -
      G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ st.u ζ) i)
  { u := st.u
    ρ := ρNext
    p := fun i ↦ G.cBar i ^ 2 * ∑ ζ : Fin d, ρNext ζ i }

/-- Exact transpose of `halfStepB` with respect to `energyInner G`. -/
noncomputable def halfStepB_adj {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (st : StaggeredState d N_i) : StaggeredState d N_i where
  u ζ i := st.u ζ i + G.dt * (1 / G.ρ₀Bar i) *
    (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * (st.ρ ζ k + st.p k))) i
  ρ ζ i := G.Lambda ζ i ^ 2 * (st.ρ ζ i + st.p i)
  p _ := 0

/-- Helper identity: skew-adjointness $(D^\zeta)^T = -D^\zeta$ yields
$\sum_i x_i (D^\zeta y)_i = -\sum_i y_i (D^\zeta x)_i$. -/
private lemma sum_mul_mulVec_skew {N_i : ℕ} {M : Matrix (Fin N_i) (Fin N_i) ℝ}
    (hM : Mᵀ = -M) (x y : Fin N_i → ℝ) :
    ∑ i : Fin N_i, x i * (M *ᵥ y) i = -∑ i : Fin N_i, y i * (M *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M j i = -M i j := by
    have h := congrFun (congrFun hM i) j
    simpa using h
  rw [hij]
  ring

/-- Helper identity: symmetry $S^T = S$ yields
$\sum_i (S x)_i y_i = \sum_i x_i (S y)_i$. -/
private lemma sum_mulVec_mul_symm {N_i : ℕ} {S : Matrix (Fin N_i) (Fin N_i) ℝ}
    (hS : Sᵀ = S) (x y : Fin N_i → ℝ) :
    ∑ i : Fin N_i, (S *ᵥ x) i * y i = ∑ i : Fin N_i, x i * (S *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : S i j = S j i := by
    have h := congrFun (congrFun hS j) i
    simpa using h
  rw [hij]
  ring

/-- Exact energy-inner-product adjointness of `halfStepA` and `halfStepA_adj`. -/
theorem energyInner_halfStepA {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (a b : StaggeredState d N_i) :
    energyInner G (halfStepA G a) b = energyInner G a (halfStepA_adj G b) := by
  unfold energyInner halfStepA halfStepA_adj alg1VelocityUpdate
  simp only [mul_zero, add_zero]
  have hu : (∑ ζ : Fin d, ∑ i : Fin N_i,
      G.ρ₀Bar i * (G.Lambda ζ i * (G.Lambda ζ i * a.u ζ i -
        G.dt * (1 / G.ρ₀Bar i) * (G.D ζ *ᵥ a.p) i)) * b.u ζ i) =
      (∑ ζ : Fin d, ∑ i : Fin N_i, G.ρ₀Bar i * a.u ζ i * (G.Lambda ζ i ^ 2 * b.u ζ i)) -
      G.dt * ∑ ζ : Fin d, ∑ i : Fin N_i,
        (G.Lambda ζ i * b.u ζ i) * (G.D ζ *ᵥ a.p) i := by
    have h1 : ∀ ζ : Fin d, ∀ i : Fin N_i,
        G.ρ₀Bar i * (G.Lambda ζ i * (G.Lambda ζ i * a.u ζ i -
          G.dt * (1 / G.ρ₀Bar i) * (G.D ζ *ᵥ a.p) i)) * b.u ζ i =
        G.ρ₀Bar i * a.u ζ i * (G.Lambda ζ i ^ 2 * b.u ζ i) -
          G.dt * ((G.Lambda ζ i * b.u ζ i) * (G.D ζ *ᵥ a.p) i) := by
      intro ζ i
      have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
      field_simp [hρ]
    simp_rw [h1, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
  have hp : (∑ i : Fin N_i, (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) * a.p i *
      (b.p i + G.dt * G.cBar i ^ 2 * G.ρ₀Bar i *
        ∑ ζ : Fin d, (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * b.u ζ k)) i)) =
      (∑ i : Fin N_i, (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) * a.p i * b.p i) +
      G.dt * ∑ ζ : Fin d, ∑ i : Fin N_i,
        a.p i * (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * b.u ζ k)) i := by
    have h2 : ∀ i : Fin N_i,
        (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) * a.p i *
          (b.p i + G.dt * G.cBar i ^ 2 * G.ρ₀Bar i *
            ∑ ζ : Fin d, (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * b.u ζ k)) i) =
        (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) * a.p i * b.p i +
          G.dt * ∑ ζ : Fin d, a.p i * (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * b.u ζ k)) i := by
      intro i
      have hc : G.cBar i ≠ 0 := (G.cBar_pos i).ne'
      have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
      rw [mul_add]
      congr 1
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      field_simp [hc, hρ]
    simp_rw [h2, Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hskew : ∀ ζ : Fin d,
      (∑ i : Fin N_i, (G.Lambda ζ i * b.u ζ i) * (G.D ζ *ᵥ a.p) i) =
      -(∑ i : Fin N_i, a.p i * (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * b.u ζ k)) i) :=
    fun ζ ↦ sum_mul_mulVec_skew (G.D_skew ζ) (fun k ↦ G.Lambda ζ k * b.u ζ k) a.p
  simp_rw [hskew] at hu
  rw [hu, hp]
  simp only [Finset.sum_neg_distrib]
  ring

/-- Exact energy-inner-product adjointness of `halfStepB` and `halfStepB_adj`. -/
theorem energyInner_halfStepB {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (a b : StaggeredState d N_i) :
    energyInner G (halfStepB G a) b = energyInner G a (halfStepB_adj G b) := by
  unfold energyInner halfStepB halfStepB_adj
  dsimp only
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  set w : Fin d → Fin N_i → ℝ := fun ζ i ↦ b.ρ ζ i + b.p i
  have hmerge :
      (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) *
        (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
          G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * b.ρ ζ i) +
      (∑ i : Fin N_i, (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) *
        (G.cBar i ^ 2 * ∑ ζ : Fin d, G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
          G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * b.p i) =
      ∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) *
        (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
          G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * w ζ i := by
    have hp_simp : ∀ i : Fin N_i,
        (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) *
          (G.cBar i ^ 2 * ∑ ζ : Fin d, G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * b.p i =
        ∑ ζ : Fin d, (1 / G.ρ₀Bar i) *
          (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * b.p i := by
      intro i
      have hc : G.cBar i ≠ 0 := (G.cBar_pos i).ne'
      have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      field_simp [hc, hρ]
    simp_rw [hp_simp]
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hinner_i : ∀ i : Fin N_i,
        (∑ ζ : Fin d, (1 / G.ρ₀Bar i) *
          (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * b.ρ ζ i) +
        (∑ ζ : Fin d, (1 / G.ρ₀Bar i) *
          (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * b.p i) =
        ∑ ζ : Fin d, (1 / G.ρ₀Bar i) *
          (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * w ζ i := by
      intro i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      dsimp [w]
      ring
    simp_rw [hinner_i]
    rw [Finset.sum_comm]
  rw [add_assoc, hmerge]
  have hdecomp :
      (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) *
        (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
          G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * w ζ i) =
      (∑ ζ : Fin d, ∑ i : Fin N_i,
        (1 / G.ρ₀Bar i) * a.ρ ζ i * (G.Lambda ζ i ^ 2 * w ζ i)) -
      G.dt * ∑ ζ : Fin d, ∑ i : Fin N_i,
        (G.Lambda ζ i * w ζ i) * (G.D ζ *ᵥ a.u ζ) i := by
    have h1 : ∀ ζ : Fin d, ∀ i : Fin N_i,
        (1 / G.ρ₀Bar i) *
          (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ a.u ζ) i)) * w ζ i =
        (1 / G.ρ₀Bar i) * a.ρ ζ i * (G.Lambda ζ i ^ 2 * w ζ i) -
          G.dt * ((G.Lambda ζ i * w ζ i) * (G.D ζ *ᵥ a.u ζ) i) := by
      intro ζ i
      have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
      field_simp [hρ]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hu_rhs :
      (∑ ζ : Fin d, ∑ i : Fin N_i, G.ρ₀Bar i * a.u ζ i *
        (b.u ζ i + G.dt * (1 / G.ρ₀Bar i) *
          (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * w ζ k)) i)) =
      (∑ ζ : Fin d, ∑ i : Fin N_i, G.ρ₀Bar i * a.u ζ i * b.u ζ i) +
      G.dt * ∑ ζ : Fin d, ∑ i : Fin N_i,
        a.u ζ i * (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * w ζ k)) i := by
    have h2 : ∀ ζ : Fin d, ∀ i : Fin N_i,
        G.ρ₀Bar i * a.u ζ i *
          (b.u ζ i + G.dt * (1 / G.ρ₀Bar i) *
            (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * w ζ k)) i) =
        G.ρ₀Bar i * a.u ζ i * b.u ζ i +
          G.dt * (a.u ζ i * (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * w ζ k)) i) := by
      intro ζ i
      have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
      field_simp [hρ]
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hskew : ∀ ζ : Fin d,
      (∑ i : Fin N_i, (G.Lambda ζ i * w ζ i) * (G.D ζ *ᵥ a.u ζ) i) =
      -(∑ i : Fin N_i, a.u ζ i * (G.D ζ *ᵥ (fun k ↦ G.Lambda ζ k * w ζ k)) i) :=
    fun ζ ↦ sum_mul_mulVec_skew (G.D_skew ζ) (fun k ↦ G.Lambda ζ k * w ζ k) (a.u ζ)
  simp_rw [hskew] at hdecomp
  rw [hdecomp, hu_rhs]
  dsimp [w]
  simp only [Finset.sum_neg_distrib]
  ring

/-- Exact single-step discrete duality identity for inhomogeneous Algorithm 1:
for any forward state `a`, adjoint state `b`, and sources `(Sf, Sm)`,
$$\langle \mathrm{alg1Step}(a; \mathcal{S}_f, \mathcal{S}_m),\, b \rangle_E =
\langle a,\, \mathrm{halfStepA\_adj}(\mathrm{halfStepB\_adj}(b)) \rangle_E +
\Delta t \sum_{\zeta, i} \bar{\rho}_{0,i}\,\mathcal{S}_{f,\zeta,i}\,
(\mathrm{halfStepB\_adj}(b))_{u,\zeta,i} +
\Delta t \sum_{\zeta, i} \frac{1}{\bar{\rho}_{0,i}}\,\mathcal{S}_{m,\zeta,i}\,
(b_{\rho,\zeta,i} + b_{p,i}).$$ -/
theorem energyInner_alg1Step {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (a b : StaggeredState d N_i)
    (Sf Sm : Fin d → Fin N_i → ℝ) :
    energyInner G (alg1Step G a Sf Sm) b =
      energyInner G a (halfStepA_adj G (halfStepB_adj G b)) +
        G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          G.ρ₀Bar i * Sf ζ i * (halfStepB_adj G b).u ζ i) +
        G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          (1 / G.ρ₀Bar i) * Sm ζ i * (b.ρ ζ i + b.p i)) := by
  let a₁ : StaggeredState d N_i :=
    { u := fun ζ i ↦ (halfStepA G a).u ζ i + G.dt * Sf ζ i
      ρ := a.ρ
      p := a.p }
  have hstepB :
      energyInner G (alg1Step G a Sf Sm) b =
      energyInner G (halfStepB G a₁) b +
        G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          (1 / G.ρ₀Bar i) * Sm ζ i * (b.ρ ζ i + b.p i)) := by
    unfold energyInner alg1Step halfStepB a₁ halfStepA
    dsimp only
    have hp_split :
        (∑ i : Fin N_i, (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) *
          (G.cBar i ^ 2 * ∑ ζ : Fin d,
            (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
              G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i) +
              G.dt * Sm ζ i)) * b.p i) =
        (∑ i : Fin N_i, (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) *
          (G.cBar i ^ 2 * ∑ ζ : Fin d,
            (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
              G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i))) * b.p i) +
        G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          (1 / G.ρ₀Bar i) * Sm ζ i * b.p i) := by
      have hterm : ∀ i : Fin N_i,
          (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) *
            (G.cBar i ^ 2 * ∑ ζ : Fin d,
              (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
                G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i) +
                G.dt * Sm ζ i)) * b.p i =
          (1 / (G.cBar i ^ 2 * G.ρ₀Bar i)) *
            (G.cBar i ^ 2 * ∑ ζ : Fin d,
              (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
                G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i))) * b.p i +
            G.dt * ∑ ζ : Fin d, (1 / G.ρ₀Bar i) * Sm ζ i * b.p i := by
        intro i
        have hc : G.cBar i ≠ 0 := (G.cBar_pos i).ne'
        have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
        rw [Finset.sum_add_distrib, mul_add, mul_add, add_mul]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        field_simp [hc, hρ]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    have hρ_split :
        (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) *
          (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i) +
            G.dt * Sm ζ i) * b.ρ ζ i) =
        (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) *
          (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
            G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i)) * b.ρ ζ i) +
        G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) * Sm ζ i * b.ρ ζ i) := by
      have hterm : ∀ ζ : Fin d, ∀ i : Fin N_i,
          (1 / G.ρ₀Bar i) *
            (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
              G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i) +
              G.dt * Sm ζ i) * b.ρ ζ i =
          (1 / G.ρ₀Bar i) *
            (G.Lambda ζ i * (G.Lambda ζ i * a.ρ ζ i -
              G.dt * G.ρ₀Bar i * (G.D ζ *ᵥ alg1VelocityUpdate G a Sf ζ) i)) * b.ρ ζ i +
            G.dt * ((1 / G.ρ₀Bar i) * Sm ζ i * b.ρ ζ i) := by
        intro ζ i
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
    have hu_vec : ∀ ζ : Fin d,
        alg1VelocityUpdate G a Sf ζ =
        fun i ↦ alg1VelocityUpdate G a (fun _ _ ↦ 0) ζ i + G.dt * Sf ζ i := by
      intro ζ
      ext i
      simp [alg1VelocityUpdate]
    rw [hp_split, hρ_split]
    have hsum_merge :
        (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) * Sm ζ i * b.ρ ζ i) +
        (∑ ζ : Fin d, ∑ i : Fin N_i, (1 / G.ρ₀Bar i) * Sm ζ i * b.p i) =
        ∑ ζ : Fin d, ∑ i : Fin N_i,
          (1 / G.ρ₀Bar i) * Sm ζ i * (b.ρ ζ i + b.p i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hu_vec]
    rw [← hsum_merge]
    ring
  have ha₁_inner :
      energyInner G a₁ (halfStepB_adj G b) =
      energyInner G a (halfStepA_adj G (halfStepB_adj G b)) +
        G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          G.ρ₀Bar i * Sf ζ i * (halfStepB_adj G b).u ζ i) := by
    rw [← energyInner_halfStepA]
    unfold energyInner a₁
    dsimp only
    have hu_split :
        (∑ ζ : Fin d, ∑ i : Fin N_i,
          G.ρ₀Bar i * ((halfStepA G a).u ζ i + G.dt * Sf ζ i) * (halfStepB_adj G b).u ζ i) =
        (∑ ζ : Fin d, ∑ i : Fin N_i,
          G.ρ₀Bar i * (halfStepA G a).u ζ i * (halfStepB_adj G b).u ζ i) +
        G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          G.ρ₀Bar i * Sf ζ i * (halfStepB_adj G b).u ζ i) := by
      have hterm : ∀ ζ : Fin d, ∀ i : Fin N_i,
          G.ρ₀Bar i * ((halfStepA G a).u ζ i + G.dt * Sf ζ i) * (halfStepB_adj G b).u ζ i =
          G.ρ₀Bar i * (halfStepA G a).u ζ i * (halfStepB_adj G b).u ζ i +
            G.dt * (G.ρ₀Bar i * Sf ζ i * (halfStepB_adj G b).u ζ i) := by
        intro ζ i
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
    rw [hu_split]
    have hρp : (halfStepA G a).ρ = a.ρ ∧ (halfStepA G a).p = a.p := ⟨rfl, rfl⟩
    rw [hρp.1, hρp.2]
    ring
  rw [hstepB, energyInner_halfStepB, ha₁_inner]

/-! ### Multi-Step Homogeneous Adjoint Propagation and Trajectory Duality -/

/-- One homogeneous backward adjoint step of Algorithm 1 (transpose of `halfStepB ∘ halfStepA`). -/
noncomputable def alg1AdjHomStep {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (b : StaggeredState d N_i) : StaggeredState d N_i :=
  halfStepA_adj G (halfStepB_adj G b)

/-- Multi-step homogeneous adjoint trajectory obtained by applying `alg1AdjHomStep` $k$ times
backward from terminal dual state `b_T`. -/
noncomputable def runAlg1AdjHom {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (b_T : StaggeredState d N_i) : ℕ → StaggeredState d N_i
  | 0 => b_T
  | k + 1 => alg1AdjHomStep G (runAlg1AdjHom G b_T k)

/-- Inductively shifted multi-step energy-weighted duality identity between `runAlg1` and
`runAlg1AdjHom`. -/
theorem energyInner_runAlg1_shift {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (Sf_seq Sm_seq : ℕ → Fin d → Fin N_i → ℝ) (b_T : StaggeredState d N_i)
    (m k : ℕ) :
    energyInner G (runAlg1 G Sf_seq Sm_seq m) (runAlg1AdjHom G b_T k) =
      ∑ t ∈ Finset.range m,
        (G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          G.ρ₀Bar i * Sf_seq t ζ i *
            (halfStepB_adj G (runAlg1AdjHom G b_T (k + (m - 1 - t)))).u ζ i) +
         G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          (1 / G.ρ₀Bar i) * Sm_seq t ζ i *
            ((runAlg1AdjHom G b_T (k + (m - 1 - t))).ρ ζ i +
              (runAlg1AdjHom G b_T (k + (m - 1 - t))).p i))) := by
  induction m generalizing k with
  | zero =>
    simp [runAlg1]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [runAlg1]
    rw [energyInner_alg1Step]
    have hadj : halfStepA_adj G (halfStepB_adj G (runAlg1AdjHom G b_T k)) =
        runAlg1AdjHom G b_T (k + 1) := rfl
    rw [hadj, ih (k + 1)]
    have hsum_eq :
        (∑ t ∈ Finset.range m,
          (G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
            G.ρ₀Bar i * Sf_seq t ζ i *
              (halfStepB_adj G (runAlg1AdjHom G b_T (k + 1 + (m - 1 - t)))).u ζ i) +
           G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
            (1 / G.ρ₀Bar i) * Sm_seq t ζ i *
              ((runAlg1AdjHom G b_T (k + 1 + (m - 1 - t))).ρ ζ i +
                (runAlg1AdjHom G b_T (k + 1 + (m - 1 - t))).p i)))) =
        (∑ t ∈ Finset.range m,
          (G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
            G.ρ₀Bar i * Sf_seq t ζ i *
              (halfStepB_adj G (runAlg1AdjHom G b_T (k + (m + 1 - 1 - t)))).u ζ i) +
           G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
            (1 / G.ρ₀Bar i) * Sm_seq t ζ i *
              ((runAlg1AdjHom G b_T (k + (m + 1 - 1 - t))).ρ ζ i +
                (runAlg1AdjHom G b_T (k + (m + 1 - 1 - t))).p i)))) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t < m := Finset.mem_range.mp ht
      have hidx : k + 1 + (m - 1 - t) = k + (m + 1 - 1 - t) := by omega
      rw [hidx]
    have hlast : k + (m + 1 - 1 - m) = k := by omega
    rw [hsum_eq, hlast]
    ring

/-- Multi-step discrete energy-weighted forward–adjoint reciprocity identity over $N_t$ time
steps of Algorithm 1:
$$\langle \mathrm{runAlg1}(G, \mathcal{S}_f, \mathcal{S}_m, N_t),\, b_T \rangle_E =
\sum_{t=0}^{N_t - 1} \Delta t \left(
  \sum_{\zeta, i} \bar{\rho}_{0,i}\,\mathcal{S}_{f,t,\zeta,i}\,
    (\mathrm{halfStepB\_adj}(b_{N_t - 1 - t}))_{u,\zeta,i} +
  \sum_{\zeta, i} \frac{1}{\bar{\rho}_{0,i}}\,\mathcal{S}_{m,t,\zeta,i}\,
    ((b_{N_t - 1 - t})_{\rho,\zeta,i} + (b_{N_t - 1 - t})_{p,i})
\right),$$
where $b_k = \mathrm{runAlg1AdjHom}(G, b_T, k)$. -/
theorem energyInner_runAlg1 {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (Sf_seq Sm_seq : ℕ → Fin d → Fin N_i → ℝ) (b_T : StaggeredState d N_i)
    (N_t : ℕ) :
    energyInner G (runAlg1 G Sf_seq Sm_seq N_t) b_T =
      ∑ t ∈ Finset.range N_t,
        (G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          G.ρ₀Bar i * Sf_seq t ζ i *
            (halfStepB_adj G (runAlg1AdjHom G b_T (N_t - 1 - t))).u ζ i) +
         G.dt * (∑ ζ : Fin d, ∑ i : Fin N_i,
          (1 / G.ρ₀Bar i) * Sm_seq t ζ i *
            ((runAlg1AdjHom G b_T (N_t - 1 - t)).ρ ζ i +
              (runAlg1AdjHom G b_T (N_t - 1 - t)).p i))) := by
  simpa only [runAlg1AdjHom, zero_add] using energyInner_runAlg1_shift G Sf_seq Sm_seq b_T N_t 0

end Papers.arxiv_2604_04022
