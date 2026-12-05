
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Gatti, Giacomo Como, "On the dynamic
   behavior of the network SIRS epidemic model", arXiv:2604.21065,
   https://arxiv.org/abs/2604.21065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.NagumoViability
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Network SIRS Epidemic Model: Definitions and Well-Posedness (`arXiv:2604.21065v1`, Section II)

This module formalizes Section II, the foundational definitions of
Section III, and Appendix A of Giulia Gatti
and Giacomo Como, *"On the dynamic behavior of the network SIRS epidemic model"*
(`arXiv:2604.21065v1`):

1. **Full and reduced network SIRS dynamical systems**:
   - `sirsVectorField` (Equation (1)),
   - `sirsStateSpace` (Equation (2)),
   - `sirsReducedVectorField` (Equations (3)–(4)),
   - `sirsReducedStateSpace` and the state-space reduction bijection
     `sirsStateSpaceEquivReduced`.
2. **Equilibrium and fixed-point operators**:
   - `diseaseFreeEquilibrium`, `IsSIRSEquilibrium`, `IsEndemicEquilibrium`,
   - `sirsYBar`, `sirsBox` ($\mathcal{Y}_\alpha$), `sirsPsi` (Equation (5)),
     `sirsPhi` (Equation (6)), `sirsIter` (Equation (7)),
   - `scaledInteractionMatrix` ($[\gamma]^{-1} W$), `rateRatio` ($[\delta]^{-1} \gamma$), and
     `basicReproductionNumber` ($R_0 = \rho([\gamma]^{-1} W)$, Equation (9)).
3. **Well-posedness and positive invariance (Lemma 1, Appendix A)**:
   - Conservation of total population fraction per node (`sirsVectorField_sum_eq_zero`,
     `sum_invariant_of_hasDerivWithinAt`, Equation (15) `\label{somma_invariante}`),
   - Forward invariance of $\mathcal{X}$ (`mem_sirsStateSpace_of_hasDerivWithinAt`) via the
     boundary inward-pointing / Nagumo tangent-cone condition,
   - Global existence and uniqueness of trajectories in $\mathcal{X}$ for all $t \ge 0$
     (`lemma_well_pos`).
-/

public section

namespace Papers.arxiv_2604_21065

open Filter Function Matrix Metric Real Set Topology
open scoped ContDiff Matrix NNReal Topology

noncomputable section

variable {V : Type*}

/-! ### 1. State Spaces and Full / Reduced Network SIRS Vector Fields -/

/-- Full state `(x, y, z)` of the network SIRS epidemic model over node set `V`, where `x i`,
`y i`, and `z i` denote the susceptible, infected, and recovered fractions in population `i`. -/
abbrev SIRSState (V : Type*) := (V → ℝ) × (V → ℝ) × (V → ℝ)

/-- Reduced state `(y, z)` of the network SIRS epidemic model over node set `V`, obtained by
eliminating `x = 1 - y - z`. -/
abbrev SIRSReducedState (V : Type*) := (V → ℝ) × (V → ℝ)

/-- State space $\mathcal{X} = \{(x, y, z) \in \mathbb{R}_+^V \times \mathbb{R}_+^V \times
\mathbb{R}_+^V : x + y + z = \mathbf{1}\}$ (Equation (2)). -/
def sirsStateSpace (V : Type*) : Set (SIRSState V) :=
  {p | (∀ i, 0 ≤ p.1 i ∧ 0 ≤ p.2.1 i ∧ 0 ≤ p.2.2 i) ∧ ∀ i, p.1 i + p.2.1 i + p.2.2 i = 1}

/-- Reduced state space $\mathcal{X}' = \{(y, z) \in \mathbb{R}_+^V \times \mathbb{R}_+^V :
y + z \le \mathbf{1}\}$. -/
def sirsReducedStateSpace (V : Type*) : Set (SIRSReducedState V) :=
  {q | ∀ i, 0 ≤ q.1 i ∧ 0 ≤ q.2 i ∧ q.1 i + q.2 i ≤ 1}

@[simp]
theorem mem_sirsStateSpace_iff {p : SIRSState V} :
    p ∈ sirsStateSpace V ↔
      (∀ i, 0 ≤ p.1 i ∧ 0 ≤ p.2.1 i ∧ 0 ≤ p.2.2 i) ∧ ∀ i, p.1 i + p.2.1 i + p.2.2 i = 1 :=
  Iff.rfl

@[simp]
theorem mem_sirsReducedStateSpace_iff {q : SIRSReducedState V} :
    q ∈ sirsReducedStateSpace V ↔ ∀ i, 0 ≤ q.1 i ∧ 0 ≤ q.2 i ∧ q.1 i + q.2 i ≤ 1 :=
  Iff.rfl

theorem mem_sirsStateSpace_le_one {p : SIRSState V} (hp : p ∈ sirsStateSpace V) (i : V) :
    p.1 i ≤ 1 ∧ p.2.1 i ≤ 1 ∧ p.2.2 i ≤ 1 := by
  obtain ⟨hx, hy, hz⟩ := hp.1 i
  have hs := hp.2 i
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sirsStateSpace_add_eq_one {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    p.1 + p.2.1 + p.2.2 = 1 := by ext i; exact hp.2 i

theorem sirsStateSpace_x_eq {p : SIRSState V} (hp : p ∈ sirsStateSpace V) (i : V) :
    p.1 i = 1 - p.2.1 i - p.2.2 i := by linarith [hp.2 i]

/-- Projection map $\Theta(x, y, z) = (y, z)$ from the full state space to the reduced state
space. -/
def sirsToReduced (p : SIRSState V) : SIRSReducedState V := p.2

theorem sirsToReduced_def (p : SIRSState V) : sirsToReduced p = p.2 := by rfl

/-- Reconstruction map $\Theta^{-1}(y, z) = (\mathbf{1} - y - z, y, z)$ from the reduced state
space to the full state space. -/
def sirsFromReduced (q : SIRSReducedState V) : SIRSState V :=
  (fun i ↦ 1 - q.1 i - q.2 i, q.1, q.2)

theorem sirsFromReduced_def (q : SIRSReducedState V) :
    sirsFromReduced q = (fun i ↦ 1 - q.1 i - q.2 i, q.1, q.2) := by rfl

@[simp]
theorem sirsToReduced_sirsFromReduced (q : SIRSReducedState V) :
    sirsToReduced (sirsFromReduced q) = q := by rfl

theorem sirsFromReduced_sirsToReduced {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    sirsFromReduced (sirsToReduced p) = p := by
  rcases p with ⟨x, y, z⟩
  exact Prod.ext (funext fun i ↦ (sirsStateSpace_x_eq hp i).symm) rfl

theorem sirsToReduced_mem {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    sirsToReduced p ∈ sirsReducedStateSpace V := fun i ↦ by
  obtain ⟨hx, hy, hz⟩ := hp.1 i
  exact ⟨hy, hz, by dsimp [sirsToReduced]; linarith [hp.2 i]⟩

theorem sirsFromReduced_mem {q : SIRSReducedState V} (hq : q ∈ sirsReducedStateSpace V) :
    sirsFromReduced q ∈ sirsStateSpace V := by
  refine ⟨fun i ↦ ?_, fun i ↦ by dsimp [sirsFromReduced]; ring⟩
  obtain ⟨hy, hz, hyz⟩ := hq i
  exact ⟨by dsimp [sirsFromReduced]; linarith, hy, hz⟩

/-- The natural bijection $\Theta : \mathcal{X} \simeq \mathcal{X}'$ between the full state space
and the reduced state space. -/
def sirsStateSpaceEquivReduced : sirsStateSpace V ≃ sirsReducedStateSpace V where
  toFun p := ⟨sirsToReduced p.1, sirsToReduced_mem p.2⟩
  invFun q := ⟨sirsFromReduced q.1, sirsFromReduced_mem q.2⟩
  left_inv p := Subtype.ext (sirsFromReduced_sirsToReduced p.2)
  right_inv q := Subtype.ext (sirsToReduced_sirsFromReduced q.1)

/-- The disease-free state $(\mathbf{1}, \mathbf{0}, \mathbf{0}) \in \mathcal{X}$. -/
def diseaseFreeEquilibrium (V : Type*) : SIRSState V := (1, 0, 0)

theorem diseaseFreeEquilibrium_def (V : Type*) : diseaseFreeEquilibrium V = (1, 0, 0) := by rfl

@[simp]
theorem diseaseFreeEquilibrium_fst (V : Type*) : (diseaseFreeEquilibrium V).1 = 1 := by rfl

@[simp]
theorem diseaseFreeEquilibrium_snd_fst (V : Type*) : (diseaseFreeEquilibrium V).2.1 = 0 := by rfl

@[simp]
theorem diseaseFreeEquilibrium_snd_snd (V : Type*) : (diseaseFreeEquilibrium V).2.2 = 0 := by rfl

theorem diseaseFreeEquilibrium_mem_sirsStateSpace :
    diseaseFreeEquilibrium V ∈ sirsStateSpace V := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp [diseaseFreeEquilibrium]

theorem sirsStateSpace_nonempty : (sirsStateSpace V).Nonempty :=
  ⟨diseaseFreeEquilibrium V, diseaseFreeEquilibrium_mem_sirsStateSpace⟩

theorem isClosed_sirsStateSpace : IsClosed (sirsStateSpace V) := by
  have h_eq : sirsStateSpace V =
      (⋂ i : V, ({p : SIRSState V | 0 ≤ p.1 i} ∩ {p : SIRSState V | 0 ≤ p.2.1 i}) ∩
        {p : SIRSState V | 0 ≤ p.2.2 i}) ∩
      (⋂ i : V, {p : SIRSState V | p.1 i + p.2.1 i + p.2.2 i = 1}) := by
    ext p; simp [sirsStateSpace, and_assoc]
  rw [h_eq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun i ↦ ?_)
  · exact IsClosed.inter (IsClosed.inter (isClosed_le continuous_const (by fun_prop))
      (isClosed_le continuous_const (by fun_prop))) (isClosed_le continuous_const (by fun_prop))
  · exact isClosed_eq (by fun_prop) continuous_const

theorem convex_sirsStateSpace : Convex ℝ (sirsStateSpace V) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hx₁, hy₁, hz₁⟩ := hp₁.1 i; obtain ⟨hx₂, hy₂, hz₂⟩ := hp₂.1 i
    exact ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂),
      add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂),
      add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)⟩
  · change (a * p₁.1 i + b * p₂.1 i) + (a * p₁.2.1 i + b * p₂.2.1 i) +
      (a * p₁.2.2 i + b * p₂.2.2 i) = 1
    calc (a * p₁.1 i + b * p₂.1 i) + (a * p₁.2.1 i + b * p₂.2.1 i) +
          (a * p₁.2.2 i + b * p₂.2.2 i)
        = a * (p₁.1 i + p₁.2.1 i + p₁.2.2 i) + b * (p₂.1 i + p₂.2.1 i + p₂.2.2 i) := by ring
      _ = a * 1 + b * 1 := by rw [hp₁.2 i, hp₂.2 i]
      _ = 1 := by linarith

theorem norm_le_one_of_mem_sirsStateSpace [Fintype V] {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) : ‖p‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  refine ⟨pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_,
    pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_,
    pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i).1]; exact (mem_sirsStateSpace_le_one hp i).1
  · rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i).2.1]; exact (mem_sirsStateSpace_le_one hp i).2.1
  · rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i).2.2]; exact (mem_sirsStateSpace_le_one hp i).2.2

theorem isCompact_sirsStateSpace : IsCompact (sirsStateSpace V) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : V ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine (hcube.prod (hcube.prod hcube)).of_isClosed_subset isClosed_sirsStateSpace fun p hp ↦ ?_
  exact ⟨fun i _ ↦ ⟨(hp.1 i).1, (mem_sirsStateSpace_le_one hp i).1⟩,
    fun i _ ↦ ⟨(hp.1 i).2.1, (mem_sirsStateSpace_le_one hp i).2.1⟩,
    fun i _ ↦ ⟨(hp.1 i).2.2, (mem_sirsStateSpace_le_one hp i).2.2⟩⟩

/-- Full network SIRS vector field (Equation (1)):
$$\dot{x}_i = -\sum_j W_{ij} y_j x_i + \delta_i z_i,\quad
  \dot{y}_i = \sum_j W_{ij} y_j x_i - \gamma_i y_i,\quad
  \dot{z}_i = \gamma_i y_i - \delta_i z_i.$$ -/
def sirsVectorField [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V) :
    SIRSState V :=
  (fun i ↦ -(W *ᵥ p.2.1) i * p.1 i + δ i * p.2.2 i,
   fun i ↦ (W *ᵥ p.2.1) i * p.1 i - γ i * p.2.1 i,
   fun i ↦ γ i * p.2.1 i - δ i * p.2.2 i)

theorem sirsVectorField_def [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V) :
    sirsVectorField W γ δ p =
      (fun i ↦ -(W *ᵥ p.2.1) i * p.1 i + δ i * p.2.2 i,
       fun i ↦ (W *ᵥ p.2.1) i * p.1 i - γ i * p.2.1 i,
       fun i ↦ γ i * p.2.1 i - δ i * p.2.2 i) := by rfl

@[simp]
theorem sirsVectorField_fst [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V)
    (i : V) : (sirsVectorField W γ δ p).1 i = -(W *ᵥ p.2.1) i * p.1 i + δ i * p.2.2 i := by rfl

@[simp]
theorem sirsVectorField_snd_fst [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V)
    (i : V) : (sirsVectorField W γ δ p).2.1 i = (W *ᵥ p.2.1) i * p.1 i - γ i * p.2.1 i := by rfl

@[simp]
theorem sirsVectorField_snd_snd [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V)
    (i : V) : (sirsVectorField W γ δ p).2.2 i = γ i * p.2.1 i - δ i * p.2.2 i := by rfl

/-- Reduced network SIRS vector field $f(y, z)$ (Equations (3)–(4)):
$$\dot{y}_i = \sum_j W_{ij} y_j (1 - y_i - z_i) - \gamma_i y_i,\quad
  \dot{z}_i = \gamma_i y_i - \delta_i z_i.$$ -/
def sirsReducedVectorField [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q : SIRSReducedState V) : SIRSReducedState V :=
  (fun i ↦ (W *ᵥ q.1) i * (1 - q.1 i - q.2 i) - γ i * q.1 i,
   fun i ↦ γ i * q.1 i - δ i * q.2 i)

@[simp]
theorem sirsReducedVectorField_fst [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q : SIRSReducedState V) (i : V) :
    (sirsReducedVectorField W γ δ q).1 i = (W *ᵥ q.1) i * (1 - q.1 i - q.2 i) - γ i * q.1 i := by
  rfl

@[simp]
theorem sirsReducedVectorField_snd [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q : SIRSReducedState V) (i : V) :
    (sirsReducedVectorField W γ δ q).2 i = γ i * q.1 i - δ i * q.2 i := by
  rfl

/-- Compact matrix form of the reduced vector field (Equation (4)):
$$f(y, z) = \begin{pmatrix} [\mathbf{1} - y - z] W y - [\gamma] y \\
[\gamma] y - [\delta] z \end{pmatrix}.$$ -/
theorem sirsReducedVectorField_eq_diagonal [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (γ δ : V → ℝ) (y z : V → ℝ) :
    sirsReducedVectorField W γ δ (y, z) =
      (Matrix.diagonal (1 - y - z) *ᵥ (W *ᵥ y) - Matrix.diagonal γ *ᵥ y,
       Matrix.diagonal γ *ᵥ y - Matrix.diagonal δ *ᵥ z) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change (W *ᵥ y) i * (1 - y i - z i) - γ i * y i =
      (Matrix.diagonal (1 - y - z) *ᵥ (W *ᵥ y)) i - (Matrix.diagonal γ *ᵥ y) i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  · change γ i * y i - δ i * z i =
      (Matrix.diagonal γ *ᵥ y) i - (Matrix.diagonal δ *ᵥ z) i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]

theorem sirsToReduced_sirsVectorField [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    sirsToReduced (sirsVectorField W γ δ p) =
      sirsReducedVectorField W γ δ (sirsToReduced p) := by
  ext i
  · simp [sirsToReduced, sirsVectorField, sirsReducedVectorField, sirsStateSpace_x_eq hp i]
  · rfl

theorem sirsVectorField_sirsFromReduced [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q : SIRSReducedState V) :
    sirsVectorField W γ δ (sirsFromReduced q) =
      (-((sirsReducedVectorField W γ δ q).1 + (sirsReducedVectorField W γ δ q).2),
       (sirsReducedVectorField W γ δ q).1,
       (sirsReducedVectorField W γ δ q).2) := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext rfl rfl)
  simp [sirsVectorField, sirsFromReduced, sirsReducedVectorField]
  ring

theorem contDiff_sirsVectorField [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sirsVectorField W γ δ) := by
  unfold sirsVectorField
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ n (fun p : SIRSState V ↦
      -(∑ j, W i j * p.2.1 j) * p.1 i + δ i * p.2.2 i)
    fun_prop
  · refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ n (fun p : SIRSState V ↦
      (∑ j, W i j * p.2.1 j) * p.1 i - γ i * p.2.1 i)
    fun_prop
  · refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ n (fun p : SIRSState V ↦ γ i * p.2.1 i - δ i * p.2.2 i)
    fun_prop

theorem contDiff_sirsReducedVectorField [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (sirsReducedVectorField W γ δ) := by
  unfold sirsReducedVectorField
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ n (fun q : SIRSReducedState V ↦
      (∑ j, W i j * q.1 j) * (1 - q.1 i - q.2 i) - γ i * q.1 i)
    fun_prop
  · refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ n (fun q : SIRSReducedState V ↦ γ i * q.1 i - δ i * q.2 i)
    fun_prop

/-- A trajectory `p : ℝ → SIRSState V` is a forward solution of the network SIRS epidemic model
(Equation (1)) on $[0, \infty)$ if it satisfies the ODE $\dot{p}(t) = \text{sirsVectorField}(p(t))$
with right-hand derivative on $[0, \infty)$. -/
def IsSIRSSolution [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : ℝ → SIRSState V) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (sirsVectorField W γ δ (p t)) (Ici 0) t

theorem isSIRSSolution_iff [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : ℝ → SIRSState V} :
    IsSIRSSolution W γ δ p ↔
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (sirsVectorField W γ δ (p t)) (Ici 0) t := by
  rfl

/-- A trajectory `q : ℝ → SIRSReducedState V` is a forward solution of the reduced network SIRS
system (Equation (3)) on $[0, \infty)$. -/
def IsSIRSReducedSolution [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q : ℝ → SIRSReducedState V) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (sirsReducedVectorField W γ δ (q t)) (Ici 0) t

theorem isSIRSReducedSolution_iff [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {q : ℝ → SIRSReducedState V} :
    IsSIRSReducedSolution W γ δ q ↔
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (sirsReducedVectorField W γ δ (q t)) (Ici 0) t := by
  rfl

/-- An equilibrium point of the network SIRS epidemic model in $\mathcal{X}$. -/
def IsSIRSEquilibrium [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V) : Prop :=
  p ∈ sirsStateSpace V ∧ sirsVectorField W γ δ p = 0

@[simp]
theorem isSIRSEquilibrium_iff [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : SIRSState V} :
    IsSIRSEquilibrium W γ δ p ↔ p ∈ sirsStateSpace V ∧ sirsVectorField W γ δ p = 0 := by
  rfl

/-- An endemic equilibrium of the network SIRS epidemic model: an equilibrium point
$(x^*, y^*, z^*) \in \mathcal{X}$ with $y^* \ne \mathbf{0}$ (hence $y^* \gneq \mathbf{0}$). -/
def IsEndemicEquilibrium [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V) : Prop :=
  IsSIRSEquilibrium W γ δ p ∧ p.2.1 ≠ 0

@[simp]
theorem isEndemicEquilibrium_iff [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : SIRSState V} :
    IsEndemicEquilibrium W γ δ p ↔ IsSIRSEquilibrium W γ δ p ∧ p.2.1 ≠ 0 := by
  rfl

theorem isSIRSEquilibrium_diseaseFreeEquilibrium [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) :
    IsSIRSEquilibrium W γ δ (diseaseFreeEquilibrium V) := by
  refine ⟨diseaseFreeEquilibrium_mem_sirsStateSpace, ?_⟩
  ext i <;> simp [sirsVectorField, diseaseFreeEquilibrium]

/-! ### 2. Fixed-Point Operators $\Psi$, $\Phi$, and Reproduction Number $R_0$ (Section III) -/

/-- Upper bound vector $\bar{y}_i = (1 + \alpha_i)^{-1}$ on $\mathcal{Y}_\alpha$
(Section III, p. 3). -/
def sirsYBar (α : V → ℝ) : V → ℝ :=
  fun i ↦ (1 + α i)⁻¹

theorem sirsYBar_def (α : V → ℝ) : sirsYBar α = fun i ↦ (1 + α i)⁻¹ := by rfl

@[simp]
theorem sirsYBar_apply (α : V → ℝ) (i : V) : sirsYBar α i = (1 + α i)⁻¹ := by rfl

/-- Compact box $\mathcal{Y}_\alpha = \{y \in \mathbb{R}^V : \mathbf{0} \le y \le \bar{y}\}$
(Section III, p. 3). -/
def sirsBox (α : V → ℝ) : Set (V → ℝ) :=
  {y | ∀ i, 0 ≤ y i ∧ y i ≤ sirsYBar α i}

@[simp]
theorem mem_sirsBox_iff {α y : V → ℝ} :
    y ∈ sirsBox α ↔ ∀ i, 0 ≤ y i ∧ y i ≤ (1 + α i)⁻¹ :=
  Iff.rfl

/-- Componentwise saturation map $\Psi : \mathbb{R}_+^V \times \mathbb{R}_+^V \to \mathbb{R}_+^V$
(Equation (5)):
$$(\Psi(y, \alpha))_i = \frac{y_i}{1 + (1 + \alpha_i) y_i}.$$ -/
def sirsPsi (y α : V → ℝ) : V → ℝ :=
  fun i ↦ y i / (1 + (1 + α i) * y i)

theorem sirsPsi_def (y α : V → ℝ) : sirsPsi y α = fun i ↦ y i / (1 + (1 + α i) * y i) := by rfl

@[simp]
theorem sirsPsi_apply (y α : V → ℝ) (i : V) :
    sirsPsi y α i = y i / (1 + (1 + α i) * y i) := by
  rfl

/-- Fixed-point operator $\Phi(y, M, \alpha) = \Psi(M y, \alpha)$ (Equation (6)). -/
def sirsPhi [Fintype V] (y : V → ℝ) (M : Matrix V V ℝ) (α : V → ℝ) : V → ℝ :=
  sirsPsi (M *ᵥ y) α

theorem sirsPhi_def [Fintype V] (y : V → ℝ) (M : Matrix V V ℝ) (α : V → ℝ) :
    sirsPhi y M α = sirsPsi (M *ᵥ y) α := by
  rfl

@[simp]
theorem sirsPhi_apply [Fintype V] (y : V → ℝ) (M : Matrix V V ℝ) (α : V → ℝ) (i : V) :
    sirsPhi y M α i = (M *ᵥ y) i / (1 + (1 + α i) * (M *ᵥ y) i) := by
  rfl

/-- Discrete-time fixed-point iteration $\xi_{k+1} = \Phi(\xi_k, M, \alpha)$
(Equation (7)). -/
def sirsIter [Fintype V] (M : Matrix V V ℝ) (α : V → ℝ) (ξ₀ : V → ℝ) : ℕ → (V → ℝ)
  | 0 => ξ₀
  | k + 1 => sirsPhi (sirsIter M α ξ₀ k) M α

@[simp]
theorem sirsIter_zero [Fintype V] (M : Matrix V V ℝ) (α : V → ℝ) (ξ₀ : V → ℝ) :
    sirsIter M α ξ₀ 0 = ξ₀ := by
  rfl

@[simp]
theorem sirsIter_succ [Fintype V] (M : Matrix V V ℝ) (α : V → ℝ) (ξ₀ : V → ℝ) (k : ℕ) :
    sirsIter M α ξ₀ (k + 1) = sirsPhi (sirsIter M α ξ₀ k) M α := by
  rfl

/-- Recovery-normalized interaction matrix $M = [\gamma]^{-1} W$ with entries
$M_{ij} = \gamma_i^{-1} W_{ij}$. -/
def scaledInteractionMatrix [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) (γ : V → ℝ) :
    Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ (γ i)⁻¹) * W

@[simp]
theorem scaledInteractionMatrix_apply [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) (γ : V → ℝ)
    (i j : V) :
    scaledInteractionMatrix W γ i j = (γ i)⁻¹ * W i j := by
  simp [scaledInteractionMatrix, Matrix.diagonal_mul]

/-- Ratio vector $\alpha = [\delta]^{-1} \gamma$ with entries $\alpha_i = \gamma_i / \delta_i$. -/
def rateRatio (γ δ : V → ℝ) : V → ℝ :=
  fun i ↦ γ i / δ i

@[simp]
theorem rateRatio_apply (γ δ : V → ℝ) (i : V) :
    rateRatio γ δ i = γ i / δ i := by
  rfl

/-- Basic reproduction number $R_0 = \rho([\gamma]^{-1} W) = \lambda_{[\gamma]^{-1} W}$
(Equation (9), Section III). -/
def basicReproductionNumber [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) (γ : V → ℝ) : ℝ :=
  (scaledInteractionMatrix W γ).perronRoot

theorem basicReproductionNumber_def [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) (γ : V → ℝ) :
    basicReproductionNumber W γ = (scaledInteractionMatrix W γ).perronRoot := by
  rfl

private theorem pow_le_pow_of_smul_le [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, c * A i j ≤ B i j) :
    ∀ (k : ℕ) (i j : V), c ^ k * (A ^ k) i j ≤ (B ^ k) i j
  | 0, i, j => by simp
  | k + 1, i, j => by
    have hB : ∀ u v, 0 ≤ B u v := fun u v ↦ (mul_nonneg hc (hA u v)).trans (hAB u v)
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    calc c ^ k * c * ((A ^ k) i l * A l j)
        = (c ^ k * (A ^ k) i l) * (c * A l j) := by ring
      _ ≤ (B ^ k) i l * B l j :=
          mul_le_mul (pow_le_pow_of_smul_le hc hA hAB k i l) (hAB l j)
            (mul_nonneg hc (hA l j)) (Matrix.pow_apply_nonneg hB k i l)

/-- Scaling the rows of an irreducible interaction matrix $W$ by positive recovery rates
$\gamma_i^{-1} > 0$ preserves irreducibility. -/
theorem isIrreducible_scaledInteractionMatrix [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ : V → ℝ} (hγ : ∀ i, 0 < γ i) :
    (scaledInteractionMatrix W γ).IsIrreducible := by
  have hM_nonneg : ∀ i j, 0 ≤ scaledInteractionMatrix W γ i j := fun i j ↦ by
    rw [scaledInteractionMatrix_apply]
    exact mul_nonneg (inv_nonneg.mpr (hγ i).le) (hW.nonneg i j)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hM_nonneg]
  intro i j
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  let c : ℝ := Finset.univ.inf' hne (fun u ↦ (γ u)⁻¹)
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro u _
    exact inv_pos.mpr (hγ u)
  have hc_le : ∀ u v, c * W u v ≤ scaledInteractionMatrix W γ u v := fun u v ↦ by
    rw [scaledInteractionMatrix_apply]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ u)) (hW.nonneg u v)
  obtain ⟨k, hk_pos, hWk_pos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hW.nonneg).mp hW i j
  refine ⟨k, hk_pos, lt_of_lt_of_le (mul_pos (pow_pos hc_pos k) hWk_pos) ?_⟩
  exact pow_le_pow_of_smul_le hc_pos.le hW.nonneg hc_le k i j

theorem basicReproductionNumber_pos [Fintype V] [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ : V → ℝ} (hγ : ∀ i, 0 < γ i) :
    0 < basicReproductionNumber W γ :=
  Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_scaledInteractionMatrix hW hγ)

/-! ### 3. Well-Posedness and Positive Invariance (Lemma 1 and Appendix A) -/

variable [Fintype V]

/-- At every state $p = (x, y, z)$ and every node $i \in V$, the sum of the three rates of change
vanishes: $\dot{x}_i + \dot{y}_i + \dot{z}_i = 0$ (Appendix A, p. 5). -/
theorem sirsVectorField_sum_eq_zero (W : Matrix V V ℝ) (γ δ : V → ℝ) (p : SIRSState V) (i : V) :
    (sirsVectorField W γ δ p).1 i + (sirsVectorField W γ δ p).2.1 i +
      (sirsVectorField W γ δ p).2.2 i = 0 := by
  simp [sirsVectorField]
  ring

/-- **Conservation of total population fraction per node** (Equation (15)): along any trajectory
solving the network SIRS ODE on `[0, T)`,
$x_i(t) + y_i(t) + z_i(t) = x_i(0) + y_i(0) + z_i(0)$ for all $t \in [0, T)$. -/
theorem sum_invariant_of_hasDerivWithinAt {W : Matrix V V ℝ} {γ δ : V → ℝ} {T : ℝ}
    {p : ℝ → SIRSState V}
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (sirsVectorField W γ δ (p t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) (i : V) :
    (p t).1 i + (p t).2.1 i + (p t).2.2 i = (p 0).1 i + (p 0).2.1 i + (p 0).2.2 i := by
  rcases eq_or_lt_of_le ht.1 with h0t | h0t
  · rw [← h0t]
  · let L₁ : SIRSState V →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (V → ℝ) ((V → ℝ) × (V → ℝ)))
    let L₂ : SIRSState V →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (V → ℝ) (V → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × (V → ℝ))))
    let L₃ : SIRSState V →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (V → ℝ) (V → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × (V → ℝ))))
    let φ : SIRSState V →L[ℝ] ℝ := L₁ + L₂ + L₃
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun s ↦ φ (p s))
      (fun s hs ↦ (φ.hasFDerivAt.comp_hasDerivWithinAt s
        ((hp s (hsub hs)).mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))).differentiableWithinAt)
      (fun s hs ↦ by
        have hd : HasDerivWithinAt (fun r ↦ φ (p r)) 0 (Icc 0 t) s := by
          have h1 := φ.hasFDerivAt.comp_hasDerivWithinAt s
            ((hp s (hsub hs)).mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
          rwa [show φ (sirsVectorField W γ δ (p s)) = 0 from
            sirsVectorField_sum_eq_zero W γ δ (p s) i] at h1
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
          hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs))
      ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩

/-- At every state $p \in \mathcal{X}$, a sufficiently small forward Euler step
$p + h \cdot \text{sirsVectorField}(p)$ lies inside $\mathcal{X}$. -/
theorem euler_step_mem_sirsStateSpace {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i)
    {p : SIRSState V} (hp : p ∈ sirsStateSpace V) {h : ℝ} (hh0 : 0 ≤ h)
    (hhW : ∀ i, h * ∑ j, W i j ≤ 1) (hhγ : ∀ i, h * γ i ≤ 1) (hhδ : ∀ i, h * δ i ≤ 1) :
    p + h • sirsVectorField W γ δ p ∈ sirsStateSpace V := by
  obtain ⟨hnonneg, hsum⟩ := hp
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hx, hy, hz⟩ := hnonneg i
    have hWy_nonneg : 0 ≤ (W *ᵥ p.2.1) i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (hnonneg j).2.1
    have hWy_le : (W *ᵥ p.2.1) i ≤ ∑ j, W i j :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (mem_sirsStateSpace_le_one ⟨hnonneg, hsum⟩ j).2.1
          (hW i j)
    have h1 : 0 ≤ p.1 i + h * (sirsVectorField W γ δ p).1 i := by
      rw [show p.1 i + h * (sirsVectorField W γ δ p).1 i =
          p.1 i * (1 - h * (W *ᵥ p.2.1) i) + h * δ i * p.2.2 i by simp [sirsVectorField]; ring]
      exact add_nonneg
        (mul_nonneg hx (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hWy_le hh0).trans (hhW i))))
        (mul_nonneg (mul_nonneg hh0 (hδ i)) hz)
    have h2 : 0 ≤ p.2.1 i + h * (sirsVectorField W γ δ p).2.1 i := by
      rw [show p.2.1 i + h * (sirsVectorField W γ δ p).2.1 i =
          p.2.1 i * (1 - h * γ i) + h * (W *ᵥ p.2.1) i * p.1 i by simp [sirsVectorField]; ring]
      exact add_nonneg (mul_nonneg hy (sub_nonneg.mpr (hhγ i)))
        (mul_nonneg (mul_nonneg hh0 hWy_nonneg) hx)
    have h3 : 0 ≤ p.2.2 i + h * (sirsVectorField W γ δ p).2.2 i := by
      rw [show p.2.2 i + h * (sirsVectorField W γ δ p).2.2 i =
          p.2.2 i * (1 - h * δ i) + h * γ i * p.2.1 i by simp [sirsVectorField]; ring]
      exact add_nonneg (mul_nonneg hz (sub_nonneg.mpr (hhδ i)))
        (mul_nonneg (mul_nonneg hh0 (hγ i)) hy)
    exact ⟨h1, h2, h3⟩
  · change (p.1 i + h * (sirsVectorField W γ δ p).1 i) +
      (p.2.1 i + h * (sirsVectorField W γ δ p).2.1 i) +
      (p.2.2 i + h * (sirsVectorField W γ δ p).2.2 i) = 1
    calc (p.1 i + h * (sirsVectorField W γ δ p).1 i) +
          (p.2.1 i + h * (sirsVectorField W γ δ p).2.1 i) +
          (p.2.2 i + h * (sirsVectorField W γ δ p).2.2 i)
        = (p.1 i + p.2.1 i + p.2.2 i) +
            h * ((sirsVectorField W γ δ p).1 i + (sirsVectorField W γ δ p).2.1 i +
              (sirsVectorField W γ δ p).2.2 i) := by ring
      _ = 1 + h * 0 := by rw [hsum i, sirsVectorField_sum_eq_zero]
      _ = 1 := by ring

/-- The network SIRS vector field points into the Bouligand tangent cone of $\mathcal{X}$ at every
point of $\mathcal{X}$. -/
theorem sirsVectorField_mem_tangentConeAt_sirsStateSpace {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i)
    {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    sirsVectorField W γ δ p ∈ tangentConeAt ℝ≥0 (sirsStateSpace V) p := by
  let M : ℝ := 1 + ∑ i, (γ i + δ i + ∑ j, W i j)
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦
    add_nonneg (add_nonneg (hγ i) (hδ i)) (Finset.sum_nonneg fun j _ ↦ hW i j))
  have h_euler : ∀ k : ℕ,
      p + (1 / (M * (k + 1 : ℝ))) • sirsVectorField W γ δ p ∈ sirsStateSpace V := fun k ↦ by
    have h_nonneg : 0 ≤ 1 / (M * (k + 1 : ℝ)) := by positivity
    have h_le_invM : 1 / (M * (k + 1 : ℝ)) ≤ M⁻¹ := by
      rw [one_div, _root_.mul_inv_rev]
      simpa using mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        (inv_nonneg.mpr hM_pos.le)
    have h_term_le_M : ∀ i, γ i + δ i + (∑ j, W i j) ≤ M := fun i ↦ by
      have hsum_i : γ i + δ i + (∑ j, W i j) ≤ ∑ i', (γ i' + δ i' + ∑ j, W i' j) :=
        Finset.single_le_sum (fun i' _ ↦ add_nonneg (add_nonneg (hγ i') (hδ i'))
          (Finset.sum_nonneg fun j _ ↦ hW i' j)) (Finset.mem_univ i)
      dsimp [M]; linarith
    refine euler_step_mem_sirsStateSpace hW hγ hδ hp h_nonneg (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · exact (mul_le_mul h_le_invM (by linarith [hγ i, hδ i, h_term_le_M i])
        (Finset.sum_nonneg fun j _ ↦ hW i j) (inv_nonneg.mpr hM_pos.le)).trans_eq
        (inv_mul_cancel₀ hM_pos.ne')
    · exact (mul_le_mul h_le_invM
        (by linarith [hδ i, show 0 ≤ ∑ j, W i j from Finset.sum_nonneg fun j _ ↦ hW i j,
          h_term_le_M i])
        (hγ i) (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
    · exact (mul_le_mul h_le_invM
        (by linarith [hγ i, show 0 ≤ ∑ j, W i j from Finset.sum_nonneg fun j _ ↦ hW i j,
          h_term_le_M i])
        (hδ i) (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
  refine ⟨fun k : ℕ ↦ 1 / (M * (k + 1 : ℝ)),
    fun k : ℕ ↦ p + (1 / (M * (k + 1 : ℝ))) • sirsVectorField W γ δ p,
    fun k ↦ by positivity, ?_, h_euler, ?_⟩
  · have h_tend : Tendsto (fun k : ℕ ↦ (1 / M) * (1 / (k + 1 : ℝ))) atTop (𝓝 ((1 / M) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h_eq_fn : (fun k : ℕ ↦ (1 / M) * (1 / (k + 1 : ℝ))) =
        fun k : ℕ ↦ 1 / (M * (k + 1 : ℝ)) := by ext k; rw [div_mul_div_comm, one_mul]
    rwa [h_eq_fn, mul_zero] at h_tend
  · have h_eq : (fun k : ℕ ↦ (1 / (M * (k + 1 : ℝ)))⁻¹ •
        ((p + (1 / (M * (k + 1 : ℝ))) • sirsVectorField W γ δ p) - p)) =
        fun _ : ℕ ↦ sirsVectorField W γ δ p := by
      ext k : 1
      rw [add_sub_cancel_left, inv_smul_smul₀ (by positivity)]
    rw [h_eq]; exact tendsto_const_nhds

/-- On any closed ball in `SIRSState V`, `sirsVectorField W γ δ` is Lipschitz continuous. -/
theorem exists_lipschitzOnWith_sirsVectorField (W : Matrix V V ℝ) (γ δ : V → ℝ) (r : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (sirsVectorField W γ δ)
      (Metric.closedBall (0 : SIRSState V) r) := by
  have hcont_fderiv : Continuous (fun q : SIRSState V ↦ ‖fderiv ℝ (sirsVectorField W γ δ) q‖) :=
    continuous_norm.comp ((contDiff_sirsVectorField W γ δ (n := 1)).continuous_fderiv one_ne_zero)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : SIRSState V) r).exists_bound_of_continuousOn
    hcont_fderiv.continuousOn
  refine ⟨Real.toNNReal L,
    (convex_closedBall (0 : SIRSState V) r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun q _ ↦ (contDiff_sirsVectorField W γ δ (n := 1)).differentiable one_ne_zero q)
      (fun q hq ↦ ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (le_abs_self _).trans ((hL q hq).trans (Real.le_coe_toNNReal L))

/-- Any trajectory solving the network SIRS ODE on `[0, T)` starting in $\mathcal{X}$ stays in
$\mathcal{X}$ for all $t \in [0, T)$. -/
theorem mem_sirsStateSpace_of_hasDerivWithinAt {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i)
    {T : ℝ} {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (sirsVectorField W γ δ (p t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, p t ∈ sirsStateSpace V := by
  intro t₁ ht₁
  rcases eq_or_lt_of_le ht₁.1 with h0 | ht₁_pos
  · rwa [← h0]
  · have hp_cont : ContinuousOn p (Icc 0 t₁) := fun s hs ↦
      ((hp s ⟨hs.1, hs.2.trans_lt ht₁.2⟩).mono Icc_subset_Ici_self).continuousWithinAt
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hp_cont).isBounded.subset_closedBall
      (0 : SIRSState V)
    let r : ℝ := max R 1 + 1
    obtain ⟨L, hL⟩ := exists_lipschitzOnWith_sirsVectorField W γ δ r
    have h_in_ball : ∀ s ∈ Icc 0 t₁, p s ∈ Metric.closedBall (0 : SIRSState V) r := fun s hs ↦
      Metric.closedBall_subset_closedBall (by dsimp [r]; linarith [le_max_left R 1])
        (hR ⟨s, hs, rfl⟩)
    have hX_in_ball : sirsStateSpace V ⊆ Metric.closedBall (0 : SIRSState V) r := fun q hq ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_one_of_mem_sirsStateSpace hq).trans
        (by dsimp [r]; linarith [le_max_right R 1])
    set φ : ℝ → ℝ := fun s ↦ Metric.infDist (p s) (sirsStateSpace V)
    set g : ℝ → ℝ := fun s ↦ Real.exp (-(L : ℝ) * s) * φ s
    have hg_cont : ContinuousOn g (Icc 0 t₁) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((Metric.continuous_infDist_pt (sirsStateSpace V)).comp_continuousOn hp_cont)
    have hdini : ∀ s ∈ Ico 0 t₁, ∀ ε > 0, ∀ δ₀ > 0,
        ∃ h ∈ Ioo 0 δ₀, g (s + h) ≤ g s + ε * h := by
      intro s hs ε hε δ₀ hδ₀
      obtain ⟨q, hqX, hq_dist⟩ :=
        isClosed_sirsStateSpace.exists_infDist_eq_dist sirsStateSpace_nonempty (p s)
      obtain ⟨h, u, hh_pos, hh0, huX, hu_lim⟩ :=
        ODE.mem_tangentConeAt_nnreal_iff_seq.mp
          (sirsVectorField_mem_tangentConeAt_sirsStateSpace hW hγ hδ hqX)
      have hp_deriv : HasDerivWithinAt p (sirsVectorField W γ δ (p s)) (Ici s) s :=
        (hp s ⟨hs.1, hs.2.trans ht₁.2⟩).mono (Ici_subset_Ici.mpr hs.1)
      have hp_slope : Tendsto (fun k ↦ (h k)⁻¹ • (p (s + h k) - p s)) atTop
          (𝓝 (sirsVectorField W γ δ (p s))) := by
        have h_tend_s : Tendsto (fun k ↦ s + h k) atTop (𝓝[Ici s \ {s}] s) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using tendsto_const_nhds.add hh0)
            (Eventually.of_forall fun k ↦ by
              simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff]
              exact ⟨by linarith [hh_pos k], by linarith [hh_pos k]⟩)
        exact ((hasDerivWithinAt_iff_tendsto_slope.mp hp_deriv).comp h_tend_s).congr fun k ↦ by
          simp [Function.comp_apply, slope_def_module]
      set rem : ℕ → ℝ := fun k ↦
        ‖(h k)⁻¹ • (p (s + h k) - p s) - sirsVectorField W γ δ (p s)‖ +
          ‖(h k)⁻¹ • (u k - q) - sirsVectorField W γ δ q‖
      have hrem0 : Tendsto rem atTop (𝓝 0) := by
        simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hp_slope).add
          (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim)
      obtain ⟨k, hhk_lt, hrem_lt⟩ :=
        ((hh0.eventually (gt_mem_nhds hδ₀)).and (hrem0.eventually (gt_mem_nhds hε))).exists
      refine ⟨h k, ⟨hh_pos k, hhk_lt⟩, ?_⟩
      have hhk_pos : 0 < h k := hh_pos k
      have hsplit : p (s + h k) - u k =
          (p s - q) + h k • (sirsVectorField W γ δ (p s) - sirsVectorField W γ δ q) +
            h k • (((h k)⁻¹ • (p (s + h k) - p s) - sirsVectorField W γ δ (p s)) -
              ((h k)⁻¹ • (u k - q) - sirsVectorField W γ δ q)) := by
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhk_pos.ne', one_smul]; abel
      have hφ_le : φ (s + h k) ≤ (1 + (L : ℝ) * h k) * φ s + h k * rem k := by
        have h1 : φ (s + h k) ≤ ‖p (s + h k) - u k‖ := by
          simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (huX k)
        have htri2 : ‖h k • (((h k)⁻¹ • (p (s + h k) - p s) - sirsVectorField W γ δ (p s)) -
            ((h k)⁻¹ • (u k - q) - sirsVectorField W γ δ q))‖ ≤ h k * rem k := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhk_pos.le
        have htri1 := (norm_add_le _ _).trans
          (add_le_add (norm_add_le (p s - q)
            (h k • (sirsVectorField W γ δ (p s) - sirsVectorField W γ δ q))) htri2)
        rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos] at htri1
        have hnorm_q : ‖p s - q‖ = φ s := by rw [← dist_eq_norm, ← hq_dist]
        have hlip : ‖sirsVectorField W γ δ (p s) - sirsVectorField W γ δ q‖ ≤ (L : ℝ) * φ s := by
          simpa only [dist_eq_norm, φ, hq_dist] using
            hL.dist_le_mul (p s) (h_in_ball s ⟨hs.1, hs.2.le⟩) q (hX_in_ball hqX)
        linarith [mul_le_mul_of_nonneg_left hlip hhk_pos.le]
      have hexp_fac : Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k) ≤ 1 := by
        calc Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)
            ≤ Real.exp (-(L : ℝ) * h k) * Real.exp ((L : ℝ) * h k) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * h k)])
                (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      have hsplit_exp : Real.exp (-(L : ℝ) * (s + h k)) =
          Real.exp (-(L : ℝ) * s) * Real.exp (-(L : ℝ) * h k) := by
        rw [← Real.exp_add]; ring_nf
      have hterm1 : Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * φ s) ≤ g s := by
        calc Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * φ s)
            = (Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)) * g s := by
              dsimp [g]; rw [hsplit_exp]; ring
          _ ≤ 1 * g s := mul_le_mul_of_nonneg_right hexp_fac
              (mul_nonneg (Real.exp_pos _).le Metric.infDist_nonneg)
          _ = g s := one_mul _
      have hexp_le_one : Real.exp (-(L : ℝ) * (s + h k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hhk_pos, NNReal.coe_nonneg L])
      have hterm2 : Real.exp (-(L : ℝ) * (s + h k)) * (h k * rem k) ≤ ε * h k := by
        have hrem_nonneg : 0 ≤ rem k := add_nonneg (norm_nonneg _) (norm_nonneg _)
        calc Real.exp (-(L : ℝ) * (s + h k)) * (h k * rem k)
            ≤ 1 * (h k * rem k) :=
              mul_le_mul_of_nonneg_right hexp_le_one (mul_nonneg hhk_pos.le hrem_nonneg)
          _ ≤ h k * ε := by linarith [mul_le_mul_of_nonneg_left hrem_lt.le hhk_pos.le]
          _ = ε * h k := mul_comm _ _
      calc g (s + h k)
          ≤ Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * φ s + h k * rem k) :=
            mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos _).le
        _ = Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * φ s) +
              Real.exp (-(L : ℝ) * (s + h k)) * (h k * rem k) := by ring
        _ ≤ g s + ε * h k := add_le_add hterm1 hterm2
    have hg_le := ODE.le_of_lower_dini_nonpos hg_cont hdini t₁ ⟨ht₁.1, le_rfl⟩
    rw [show g 0 = 0 by simp [g, φ, Metric.infDist_zero_of_mem hp0]] at hg_le
    have hφ_t₁ : φ t₁ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hg_le (Real.exp_pos _)) Metric.infDist_nonneg
    exact (isClosed_sirsStateSpace.mem_iff_infDist_zero sirsStateSpace_nonempty).mpr hφ_t₁

/-- **Lemma 1 (`\label{lemma:well_pos}`, Section II and Appendix A)**:
For every initial condition $(x(0), y(0), z(0)) \in \mathcal{X}$ of the network SIRS epidemic
model (Equation (1)) with nonnegative interaction matrix $W$ and nonnegative rate profiles
$\gamma, \delta$, there exists a unique global forward solution $(x(t), y(t), z(t))$ on
$[0, \infty)$, and $(x(t), y(t), z(t)) \in \mathcal{X}$ for all $t \ge 0$. -/
theorem lemma_well_pos {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) :
    ∃ p : ℝ → SIRSState V,
      p 0 = p₀ ∧
      (∀ t ∈ Ici (0 : ℝ), p t ∈ sirsStateSpace V ∧
        HasDerivAt p (sirsVectorField W γ δ (p t)) t) ∧
      ∀ q : ℝ → SIRSState V, q 0 = p₀ → IsSIRSSolution W γ δ q →
        EqOn q p (Ici 0) := by
  obtain ⟨p, hp0, hp_sol, hp_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping (U := Set.univ) (K := sirsStateSpace V)
      isOpen_univ (contDiff_sirsVectorField W γ δ (n := 1)).contDiffOn (mem_univ p₀)
      isCompact_sirsStateSpace (subset_univ _)
      (fun T γ _hT hγ0 hγ_sol ↦
        mem_sirsStateSpace_of_hasDerivWithinAt hW hγ hδ (hγ0 ▸ hp₀)
          (fun t ht ↦ (hγ_sol t ht).2))
  refine ⟨p, hp0, fun t ht ↦ ⟨(hp_sol t ht).2.1, (hp_sol t ht).2.2⟩,
    fun q hq0 hq ↦ hp_uniq q hq0 (fun t ht ↦ ⟨mem_univ _, hq t ht⟩)⟩

/-- Any forward solution `p` of the network SIRS model starting in $\mathcal{X}$ remains in
$\mathcal{X}$ for all $t \ge 0$. -/
theorem mem_sirsStateSpace_of_isSIRSSolution {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i)
    {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) :
    ∀ t ∈ Ici (0 : ℝ), p t ∈ sirsStateSpace V := fun t ht ↦
  mem_sirsStateSpace_of_hasDerivWithinAt (T := t + 1) hW hγ hδ
    hp0 (fun s hs ↦ hp s hs.1) t ⟨ht, by linarith⟩

/-- Forward uniqueness of solutions of the network SIRS epidemic model on $[0, \infty)$. -/
theorem eqOn_of_isSIRSSolution {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p₁ p₂ : ℝ → SIRSState V} (hp₁ : IsSIRSSolution W γ δ p₁) (hp₂ : IsSIRSSolution W γ δ p₂)
    (h0 : p₁ 0 = p₂ 0) :
    EqOn p₁ p₂ (Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ
    (contDiff_sirsVectorField W γ δ (n := 1)).contDiffOn
    (fun t ht ↦ ⟨mem_univ _, hp₁ t ht⟩)
    (fun t ht ↦ ⟨mem_univ _, hp₂ t ht⟩) h0

/-- The disease-free subset $\{p \in \mathcal{X} : y = \mathbf{0}\}$ is forward invariant under the
network SIRS dynamics (Appendix A, p. 5, and Proposition 1(i)). -/
theorem y_eq_zero_of_isSIRSSolution {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) (hy0 : (p 0).2.1 = 0) :
    ∀ t ∈ Ici (0 : ℝ), (p t).2.1 = 0 ∧
      (p t).2.2 = (fun i ↦ (p 0).2.2 i * Real.exp (-δ i * t)) ∧
      (p t).1 = (fun i ↦ (p 0).1 i + (p 0).2.2 i * (1 - Real.exp (-δ i * t))) := by
  let q₁ : ℝ → V → ℝ := fun t i ↦ (p 0).1 i + (p 0).2.2 i * (1 - Real.exp (-δ i * t))
  let q₂ : ℝ → V → ℝ := fun _ ↦ 0
  let q₃ : ℝ → V → ℝ := fun t i ↦ (p 0).2.2 i * Real.exp (-δ i * t)
  let q : ℝ → SIRSState V := fun t ↦ (q₁ t, q₂ t, q₃ t)
  have hq0 : q 0 = p 0 := by
    rcases hp0_eq : p 0 with ⟨x₀, y₀, z₀⟩
    have hy₀ : y₀ = 0 := by simpa [hp0_eq] using hy0
    subst hy₀; ext i <;> simp [q, q₁, q₂, q₃, hp0_eq]
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (sirsVectorField W γ δ (q t)) t := fun t ↦ by
    have h_exp : ∀ i : V,
        HasDerivAt (fun s : ℝ ↦ Real.exp (-δ i * s)) (Real.exp (-δ i * t) * (-δ i)) t := fun i ↦ by
      simpa using (((hasDerivAt_id t).const_mul (-δ i)).exp)
    have h1 : HasDerivAt q₁ (sirsVectorField W γ δ (q t)).1 t :=
      hasDerivAt_pi.mpr fun i ↦ by
        convert (hasDerivAt_const t ((p 0).1 i)).add
          (((hasDerivAt_const t (1 : ℝ)).sub (h_exp i)).const_mul ((p 0).2.2 i)) using 1
        simp [q, q₁, q₂, q₃, sirsVectorField]; ring
    have h2 : HasDerivAt q₂ (sirsVectorField W γ δ (q t)).2.1 t :=
      hasDerivAt_pi.mpr fun i ↦ by simpa [q, q₂, sirsVectorField] using hasDerivAt_const t (0 : ℝ)
    have h3 : HasDerivAt q₃ (sirsVectorField W γ δ (q t)).2.2 t :=
      hasDerivAt_pi.mpr fun i ↦ by
        convert (h_exp i).const_mul ((p 0).2.2 i) using 1
        simp [q, q₁, q₂, q₃, sirsVectorField]; ring
    exact h1.prodMk (h2.prodMk h3)
  have hq_sol : IsSIRSSolution W γ δ q := fun t _ ↦ (hq_deriv t).hasDerivWithinAt
  have heq := eqOn_of_isSIRSSolution hp hq_sol hq0.symm
  intro t ht
  rw [heq ht]
  exact ⟨rfl, rfl, rfl⟩

end

end Papers.arxiv_2604_21065
