module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Bas Peters, Julianne Chung,
   Matthias Chung, "Latent Space Inference via Paired Autoencoders", arXiv:2601.11397 (v1),
   https://arxiv.org/abs/2601.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic

import Mathlib.Algebra.Order.Field.Basic

/-!
# Core Definitions for Paired Autoencoders and Latent Space Inference

Core mathematical definitions and basic API lemmas for inverse problems, variational inversion,
Paired Autoencoders for Inference and Regularization (PAIR), empirical PAIR training losses, and
Latent Space Inference (LSI) objectives from Sections 1–3 of Emma Hart, Bas Peters, Julianne
Chung, and Matthias Chung, *"Latent Space Inference via Paired Autoencoders"*
(`arXiv:2601.11397v1`):

1. **Forward observation model and variational inverse problem**: `forwardObs`,
   `IsVarInverseSol`, `isVarInverseSol_iff`.
2. **Paired autoencoder architecture and losses**: `PairedAutoencoder` bundling
   `(e_x, d_x, e_y, d_y, m^→, m^←)`, composite autoencoders `ax = d_x ∘ e_x` and `ay = d_y ∘ e_y`,
   cross-domain surrogate maps `pairInverse = d_x ∘ m^← ∘ e_y` and
   `pairForward = d_y ∘ m^→ ∘ e_x`, and empirical training loss `pairLoss`.
3. **Variational latent space inference objectives**: `IsParamLatentMin`, `IsObsLatentMin`,
subset-restricted
   `IsObsLatentMinOn`, reconstructions `lsiParamRecon` / `lsiObsRecon`, and squared-norm
   optimality equivalences.

## Source correspondence

From `main.tex` (`arXiv:2601.11397v1`, Sections 1–3):

- `\label{eq:ip}`: `forwardObs`.
- `\label{eq:varip}`: `IsVarInverseSol`, `isVarInverseSol_iff`.
- `\label{eq:PAIRloss}`: `pairSampleLoss`, `pairLoss`, `pairLoss_nonneg`, `pairLoss_eq_zero_iff`.
- `\label{eq:PAIRinverse}`: `PairedAutoencoder.pairInverse`, `PairedAutoencoder.pairForward`.
- `\label{eq:latentcomp_zx}`, `\label{eq:latentcomp_zx_P}`: `IsParamLatentMin`, `lsiParamRecon`.
- `\label{eq:latentcomp_zy}`, `\label{eq:latentcomp_zy_P}`: `IsObsLatentMin`, `IsObsLatentMinOn`,
  `lsiObsRecon`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11397

/-! ### 1. Forward Model and Variational Inverse Problem -/

section InverseProblem

/-- Noisy forward observation model `y = A(x) + ε`. -/
def forwardObs {X Y : Type*} [Add Y] (A : X → Y) (x : X) (ε : Y) : Y :=
  A x + ε

@[simp, grind =]
theorem forwardObs_apply {X Y : Type*} [Add Y] (A : X → Y) (x : X) (ε : Y) :
    forwardObs A x ε = A x + ε := rfl

/-- Predicate stating that `xPred` minimizes the variational inverse objective
`x ↦ J (A x) y + R x` over `X`. -/
def IsVarInverseSol {X Y : Type*} (J : Y → Y → ℝ) (A : X → Y) (R : X → ℝ) (y : Y)
    (xPred : X) : Prop :=
  ∀ x : X, J (A xPred) y + R xPred ≤ J (A x) y + R x

@[simp, grind =]
theorem isVarInverseSol_iff {X Y : Type*} (J : Y → Y → ℝ) (A : X → Y) (R : X → ℝ) (y : Y)
    (xPred : X) :
    IsVarInverseSol J A R y xPred ↔ ∀ x : X, J (A xPred) y + R xPred ≤ J (A x) y + R x :=
  Iff.rfl

end InverseProblem

/-! ### 2. Paired Autoencoder Structure, Losses, and Latent Space Inference -/

section PAIRDefinitions

/-- A Paired Autoencoder for Inference and Regularization (PAIR) connecting parameter space `X`,
observation space `Y`, parameter latent space `ZX`, and observation latent space `ZY` via
encoders `(e_x, e_y)`, decoders `(d_x, d_y)`, and latent maps `(m^→, m^←)`. -/
@[ext]
structure PairedAutoencoder (X Y ZX ZY : Type*) where
  /-- Parameter encoder `e_x : X → ZX`. -/
  ex : X → ZX
  /-- Parameter decoder `d_x : ZX → X`. -/
  dx : ZX → X
  /-- Observation encoder `e_y : Y → ZY`. -/
  ey : Y → ZY
  /-- Observation decoder `d_y : ZY → Y`. -/
  dy : ZY → Y
  /-- Forward latent mapping `m^→ : ZX → ZY`. -/
  mTo : ZX → ZY
  /-- Inverse latent mapping `m^← : ZY → ZX`. -/
  mFrom : ZY → ZX

namespace PairedAutoencoder

/-- Parameter autoencoder `a_x = d_x ∘ e_x`. -/
def ax {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) : X → X :=
  ae.dx ∘ ae.ex

/-- Observation autoencoder `a_y = d_y ∘ e_y`. -/
def ay {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) : Y → Y :=
  ae.dy ∘ ae.ey

/-- End-to-end PAIR inverse surrogate `d_x ∘ m^← ∘ e_y : Y → X`. -/
def pairInverse {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) : Y → X :=
  ae.dx ∘ ae.mFrom ∘ ae.ey

/-- End-to-end PAIR forward surrogate `d_y ∘ m^→ ∘ e_x : X → Y`. -/
def pairForward {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) : X → Y :=
  ae.dy ∘ ae.mTo ∘ ae.ex

@[simp, grind =]
theorem ax_apply {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (x : X) :
    ae.ax x = ae.dx (ae.ex x) := rfl

@[simp, grind =]
theorem ay_apply {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (y : Y) :
    ae.ay y = ae.dy (ae.ey y) := rfl

@[simp, grind =]
theorem pairInverse_apply {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (y : Y) :
    ae.pairInverse y = ae.dx (ae.mFrom (ae.ey y)) := rfl

@[simp, grind =]
theorem pairForward_apply {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (x : X) :
    ae.pairForward x = ae.dy (ae.mTo (ae.ex x)) := rfl

end PairedAutoencoder

/-- Single-sample PAIR training loss (`\label{eq:PAIRloss}` summand):
`‖a_x(x) - x‖² + ‖a_y(y) - y‖² + ‖(d_x ∘ m^← ∘ e_y)(y) - x‖² + ‖(d_y ∘ m^→ ∘ e_x)(x) - y‖²`. -/
def pairSampleLoss {X Y ZX ZY : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (x : X) (y : Y) : ℝ :=
  ‖ae.ax x - x‖ ^ 2 + ‖ae.ay y - y‖ ^ 2 +
    ‖ae.pairInverse y - x‖ ^ 2 + ‖ae.pairForward x - y‖ ^ 2

theorem pairSampleLoss_def {X Y ZX ZY : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (x : X) (y : Y) :
    pairSampleLoss ae x y =
      ‖ae.ax x - x‖ ^ 2 + ‖ae.ay y - y‖ ^ 2 +
        ‖ae.pairInverse y - x‖ ^ 2 + ‖ae.pairForward x - y‖ ^ 2 :=
  rfl

/-- Total empirical PAIR training loss summed over a finite index set `s`. -/
def pairLoss {ι X Y ZX ZY : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (s : Finset ι) (xs : ι → X) (ys : ι → Y) : ℝ :=
  ∑ i ∈ s, pairSampleLoss ae (xs i) (ys i)

theorem pairLoss_def {ι X Y ZX ZY : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (s : Finset ι) (xs : ι → X) (ys : ι → Y) :
    pairLoss ae s xs ys = ∑ i ∈ s, pairSampleLoss ae (xs i) (ys i) :=
  rfl

/-- Every single-sample PAIR loss is nonnegative. -/
theorem pairSampleLoss_nonneg {X Y ZX ZY : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (x : X) (y : Y) :
    0 ≤ pairSampleLoss ae x y := by
  rw [pairSampleLoss_def]
  positivity

/-- The empirical PAIR training loss is nonnegative over any finite dataset. -/
theorem pairLoss_nonneg {ι X Y ZX ZY : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (s : Finset ι) (xs : ι → X) (ys : ι → Y) :
    0 ≤ pairLoss ae s xs ys :=
  Finset.sum_nonneg fun i _ ↦ pairSampleLoss_nonneg ae (xs i) (ys i)

/-- A single-sample PAIR loss vanishes if and only if both autoencoders and both cross-domain
surrogates are exact on `(x, y)`. -/
theorem pairSampleLoss_eq_zero_iff {X Y ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (x : X) (y : Y) :
    pairSampleLoss ae x y = 0 ↔
      ae.ax x = x ∧ ae.ay y = y ∧ ae.pairInverse y = x ∧ ae.pairForward x = y := by
  rw [pairSampleLoss_def]
  have h1 : 0 ≤ ‖ae.ax x - x‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖ae.ay y - y‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖ae.pairInverse y - x‖ ^ 2 := sq_nonneg _
  have h4 : 0 ≤ ‖ae.pairForward x - y‖ ^ 2 := sq_nonneg _
  constructor
  · intro h
    have h10 : ‖ae.ax x - x‖ ^ 2 = 0 := by linarith
    have h20 : ‖ae.ay y - y‖ ^ 2 = 0 := by linarith
    have h30 : ‖ae.pairInverse y - x‖ ^ 2 = 0 := by linarith
    have h40 : ‖ae.pairForward x - y‖ ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h10)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h20)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h30)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h40))⟩
  · rintro ⟨hax, hay, hinv, hfwd⟩
    simp only [PairedAutoencoder.ax_apply, PairedAutoencoder.ay_apply,
      PairedAutoencoder.pairInverse_apply, PairedAutoencoder.pairForward_apply] at hax hay hinv hfwd
    simp [hax, hay, hinv, hfwd]

/-- The empirical PAIR training loss vanishes if and only if every sample `(xs i, ys i)`
(`i ∈ s`) has zero reconstruction and zero cross-mapping error. -/
theorem pairLoss_eq_zero_iff {ι X Y ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (s : Finset ι) (xs : ι → X) (ys : ι → Y) :
    pairLoss ae s xs ys = 0 ↔
      ∀ i ∈ s, ae.ax (xs i) = xs i ∧ ae.ay (ys i) = ys i ∧
        ae.pairInverse (ys i) = xs i ∧ ae.pairForward (xs i) = ys i := by
  rw [pairLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ pairSampleLoss_nonneg ae _ _)]
  exact forall₂_congr fun i _ ↦ pairSampleLoss_eq_zero_iff ae (xs i) (ys i)

/-- Variational parameter-latent minimization (`\label{eq:latentcomp_zx}` and
`\label{eq:latentcomp_zx_P}`): `zHat ∈ argmin_{z_x} ‖(P ∘ d_y ∘ m^→)(z_x) - ySub‖`. -/
def IsParamLatentMin {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (zHat : ZX) : Prop :=
  ∀ zx : ZX, ‖P (ae.dy (ae.mTo zHat)) - ySub‖ ≤ ‖P (ae.dy (ae.mTo zx)) - ySub‖

/-- Variational observation-latent minimization (`\label{eq:latentcomp_zy}` and
`\label{eq:latentcomp_zy_P}`): `zHat ∈ argmin_{z_y} ‖(P ∘ d_y)(z_y) - ySub‖`. -/
def IsObsLatentMin {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (zHat : ZY) : Prop :=
  ∀ zy : ZY, ‖P (ae.dy zHat) - ySub‖ ≤ ‖P (ae.dy zy) - ySub‖

/-- Subset-restricted variational observation-latent minimization over `ZYset ⊆ ZY`. -/
def IsObsLatentMinOn {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (ZYset : Set ZY)
    (zHat : ZY) : Prop :=
  ∀ zy ∈ ZYset, ‖P (ae.dy zHat) - ySub‖ ≤ ‖P (ae.dy zy) - ySub‖

/-- Parameter reconstruction from parameter latent code `z_x`: `xHat = d_x(z_x)`. -/
def lsiParamRecon {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (zHat : ZX) : X :=
  ae.dx zHat

/-- Parameter reconstruction from observation latent code `z_y`: `xHat = (d_x ∘ m^←)(z_y)`. -/
def lsiObsRecon {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (zHat : ZY) : X :=
  ae.dx (ae.mFrom zHat)

@[simp, grind =]
theorem isParamLatentMin_iff {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (zHat : ZX) :
    IsParamLatentMin ae P ySub zHat ↔
      ∀ zx : ZX, ‖P (ae.dy (ae.mTo zHat)) - ySub‖ ≤ ‖P (ae.dy (ae.mTo zx)) - ySub‖ :=
  Iff.rfl

@[simp, grind =]
theorem isObsLatentMin_iff {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (zHat : ZY) :
    IsObsLatentMin ae P ySub zHat ↔
      ∀ zy : ZY, ‖P (ae.dy zHat) - ySub‖ ≤ ‖P (ae.dy zy) - ySub‖ :=
  Iff.rfl

theorem isObsLatentMinOn_iff {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (ZYset : Set ZY)
    (zHat : ZY) :
    IsObsLatentMinOn ae P ySub ZYset zHat ↔
      ∀ zy ∈ ZYset, ‖P (ae.dy zHat) - ySub‖ ≤ ‖P (ae.dy zy) - ySub‖ :=
  Iff.rfl

/-- Full-observation (`P = id`) specialization of `IsParamLatentMin`. -/
theorem isParamLatentMin_id_iff {X Y ZX ZY : Type*} [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (y : Y) (zHat : ZX) :
    IsParamLatentMin ae id y zHat ↔
      ∀ zx : ZX, ‖(ae.dy ∘ ae.mTo) zHat - y‖ ≤ ‖(ae.dy ∘ ae.mTo) zx - y‖ :=
  Iff.rfl

/-- Full-observation (`P = id`) specialization of `IsObsLatentMin`. -/
theorem isObsLatentMin_id_iff {X Y ZX ZY : Type*} [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (y : Y) (zHat : ZY) :
    IsObsLatentMin ae id y zHat ↔
      ∀ zy : ZY, ‖ae.dy zHat - y‖ ≤ ‖ae.dy zy - y‖ :=
  Iff.rfl

@[simp, grind =]
theorem lsiParamRecon_apply {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (zHat : ZX) :
    lsiParamRecon ae zHat = ae.dx zHat := rfl

@[simp, grind =]
theorem lsiObsRecon_apply {X Y ZX ZY : Type*} (ae : PairedAutoencoder X Y ZX ZY) (zHat : ZY) :
    lsiObsRecon ae zHat = ae.dx (ae.mFrom zHat) := rfl

/-- Minimizing the norm in `IsParamLatentMin` is equivalent to minimizing the squared norm. -/
theorem isParamLatentMin_iff_sq {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (zHat : ZX) :
    IsParamLatentMin ae P ySub zHat ↔
      ∀ zx : ZX, ‖P (ae.dy (ae.mTo zHat)) - ySub‖ ^ 2 ≤ ‖P (ae.dy (ae.mTo zx)) - ySub‖ ^ 2 :=
  forall_congr' fun _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- Minimizing the norm in `IsObsLatentMin` is equivalent to minimizing the squared norm. -/
theorem isObsLatentMin_iff_sq {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (ySub : Ysub) (zHat : ZY) :
    IsObsLatentMin ae P ySub zHat ↔
      ∀ zy : ZY, ‖P (ae.dy zHat) - ySub‖ ^ 2 ≤ ‖P (ae.dy zy) - ySub‖ ^ 2 :=
  forall_congr' fun _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

end PAIRDefinitions

end Papers.arxiv_2601_11397
