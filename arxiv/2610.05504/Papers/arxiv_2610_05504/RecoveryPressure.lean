module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishan Shao, Liang Tian, Georgiy
   Zemlevskiy, Kangning Cui, Lixun Zhang, Yixiao Wang, Ting Jiang, Jinhee Kim, Yixuan Chen,
   Rui-Feng Wang, Fan Yang, Hai Li, Yiran Chen, "The Functional Structure of Post-Compression
   Recovery in Low-Rank LLMs", arXiv:2610.05504 (v1), https://arxiv.org/abs/2610.05504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Backward Characterization of Recovery Pressure and Local Sensitivity

This module formalizes the channel-wise multiplicative gate perturbation interface, the
dense-referenced task-conditioned backward recovery pressure contrast, its scalar magnitude and
module-wise shares, and its dual Euclidean operator-norm characterization under standard Lean
axioms:

1. **Channel-wise gate perturbation and chain rule (`Papers.«arxiv-2610.05504».gateOne`,
   `Papers.«arxiv-2610.05504».channelGateCLM`,
   `Papers.«arxiv-2610.05504».channelGate_partial_deriv`,
   `Papers.«arxiv-2610.05504».gradient_channelGate_apply`)**: multiplicative channel gates
   $\widetilde{z}_{m,\tau,j} = g_{m,j} z_{m,\tau,j}$ shared across tokens
   $\tau \in \{1, \ldots, L\}$, recovery of $z$ at $g = \mathbf{1}$, and the chain-rule partial
   derivative identity
   $\left.\frac{\partial \ell(M[g]; x)}{\partial g_{m,j}}\right|_{g=\mathbf{1}} =
   \sum_{\tau} z_{m,\tau,j}(x) \frac{\partial \ell(M; x)}{\partial z_{m,\tau,j}(x)}$.
2. **Task-conditioned backward characterization (`Papers.«arxiv-2610.05504».probeLoss`,
   `Papers.«arxiv-2610.05504».lossContrast`, `Papers.«arxiv-2610.05504».backwardPressure`,
   `Papers.«arxiv-2610.05504».probeGateGrad`, `Papers.«arxiv-2610.05504».pressureMagnitude`,
   `Papers.«arxiv-2610.05504».modulePressureShare`)**: compressed--dense loss-response contrast
   $p_t = \nabla_g [\mathcal{L}_{\mathcal{Q}}(c_t[g]) -
   \mathcal{L}_{\mathcal{Q}}(d_0[g])]|_{g=\mathbf{1}}$,
   window-mean decomposition $p_t = a_{\mathcal{Q}}(c_t) - a_{\mathcal{Q}}(d_0)$, dense-reference
   cancellation in $p_t - p_0$, magnitude $P_t = \|p_t\|_2$, and normalized module-wise shares
   $q_{m,t} = \|p_{m,t}\|_2^2 / \|p_t\|_2^2$ summing to $1$ for $P_t > 0$.
3. **Local sensitivity interpretation (`Papers.«arxiv-2610.05504».local_sensitivity`,
   `Papers.«arxiv-2610.05504».local_sensitivity_contrast`)**: directional derivative identity
   $D\Delta_t(\mathbf{1})[v] = p_t^{\mathsf{T}} v$ and attainment of the unit-ball maximum
   $P_t = \max_{\|v\|_2 \le 1} |D\Delta_t(\mathbf{1})[v]|$.

## Main declarations

- `Papers.«arxiv-2610.05504».gateOne`, `Papers.«arxiv-2610.05504».ActIdx`,
  `Papers.«arxiv-2610.05504».GateIdx`, `Papers.«arxiv-2610.05504».channelGateCLM`,
  `Papers.«arxiv-2610.05504».channelGate_partial_deriv`,
  `Papers.«arxiv-2610.05504».gradient_channelGate_apply`.
- `Papers.«arxiv-2610.05504».probeLoss`, `Papers.«arxiv-2610.05504».lossContrast`,
  `Papers.«arxiv-2610.05504».backwardPressure`, `Papers.«arxiv-2610.05504».probeGateGrad`,
  `Papers.«arxiv-2610.05504».backwardPressure_eq_probeGateGrad_sub`,
  `Papers.«arxiv-2610.05504».pressureMagnitude`, `Papers.«arxiv-2610.05504».moduleSlice`,
  `Papers.«arxiv-2610.05504».modulePressureEnergy`,
  `Papers.«arxiv-2610.05504».modulePressureShare`,
  `Papers.«arxiv-2610.05504».sum_modulePressureShare_eq_one`.
- `Papers.«arxiv-2610.05504».localSensitivity_directional`,
  `Papers.«arxiv-2610.05504».localSensitivity_isGreatest`,
  `Papers.«arxiv-2610.05504».localSensitivity_sSup`,
  `Papers.«arxiv-2610.05504».local_sensitivity`,
  `Papers.«arxiv-2610.05504».local_sensitivity_contrast`.

## Source correspondence

- `\label{def:backward-pressure}`, `\label{eq:pressure}`, `\label{prop:local-sensitivity}`
  (`arXiv:2610.05504v1`, `text/methodology.tex:533-579`): `lossContrast`, `backwardPressure`,
  `pressureMagnitude`, `modulePressureShare`, `sum_modulePressureShare_eq_one`,
  `localSensitivity_directional`, `localSensitivity_isGreatest`, `local_sensitivity`,
  `local_sensitivity_contrast`.
- `\label{app:pressure}`, `\label{prop:pressure-local}` (`arXiv:2610.05504v1`,
  `text/appendix_design.tex:257-411`): `channelGateCLM`, `channelGateCLM_gateOne`,
  `channelGate_partial_deriv`, `gradient_channelGate_apply`,
  `gradient_probeLoss_eq_probeGateGrad`, `backwardPressure_eq_probeGateGrad_sub`,
  `backwardPressure_eq_zero_of_probeGateGrad_eq`, `backwardPressure_sub_eq_probeGateGrad_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05504

/-! ### Channel-Wise Gate Perturbations and Chain Rule -/

section ChannelGates

/-- Identity gate vector $\mathbf{1}$ in `EuclideanSpace ℝ ι`. -/
def gateOne (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

lemma gateOne_def (ι : Type*) :
    gateOne ι = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
lemma gateOne_apply {ι : Type*} (i : ι) :
    gateOne ι i = 1 := by rfl

/-- Activation index `(m, τ, j)` ranging over module `m`, token position `τ : Fin L`, and
output channel `j : Fin (d m)`. -/
abbrev ActIdx (M : Type*) (d : M → ℕ) (L : ℕ) : Type _ :=
  Σ m : M, Fin L × Fin (d m)

/-- Channel-gate index `(m, j)` ranging over module `m` and output channel `j : Fin (d m)`. -/
abbrev GateIdx (M : Type*) (d : M → ℕ) : Type _ :=
  Σ m : M, Fin (d m)

/-- Continuous linear map sending channel gates $g$ to the multiplicatively perturbed module
activations $\widetilde{z}_{m,\tau,j} = g_{m,j} \cdot z_{m,\tau,j}$ shared across tokens. -/
noncomputable def channelGateCLM {M : Type*} [Fintype M] {d : M → ℕ} {L : ℕ}
    (z : EuclideanSpace ℝ (ActIdx M d L)) :
    EuclideanSpace ℝ (GateIdx M d) →L[ℝ] EuclideanSpace ℝ (ActIdx M d L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ WithLp.toLp 2 fun ⟨m, τ, j⟩ ↦ g ⟨m, j⟩ * z ⟨m, τ, j⟩
      map_add' := fun g₁ g₂ ↦ by
        ext ⟨m, τ, j⟩
        simp [add_mul]
      map_smul' := fun c g ↦ by
        ext ⟨m, τ, j⟩
        simp [mul_assoc] }

@[simp, grind =]
theorem channelGateCLM_apply {M : Type*} [Fintype M] {d : M → ℕ} {L : ℕ}
    (z : EuclideanSpace ℝ (ActIdx M d L)) (g : EuclideanSpace ℝ (GateIdx M d))
    (m : M) (τ : Fin L) (j : Fin (d m)) :
    channelGateCLM z g ⟨m, τ, j⟩ = g ⟨m, j⟩ * z ⟨m, τ, j⟩ := by rfl

/-- Evaluating the channel gate perturbation at $g = \mathbf{1}$ recovers the unperturbed
activations `z`. -/
@[simp, grind =]
theorem channelGateCLM_gateOne {M : Type*} [Fintype M] {d : M → ℕ} {L : ℕ}
    (z : EuclideanSpace ℝ (ActIdx M d L)) :
    channelGateCLM z (gateOne (GateIdx M d)) = z := by
  ext ⟨m, τ, j⟩
  simp

private lemma euclideanSpace_single_apply {ι : Type*} [DecidableEq ι]
    (a b : ι) (c : ℝ) :
    EuclideanSpace.single a c b = if b = a then c else 0 := by
  simp [EuclideanSpace.single]

/-- Action of `channelGateCLM z` on a single-channel basis vector
`EuclideanSpace.single ⟨m, j⟩ 1`. -/
theorem channelGateCLM_single {M : Type*} [Fintype M] [DecidableEq M] {d : M → ℕ} {L : ℕ}
    (z : EuclideanSpace ℝ (ActIdx M d L)) (m : M) (j : Fin (d m)) :
    channelGateCLM z (EuclideanSpace.single ⟨m, j⟩ (1 : ℝ)) =
      ∑ τ : Fin L, z ⟨m, τ, j⟩ • EuclideanSpace.single (⟨m, ⟨τ, j⟩⟩ : ActIdx M d L) (1 : ℝ) := by
  ext ⟨m', τ', j'⟩
  rw [channelGateCLM_apply, euclideanSpace_single_apply]
  have hrhs : ∀ s : Finset (Fin L),
      (∑ τ ∈ s, z ⟨m, τ, j⟩ •
          EuclideanSpace.single (⟨m, ⟨τ, j⟩⟩ : ActIdx M d L) (1 : ℝ)) ⟨m', τ', j'⟩ =
        ∑ τ ∈ s, z ⟨m, τ, j⟩ *
          (if (⟨m', ⟨τ', j'⟩⟩ : ActIdx M d L) = ⟨m, ⟨τ, j⟩⟩ then (1 : ℝ) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert τ s hτ ih =>
      rw [Finset.sum_insert hτ, Finset.sum_insert hτ, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, euclideanSpace_single_apply, ih]
  rw [hrhs Finset.univ]
  by_cases hm : m' = m
  · subst hm
    by_cases hj : j' = j
    · subst hj
      have hinj : ∀ x : Fin L,
          ((⟨m', (τ', j')⟩ : ActIdx M d L) = ⟨m', (x, j')⟩) ↔ τ' = x :=
        fun x ↦ by simp
      simp [hinj]
    · have hne1 : (⟨m', j'⟩ : GateIdx M d) ≠ ⟨m', j⟩ := fun h ↦ hj (by cases h; rfl)
      have hne2 : ∀ x : Fin L, (⟨m', (τ', j')⟩ : ActIdx M d L) ≠ ⟨m', (x, j)⟩ :=
        fun x h ↦ hj (by cases h; rfl)
      simp [hne1, hne2]
  · have hne1 : (⟨m', j'⟩ : GateIdx M d) ≠ ⟨m, j⟩ := fun h ↦ hm (by cases h; rfl)
    have hne2 : ∀ x : Fin L, (⟨m', (τ', j')⟩ : ActIdx M d L) ≠ ⟨m, (x, j)⟩ :=
      fun x h ↦ hm (by cases h; rfl)
    simp [hne1, hne2]

/-- Chain-rule identity for channel-wise multiplicative gates: for any activation-space loss
functional $F$ differentiable at $z$, the partial derivative with respect to gate coordinate
$g_{m,j}$ at $g = \mathbf{1}$ equals
$\sum_{\tau=1}^L z_{m,\tau,j} \frac{\partial F}{\partial z_{m,\tau,j}}(z)$. -/
theorem channelGate_partial_deriv {M : Type*} [Fintype M] [DecidableEq M] {d : M → ℕ} {L : ℕ}
    {F : EuclideanSpace ℝ (ActIdx M d L) → ℝ}
    (z : EuclideanSpace ℝ (ActIdx M d L)) (hF : DifferentiableAt ℝ F z) :
    DifferentiableAt ℝ (fun g ↦ F (channelGateCLM z g)) (gateOne (GateIdx M d)) ∧
    ∀ (m : M) (j : Fin (d m)),
      fderiv ℝ (fun g ↦ F (channelGateCLM z g)) (gateOne (GateIdx M d))
          (EuclideanSpace.single ⟨m, j⟩ (1 : ℝ)) =
        ∑ τ : Fin L,
          z ⟨m, τ, j⟩ *
            fderiv ℝ F z (EuclideanSpace.single (⟨m, ⟨τ, j⟩⟩ : ActIdx M d L) (1 : ℝ)) := by
  have hFz : HasFDerivAt F (fderiv ℝ F z) (channelGateCLM z (gateOne (GateIdx M d))) := by
    rw [channelGateCLM_gateOne]
    exact hF.hasFDerivAt
  have hcomp :
      HasFDerivAt (fun g ↦ F (channelGateCLM z g))
        ((fderiv ℝ F z).comp (channelGateCLM z).toContinuousLinearMap)
        (gateOne (GateIdx M d)) :=
    hFz.comp (gateOne (GateIdx M d)) (channelGateCLM z).hasFDerivAt
  refine ⟨hcomp.differentiableAt, fun m j ↦ ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ F z) (channelGateCLM z (EuclideanSpace.single ⟨m, j⟩ (1 : ℝ))) = _
  rw [channelGateCLM_single, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma gradient_apply_eq_fderiv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι}
    (hΦ : DifferentiableAt ℝ Φ g) (i : ι) :
    gradient Φ g i = fderiv ℝ Φ g (EuclideanSpace.single i (1 : ℝ)) := by
  have hf : fderiv ℝ Φ g (EuclideanSpace.single i (1 : ℝ)) =
      inner ℝ (gradient Φ g) (EuclideanSpace.single i (1 : ℝ)) :=
    hΦ.hasGradientAt.fderiv_apply
  rw [hf, PiLp.inner_apply]
  have hsum :
      (∑ k : ι, inner ℝ ((gradient Φ g).ofLp k) ((EuclideanSpace.single i (1 : ℝ)).ofLp k)) =
        ∑ k : ι, (if k = i then (gradient Φ g).ofLp k else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (EuclideanSpace.single i (1 : ℝ) k) * (gradient Φ g k) =
      if k = i then gradient Φ g k else 0
    rw [euclideanSpace_single_apply]
    split_ifs <;> ring
  rw [hsum]
  simp

/-- Coordinatewise gradient identity for channel-wise multiplicative gates at $g = \mathbf{1}$:
$(\nabla_g F(z[g])|_{g=\mathbf{1}})_{m,j} =
\sum_{\tau=1}^L z_{m,\tau,j} (\nabla_z F(z))_{m,\tau,j}$. -/
theorem gradient_channelGate_apply {M : Type*} [Fintype M] {d : M → ℕ} {L : ℕ}
    {F : EuclideanSpace ℝ (ActIdx M d L) → ℝ}
    (z : EuclideanSpace ℝ (ActIdx M d L)) (hF : DifferentiableAt ℝ F z)
    (m : M) (j : Fin (d m)) :
    gradient (fun g ↦ F (channelGateCLM z g)) (gateOne (GateIdx M d)) ⟨m, j⟩ =
      ∑ τ : Fin L, z ⟨m, τ, j⟩ * gradient F z ⟨m, ⟨τ, j⟩⟩ := by
  classical
  have hdiff := (channelGate_partial_deriv z hF).1
  rw [gradient_apply_eq_fderiv_single hdiff ⟨m, j⟩, (channelGate_partial_deriv z hF).2 m j]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [gradient_apply_eq_fderiv_single hF ⟨m, ⟨τ, j⟩⟩]

end ChannelGates

/-! ### Backward Recovery Pressure Contrast, Magnitude, and Module Shares -/

section BackwardPressure

/-- Empirical probe loss $\mathcal{L}_{\mathcal{Q}}(M[g]) = \frac{1}{|\mathcal{Q}|}
\sum_{x \in \mathcal{Q}} \ell(M[g]; x)$ (defined for nonempty finite probe sets `Q`). -/
noncomputable def probeLoss {Q ι : Type*} [Fintype Q]
    (loss : Q → EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  (1 / (Fintype.card Q : ℝ)) * ∑ x : Q, loss x g

lemma probeLoss_def {Q ι : Type*} [Fintype Q]
    (loss : Q → EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι) :
    probeLoss loss g = (1 / (Fintype.card Q : ℝ)) * ∑ x : Q, loss x g := by rfl

/-- Compressed--dense probe loss contrast
$\Delta_t(g) = \mathcal{L}_{\mathcal{Q}}(c_t[g]) - \mathcal{L}_{\mathcal{Q}}(d_0[g])$. -/
noncomputable def lossContrast {Q ι : Type*} [Fintype Q]
    (lossC lossD : Q → EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  probeLoss lossC g - probeLoss lossD g

lemma lossContrast_def {Q ι : Type*} [Fintype Q]
    (lossC lossD : Q → EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι) :
    lossContrast lossC lossD g = probeLoss lossC g - probeLoss lossD g := by rfl

@[simp, grind =]
lemma lossContrast_apply {Q ι : Type*} [Fintype Q]
    (lossC lossD : Q → EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι) :
    lossContrast lossC lossD g = probeLoss lossC g - probeLoss lossD g := by rfl

/-- Task-conditioned backward characterization of recovery pressure:
$p_t = \nabla_g [\mathcal{L}_{\mathcal{Q}}(c_t[g]) -
\mathcal{L}_{\mathcal{Q}}(d_0[g])]|_{g=\mathbf{1}}$. -/
noncomputable def backwardPressure {Q ι : Type*} [Fintype Q] [Fintype ι]
    (lossC lossD : Q → EuclideanSpace ℝ ι → ℝ) : EuclideanSpace ℝ ι :=
  gradient (lossContrast lossC lossD) (gateOne ι)

lemma backwardPressure_def {Q ι : Type*} [Fintype Q] [Fintype ι]
    (lossC lossD : Q → EuclideanSpace ℝ ι → ℝ) :
    backwardPressure lossC lossD = gradient (lossContrast lossC lossD) (gateOne ι) := by rfl

/-- Probe-mean gate gradient $a_{\mathcal{Q}}(M) = \frac{1}{|\mathcal{Q}|}
\sum_{x \in \mathcal{Q}} \nabla_g \ell(M[g]; x)|_{g=\mathbf{1}}$. -/
noncomputable def probeGateGrad {Q ι : Type*} [Fintype Q] [Fintype ι]
    (loss : Q → EuclideanSpace ℝ ι → ℝ) : EuclideanSpace ℝ ι :=
  (1 / (Fintype.card Q : ℝ)) • ∑ x : Q, gradient (loss x) (gateOne ι)

lemma probeGateGrad_def {Q ι : Type*} [Fintype Q] [Fintype ι]
    (loss : Q → EuclideanSpace ℝ ι → ℝ) :
    probeGateGrad loss =
      (1 / (Fintype.card Q : ℝ)) • ∑ x : Q, gradient (loss x) (gateOne ι) := by rfl

/-- Differentiability of each window loss at $g = \mathbf{1}$ implies differentiability of
`probeLoss loss` at $g = \mathbf{1}$. -/
theorem differentiableAt_probeLoss {Q ι : Type*} [Fintype Q] [Finite ι]
    {loss : Q → EuclideanSpace ℝ ι → ℝ}
    (hloss : ∀ x : Q, DifferentiableAt ℝ (loss x) (gateOne ι)) :
    DifferentiableAt ℝ (probeLoss loss) (gateOne ι) := by
  cases nonempty_fintype ι
  rw [funext (probeLoss_def loss)]
  exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun x _ ↦ hloss x) _

private lemma gradient_add_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f₁ f₂ : E → ℝ} {x : E}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    gradient (fun y ↦ f₁ y + f₂ y) x = gradient f₁ x + gradient f₂ x := by
  rw [gradient, fderiv_fun_add hf₁ hf₂, map_add]
  rfl

private lemma gradient_sub_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f₁ f₂ : E → ℝ} {x : E}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    gradient (fun y ↦ f₁ y - f₂ y) x = gradient f₁ x - gradient f₂ x := by
  rw [gradient, fderiv_fun_sub hf₁ hf₂, map_sub]
  rfl

private lemma gradient_const_mul_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ c * f y) x = c • gradient f x := by
  rw [gradient, fderiv_const_mul hf c, map_smul]
  rfl

private lemma gradient_finset_sum_of_differentiableAt {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset α) {f : α → E → ℝ} {x : E}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    gradient (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, gradient (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs_diff : ∀ b ∈ s, DifferentiableAt ℝ (f b) x :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ b ∈ s, f b y) x :=
      DifferentiableAt.fun_sum hs_diff
    simp_rw [Finset.sum_insert ha]
    rw [gradient_add_of_differentiableAt ha_diff hsum_diff, ih hs_diff]

/-- The gradient of `probeLoss loss` at $g = \mathbf{1}$ equals the probe-mean gate gradient
`probeGateGrad loss`. -/
theorem gradient_probeLoss_eq_probeGateGrad {Q ι : Type*} [Fintype Q] [Fintype ι]
    {loss : Q → EuclideanSpace ℝ ι → ℝ}
    (hloss : ∀ x : Q, DifferentiableAt ℝ (loss x) (gateOne ι)) :
    gradient (probeLoss loss) (gateOne ι) = probeGateGrad loss := by
  rw [probeGateGrad_def, funext (probeLoss_def loss)]
  have hsum_diff : DifferentiableAt ℝ (fun g ↦ ∑ x : Q, loss x g) (gateOne ι) :=
    DifferentiableAt.fun_sum fun x _ ↦ hloss x
  rw [gradient_const_mul_of_differentiableAt _ hsum_diff,
    gradient_finset_sum_of_differentiableAt Finset.univ fun x _ ↦ hloss x]

/-- Window-mean decomposition $p_t = a_{\mathcal{Q}}(c_t) - a_{\mathcal{Q}}(d_0)$ when both models
have differentiable window losses at $g = \mathbf{1}$. -/
theorem backwardPressure_eq_probeGateGrad_sub {Q ι : Type*} [Fintype Q] [Fintype ι]
    {lossC lossD : Q → EuclideanSpace ℝ ι → ℝ}
    (hC : ∀ x : Q, DifferentiableAt ℝ (lossC x) (gateOne ι))
    (hD : ∀ x : Q, DifferentiableAt ℝ (lossD x) (gateOne ι)) :
    backwardPressure lossC lossD = probeGateGrad lossC - probeGateGrad lossD := by
  rw [backwardPressure_def, funext (lossContrast_def lossC lossD),
    gradient_sub_of_differentiableAt (differentiableAt_probeLoss hC)
      (differentiableAt_probeLoss hD),
    gradient_probeLoss_eq_probeGateGrad hC, gradient_probeLoss_eq_probeGateGrad hD]

/-- Comparing a model against itself yields identically zero backward pressure. -/
@[simp, grind =]
theorem backwardPressure_self {Q ι : Type*} [Fintype Q] [Fintype ι]
    (loss : Q → EuclideanSpace ℝ ι → ℝ) :
    backwardPressure loss loss = 0 := by
  rw [backwardPressure_def]
  have hzero : lossContrast loss loss = fun _ ↦ (0 : ℝ) := by
    ext g
    simp
  rw [hzero]
  simp

/-- Dense subtraction cancels shared local sensitivity: when $c_t$ and $d_0$ have equal
probe-mean gate gradients, `backwardPressure` vanishes. -/
theorem backwardPressure_eq_zero_of_probeGateGrad_eq {Q ι : Type*} [Fintype Q] [Fintype ι]
    {lossC lossD : Q → EuclideanSpace ℝ ι → ℝ}
    (hC : ∀ x : Q, DifferentiableAt ℝ (lossC x) (gateOne ι))
    (hD : ∀ x : Q, DifferentiableAt ℝ (lossD x) (gateOne ι))
    (heq : probeGateGrad lossC = probeGateGrad lossD) :
    backwardPressure lossC lossD = 0 := by
  rw [backwardPressure_eq_probeGateGrad_sub hC hD, heq, sub_self]

/-- Temporal cancellation of the fixed dense reference: for any two recovery states $c_t$ and
$c_0$, $p_t - p_0 = a_{\mathcal{Q}}(c_t) - a_{\mathcal{Q}}(c_0)$. -/
theorem backwardPressure_sub_eq_probeGateGrad_sub {Q ι : Type*} [Fintype Q] [Fintype ι]
    {lossCt lossC0 lossD : Q → EuclideanSpace ℝ ι → ℝ}
    (hCt : ∀ x : Q, DifferentiableAt ℝ (lossCt x) (gateOne ι))
    (hC0 : ∀ x : Q, DifferentiableAt ℝ (lossC0 x) (gateOne ι))
    (hD : ∀ x : Q, DifferentiableAt ℝ (lossD x) (gateOne ι)) :
    backwardPressure lossCt lossD - backwardPressure lossC0 lossD =
      probeGateGrad lossCt - probeGateGrad lossC0 := by
  rw [backwardPressure_eq_probeGateGrad_sub hCt hD,
    backwardPressure_eq_probeGateGrad_sub hC0 hD, sub_sub_sub_cancel_right]

/-- Overall Euclidean magnitude $P_t = \|p_t\|_2$ of a loss-response contrast vector. -/
noncomputable def pressureMagnitude {ι : Type*} [Fintype ι]
    (p : EuclideanSpace ℝ ι) : ℝ :=
  ‖p‖

lemma pressureMagnitude_def {ι : Type*} [Fintype ι] (p : EuclideanSpace ℝ ι) :
    pressureMagnitude p = ‖p‖ := by rfl

/-- Nonnegativity of the pressure magnitude $P_t = \|p_t\|_2 \ge 0$. -/
theorem pressureMagnitude_nonneg {ι : Type*} [Fintype ι] (p : EuclideanSpace ℝ ι) :
    0 ≤ pressureMagnitude p := by
  rw [pressureMagnitude_def]
  exact norm_nonneg p

@[simp, grind =]
lemma pressureMagnitude_zero (ι : Type*) [Fintype ι] :
    pressureMagnitude (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [pressureMagnitude_def]

/-- `pressureMagnitude p` vanishes if and only if the contrast vector `p` is zero. -/
theorem pressureMagnitude_eq_zero_iff {ι : Type*} [Fintype ι] (p : EuclideanSpace ℝ ι) :
    pressureMagnitude p = 0 ↔ p = 0 := by
  rw [pressureMagnitude_def]
  exact norm_eq_zero

/-- `pressureMagnitude p` is strictly positive if and only if `p ≠ 0`. -/
theorem pressureMagnitude_pos_iff {ι : Type*} [Fintype ι] (p : EuclideanSpace ℝ ι) :
    0 < pressureMagnitude p ↔ p ≠ 0 := by
  rw [pressureMagnitude_def]
  exact norm_pos_iff

/-- Module-wise component $p_m \in \mathbb{R}^{d_m}$ extracted from the concatenated contrast vector
$p \in \mathbb{R}^{\sum_{m \in \mathcal{M}} d_m}$. -/
def moduleSlice {M : Type*} {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) :
    EuclideanSpace ℝ (Fin (d m)) :=
  WithLp.toLp 2 (fun j ↦ p ⟨m, j⟩)

lemma moduleSlice_def {M : Type*} {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) :
    moduleSlice p m = WithLp.toLp 2 (fun j ↦ p ⟨m, j⟩) := by rfl

@[simp, grind =]
lemma moduleSlice_apply {M : Type*} {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) (j : Fin (d m)) :
    moduleSlice p m j = p ⟨m, j⟩ := by rfl

/-- Squared Euclidean pressure energy $\|p_m\|_2^2$ of module $m$. -/
noncomputable def modulePressureEnergy {M : Type*} {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) : ℝ :=
  ‖moduleSlice p m‖ ^ 2

lemma modulePressureEnergy_def {M : Type*} {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) :
    modulePressureEnergy p m = ‖moduleSlice p m‖ ^ 2 := by rfl

/-- Module-wise pressure share $q_{m,t} = \|p_{m,t}\|_2^2 / \|p_t\|_2^2$, defined for $P_t > 0$. -/
noncomputable def modulePressureShare {M : Type*} [Fintype M] {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) : ℝ :=
  modulePressureEnergy p m / pressureMagnitude p ^ 2

lemma modulePressureShare_def {M : Type*} [Fintype M] {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) :
    modulePressureShare p m = modulePressureEnergy p m / pressureMagnitude p ^ 2 := by rfl

/-- Orthogonal decomposition of squared Euclidean magnitude across modules:
$\|p\|_2^2 = \sum_{m \in \mathcal{M}} \|p_m\|_2^2$. -/
theorem pressureMagnitude_sq_eq_sum_modulePressureEnergy {M : Type*} [Fintype M] {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) :
    pressureMagnitude p ^ 2 = ∑ m : M, modulePressureEnergy p m := by
  rw [pressureMagnitude_def, PiLp.norm_sq_eq_of_L2]
  simp only [modulePressureEnergy_def, PiLp.norm_sq_eq_of_L2, moduleSlice_apply, Real.norm_eq_abs,
    sq_abs]
  exact Fintype.sum_sigma fun x : Σ m : M, Fin (d m) ↦ p x ^ 2

/-- Nonnegativity of module pressure energy $\|p_m\|_2^2 \ge 0$. -/
theorem modulePressureEnergy_nonneg {M : Type*} {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) :
    0 ≤ modulePressureEnergy p m := by
  rw [modulePressureEnergy_def]
  exact sq_nonneg _

/-- Each module's pressure energy is bounded above by total squared pressure magnitude. -/
theorem modulePressureEnergy_le_pressureMagnitude_sq {M : Type*} [Fintype M] {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) :
    modulePressureEnergy p m ≤ pressureMagnitude p ^ 2 := by
  rw [pressureMagnitude_sq_eq_sum_modulePressureEnergy]
  exact Finset.single_le_sum (fun m' _ ↦ modulePressureEnergy_nonneg p m') (Finset.mem_univ m)

/-- For $P_t > 0$, each module pressure share $q_{m,t}$ is nonnegative. -/
theorem modulePressureShare_nonneg {M : Type*} [Fintype M] {d : M → ℕ}
    {p : EuclideanSpace ℝ (Σ m : M, Fin (d m))} (hp : 0 < pressureMagnitude p) (m : M) :
    0 ≤ modulePressureShare p m := by
  rw [modulePressureShare_def]
  exact div_nonneg (modulePressureEnergy_nonneg p m) (sq_pos_of_pos hp).le

/-- For $P_t > 0$, each module pressure share satisfies $q_{m,t} \le 1$. -/
theorem modulePressureShare_le_one {M : Type*} [Fintype M] {d : M → ℕ}
    {p : EuclideanSpace ℝ (Σ m : M, Fin (d m))} (hp : 0 < pressureMagnitude p) (m : M) :
    modulePressureShare p m ≤ 1 := by
  rw [modulePressureShare_def]
  exact (div_le_one (sq_pos_of_pos hp)).mpr (modulePressureEnergy_le_pressureMagnitude_sq p m)

/-- When $P_t = \|p_t\|_2 > 0$, the module-wise pressure shares sum to $1$:
$\sum_{m \in \mathcal{M}} q_{m,t} = 1$. -/
theorem sum_modulePressureShare_eq_one {M : Type*} [Fintype M] {d : M → ℕ}
    {p : EuclideanSpace ℝ (Σ m : M, Fin (d m))} (hp : 0 < pressureMagnitude p) :
    ∑ m : M, modulePressureShare p m = 1 := by
  have hPsq : pressureMagnitude p ^ 2 ≠ 0 := (sq_pos_of_pos hp).ne'
  simp only [modulePressureShare_def, ← Finset.sum_div,
    ← pressureMagnitude_sq_eq_sum_modulePressureEnergy]
  exact div_self hPsq

end BackwardPressure

/-! ### Local Sensitivity Interpretation -/

section LocalSensitivity

/-- First-order directional derivative identity $D\Delta(\mathbf{1})[v] = \langle p, v \rangle
= \sum_i p_i v_i$ for $\Delta$ differentiable at $g = \mathbf{1}$. -/
theorem localSensitivity_directional {ι : Type*} [Fintype ι]
    {Δ : EuclideanSpace ℝ ι → ℝ} (hΔ : DifferentiableAt ℝ Δ (gateOne ι))
    (v : EuclideanSpace ℝ ι) :
    fderiv ℝ Δ (gateOne ι) v = inner ℝ (gradient Δ (gateOne ι)) v ∧
    fderiv ℝ Δ (gateOne ι) v = ∑ i : ι, gradient Δ (gateOne ι) i * v i := by
  have h1 : fderiv ℝ Δ (gateOne ι) v = inner ℝ (gradient Δ (gateOne ι)) v :=
    hΔ.hasGradientAt.fderiv_apply
  refine ⟨h1, ?_⟩
  rw [h1, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Cauchy--Schwarz upper bound $|D\Delta(\mathbf{1})[v]| \le \|p\|_2$ on the closed unit ball
$\|v\|_2 \le 1$. -/
theorem abs_fderiv_le_pressureMagnitude {ι : Type*} [Fintype ι]
    {Δ : EuclideanSpace ℝ ι → ℝ} (hΔ : DifferentiableAt ℝ Δ (gateOne ι))
    {v : EuclideanSpace ℝ ι} (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ Δ (gateOne ι) v| ≤ pressureMagnitude (gradient Δ (gateOne ι)) := by
  rw [(localSensitivity_directional hΔ v).1, pressureMagnitude_def]
  calc |inner ℝ (gradient Δ (gateOne ι)) v|
    _ ≤ ‖gradient Δ (gateOne ι)‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖gradient Δ (gateOne ι)‖ * 1 :=
      mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = ‖gradient Δ (gateOne ι)‖ := mul_one _

/-- Attainment of the unit-ball maximum: $v = \|p\|_2^{-1} p$ (or $v = 0$ when $p = 0$) satisfies
$\|v\|_2 \le 1$ and $|D\Delta(\mathbf{1})[v]| = \|p\|_2$. -/
theorem exists_unitBall_abs_fderiv_eq_pressureMagnitude {ι : Type*} [Fintype ι]
    {Δ : EuclideanSpace ℝ ι → ℝ} (hΔ : DifferentiableAt ℝ Δ (gateOne ι)) :
    ∃ v : EuclideanSpace ℝ ι,
      ‖v‖ ≤ 1 ∧ |fderiv ℝ Δ (gateOne ι) v| = pressureMagnitude (gradient Δ (gateOne ι)) := by
  set p := gradient Δ (gateOne ι)
  by_cases hp : p = 0
  · refine ⟨0, by simp, ?_⟩
    simp [hp]
  · have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    · rw [(localSensitivity_directional hΔ (‖p‖⁻¹ • p)).1, inner_smul_right,
        real_inner_self_eq_norm_sq, pressureMagnitude_def]
      have hval : ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by field_simp [hnorm_pos.ne']
      rw [hval, abs_of_pos hnorm_pos]

/-- Greatest-element characterization of $P = \max_{\|v\|_2 \le 1} |D\Delta(\mathbf{1})[v]|$. -/
theorem localSensitivity_isGreatest {ι : Type*} [Fintype ι]
    {Δ : EuclideanSpace ℝ ι → ℝ} (hΔ : DifferentiableAt ℝ Δ (gateOne ι)) :
    IsGreatest
      {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 ∧ r = |fderiv ℝ Δ (gateOne ι) v|}
      (pressureMagnitude (gradient Δ (gateOne ι))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, heq⟩ := exists_unitBall_abs_fderiv_eq_pressureMagnitude hΔ
    exact ⟨v, hv, heq.symm⟩
  · rintro r ⟨v, hv, rfl⟩
    exact abs_fderiv_le_pressureMagnitude hΔ hv

/-- Supremum identity $P = \sup_{\|v\|_2 \le 1} |D\Delta(\mathbf{1})[v]|$. -/
theorem localSensitivity_sSup {ι : Type*} [Fintype ι]
    {Δ : EuclideanSpace ℝ ι → ℝ} (hΔ : DifferentiableAt ℝ Δ (gateOne ι)) :
    sSup {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 ∧ r = |fderiv ℝ Δ (gateOne ι) v|} =
      pressureMagnitude (gradient Δ (gateOne ι)) :=
  (localSensitivity_isGreatest hΔ).csSup_eq

/-- **Local Sensitivity Interpretation**: If $\Delta$ is differentiable at $g = \mathbf{1}$ with
gradient $p = \nabla \Delta(\mathbf{1})$, then $D\Delta(\mathbf{1})[v] = \langle p, v \rangle$ for
every direction $v$, and $\|p\|_2 = \max_{\|v\|_2 \le 1} |D\Delta(\mathbf{1})[v]|$. -/
theorem local_sensitivity {ι : Type*} [Fintype ι]
    {Δ : EuclideanSpace ℝ ι → ℝ} (hΔ : DifferentiableAt ℝ Δ (gateOne ι)) :
    (∀ v : EuclideanSpace ℝ ι,
      fderiv ℝ Δ (gateOne ι) v = inner ℝ (gradient Δ (gateOne ι)) v) ∧
    IsGreatest
      {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 ∧ r = |fderiv ℝ Δ (gateOne ι) v|}
      (pressureMagnitude (gradient Δ (gateOne ι))) :=
  ⟨fun v ↦ (localSensitivity_directional hΔ v).1, localSensitivity_isGreatest hΔ⟩

/-- **Local Sensitivity Interpretation for Probe Loss Contrast**: Let
$\Delta_t(g) = \mathcal{L}_{\mathcal{Q}}(c_t[g]) - \mathcal{L}_{\mathcal{Q}}(d_0[g])$. If $\Delta_t$
is differentiable at $g = \mathbf{1}$, then $D\Delta_t(\mathbf{1})[v] = \langle p_t, v \rangle$ for
every perturbation direction $v$, and $P_t = \max_{\|v\|_2 \le 1} |D\Delta_t(\mathbf{1})[v]|$. -/
theorem local_sensitivity_contrast {Q ι : Type*} [Fintype Q] [Fintype ι]
    {lossC lossD : Q → EuclideanSpace ℝ ι → ℝ}
    (hΔ : DifferentiableAt ℝ (lossContrast lossC lossD) (gateOne ι)) :
    (∀ v : EuclideanSpace ℝ ι,
      fderiv ℝ (lossContrast lossC lossD) (gateOne ι) v =
        inner ℝ (backwardPressure lossC lossD) v) ∧
    IsGreatest
      {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 ∧
        r = |fderiv ℝ (lossContrast lossC lossD) (gateOne ι) v|}
      (pressureMagnitude (backwardPressure lossC lossD)) := by
  obtain ⟨hdir, hmax⟩ := local_sensitivity hΔ
  rw [← backwardPressure_def] at hdir hmax
  exact ⟨hdir, hmax⟩

end LocalSensitivity

end Papers.arxiv_2610_05504
