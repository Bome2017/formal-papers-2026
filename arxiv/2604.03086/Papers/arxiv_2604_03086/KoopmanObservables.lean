module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2604_03086.InducedFlow
public import Papers.arxiv_2604_03086.WendlandKernel

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Lipschitz Observable Spaces, RKHS Embeddings, Koopman Operators, and Nodal Projections

Formalization of Section III (Eqs. (11)–(12), Lemma 3, Lemma 4, Corollary 1), Section III-A
(Eqs. (13)–(15) and RKHS kernel interpolation operator $\mathcal{I}_{\mathds{X}}$), Section III-B
(Eqs. (17)–(18)), and the kernel-interpolant Lipschitz estimates for Theorem 1
(`main.tex:1391–1410`) of `arXiv:2604.03086v2`, under standard Lean axioms:
- Observable spaces $\mathrm{Lip}(W)$ (Eq. (11), `main.tex:635–647`) and
  $\mathrm{Lip}(\mathcal{Z})$ (Eq. (12), `main.tex:650–673`).
- Lemma 3 (`\label{lem:induced_obs}`, `main.tex:677–727`): $\tilde{\psi} = \psi \circ \mathcal{R}$
  contracts the Lipschitz norm from $W$ to $\mathcal{Z}$.
- Lemma 4 (`\label{lem:rkhs_lip}`, `main.tex:761–838`): continuous embedding
  $\mathcal{H} \hookrightarrow \mathrm{Lip}(\mathcal{Z})$ from $C^2$ kernel regularity on an open
  neighborhood of $\mathcal{Z}$, with explicit bounds for `wendlandKernel1` and
  `RadialBasis.maternC2Kernel`.
- Corollary 1 (`\label{cor1}`, `main.tex:888–910`): $\widehat{g} = g \circ \mathcal{Q}$ embeds
  $\mathcal{H}$ continuously into $\mathrm{Lip}(W)$.
- Section III-A (`main.tex:916–968`, Eqs. (13)–(15)) and
  Section III-B (`main.tex:985–992`, Eqs. (17)–(18)): Koopman operators
  $\mathcal{K}, \tilde{\mathcal{K}}$ (Eq. (13)), lifted features $\boldsymbol{\Psi}$ (Eq. (17)),
  cross-kernel matrix $K_Y$ / $K_{\tilde{F}(\mathds{X})}$ (Eq. (15)), Eq. (14) operator matrix
  $\tilde{K} = K_{\mathds{X}}^{-1} K_{\tilde{F}(\mathds{X})} K_{\mathds{X}}^{-1}$, surrogate
  matrices $\mathbf{A}^\star, \mathbf{A}$ (Eq. (18)), and kernel interpolation operator
  $\mathcal{I}_{\mathds{X}}$ (nodal projection) identified with `RKHS.kernelInterpolant`.
- Supporting estimates for Theorem 1 (`main.tex:1391–1410`): block-supremum Lipschitz bounds on
  $\tilde{F}$, $\tilde{\mathcal{K}} f$, and `nodalProjectionElem` (`abs_nodalProjectionElem_sub_le`)
  yielding the fill-distance interpolation error bound.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap ContinuousLinearMap InnerProductSpace
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Lipschitz Observable Spaces $\mathrm{Lip}(W)$ and $\mathrm{Lip}(\mathcal{Z})$ -/

private lemma sSup_abs_le {α : Type*} {S : Set α} {f : α → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ S, |f x| ≤ B) : sSup ((fun x ↦ |f x|) '' S) ≤ B := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h, hB0]
  · exact csSup_le (h.image _) fun _ ⟨_, hx, he⟩ ↦ he ▸ hB _ hx

private lemma abs_sub_le_quot_mul {α : Type*} {S : Set α} {d : α → α → ℝ} {f : α → ℝ}
    (hd0 : ∀ x, d x x = 0) (hdp : ∀ {x y}, x ≠ y → 0 < d x y)
    (hL : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * d x y)
    {x₁ x₂ : α} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) :
    |f x₁ - f x₂| ≤ sSup {q : ℝ | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ q = |f a - f b| / d a b} * d x₁ x₂ := by
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · simp [hd0]
  · obtain ⟨L, _, hL⟩ := hL
    rw [← div_le_iff₀ (hdp hne)]
    exact le_csSup ⟨L, fun _ ⟨a, ha, b, hb, hab,
      he⟩ ↦ he ▸ (div_le_iff₀ (hdp hab)).mpr (hL a ha b hb)⟩
      ⟨x₁, h₁, x₂, h₂, hne, rfl⟩

private lemma sSup_quot_le {α : Type*} {S : Set α} {d : α → α → ℝ} {f : α → ℝ} {L : ℝ}
    (hdp : ∀ {x y}, x ≠ y → 0 < d x y) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * d x y) :
    sSup {q : ℝ | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ q = |f a - f b| / d a b} ≤ L := by
  let Q := {q : ℝ | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ q = |f a - f b| / d a b}
  rcases Q.eq_empty_or_nonempty with h | h
  · change sSup Q ≤ L; simpa [h] using hL0
  · exact csSup_le h fun _ ⟨a, ha, b, hb, hab, he⟩ ↦ he ▸ (div_le_iff₀ (hdp hab)).mpr (hL a ha b hb)

private lemma blockSupNorm_sub_pos {M n : ℕ} {ζ₁ ζ₂ : DiscretizedSpace M n} (hne : ζ₁ ≠ ζ₂) :
    0 < blockSupNorm (ζ₁ - ζ₂) :=
  lt_of_le_of_ne (blockSupNorm_nonneg _)
    (Ne.symm (mt blockSupNorm_eq_zero_iff.mp (sub_ne_zero.mpr hne)))

/-- Uniform supremum norm $\|\psi\|_\infty := \sup_{\eta \in W} |\psi(\eta)|$ on $W$
(Eq. (11), `main.tex:635–647`). -/
noncomputable def supNormOnW (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) : ℝ :=
  sSup ((fun η ↦ |ψ η|) '' operationalDomain τd n γ Lθ)
/-- Lipschitz seminorm $\mathrm{Lip}_W(\psi)$ over $W$
(Eq. (11), `main.tex:635–647`). -/
noncomputable def lipSeminormOnW (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) : ℝ :=
  sSup {q : ℝ | ∃ η₁ ∈ operationalDomain τd n γ Lθ, ∃ η₂ ∈ operationalDomain τd n γ Lθ,
    η₁ ≠ η₂ ∧ q = |ψ η₁ - ψ η₂| / ‖η₁ - η₂‖}
/-- Lipschitz norm $\|\psi\|_{\mathrm{Lip}_W} := \|\psi\|_\infty + \mathrm{Lip}_W(\psi)$
(Eq. (11), `main.tex:635–647`). -/
noncomputable def lipNormOnW (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) : ℝ :=
  supNormOnW τd n γ Lθ ψ + lipSeminormOnW τd n γ Lθ ψ
theorem lipNormOnW_def (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) :
    lipNormOnW τd n γ Lθ ψ = supNormOnW τd n γ Lθ ψ + lipSeminormOnW τd n γ Lθ ψ := by rfl
/-- Membership predicate for $\mathrm{Lip}(W)$ of bounded Lipschitz functionals on $W$
(Eq. (11), `main.tex:635–647`). -/
def IsLipschitzObservableOnW (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ operationalDomain τd n γ Lθ, |ψ η| ≤ B) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ η₁ ∈ operationalDomain τd n γ Lθ, ∀ η₂ ∈ operationalDomain τd n γ Lθ,
      |ψ η₁ - ψ η₂| ≤ L * ‖η₁ - η₂‖)
theorem supNormOnW_nonneg (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) :
    0 ≤ supNormOnW τd n γ Lθ ψ := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
theorem lipSeminormOnW_nonneg (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) :
    0 ≤ lipSeminormOnW τd n γ Lθ ψ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ div_nonneg (abs_nonneg _) (norm_nonneg _)
theorem lipNormOnW_nonneg (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) (ψ : HistorySpace τd n → ℝ) :
    0 ≤ lipNormOnW τd n γ Lθ ψ :=
  add_nonneg (supNormOnW_nonneg τd n γ Lθ ψ) (lipSeminormOnW_nonneg τd n γ Lθ ψ)

section LipWProps
variable {τd : ℝ} {n : ℕ} {γ Lθ : ℝ} {ψ : HistorySpace τd n → ℝ}
theorem abs_apply_le_supNormOnW (hψ : IsLipschitzObservableOnW τd n γ Lθ ψ)
    {η : HistorySpace τd n} (hη : η ∈ operationalDomain τd n γ Lθ) :
    |ψ η| ≤ supNormOnW τd n γ Lθ ψ :=
  let ⟨⟨B, _, hB⟩, _⟩ := hψ
  le_csSup ⟨B, fun _ ⟨_, h, he⟩ ↦ he ▸ hB _ h⟩ (Set.mem_image_of_mem _ hη)
theorem supNormOnW_le_of_bound {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ η ∈ operationalDomain τd n γ Lθ, |ψ η| ≤ B) : supNormOnW τd n γ Lθ ψ ≤ B :=
  sSup_abs_le hB0 hB
theorem abs_sub_le_lipSeminormOnW_mul (hψ : IsLipschitzObservableOnW τd n γ Lθ ψ)
    {η₁ η₂ : HistorySpace τd n} (hη₁ : η₁ ∈ operationalDomain τd n γ Lθ)
    (hη₂ : η₂ ∈ operationalDomain τd n γ Lθ) :
    |ψ η₁ - ψ η₂| ≤ lipSeminormOnW τd n γ Lθ ψ * ‖η₁ - η₂‖ :=
  abs_sub_le_quot_mul (d := fun a b ↦ ‖a - b‖) (fun _ ↦ by simp) norm_sub_pos_iff.mpr hψ.2 hη₁ hη₂
theorem lipSeminormOnW_le_of_bound {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ η₁ ∈ operationalDomain τd n γ Lθ, ∀ η₂ ∈ operationalDomain τd n γ Lθ,
      |ψ η₁ - ψ η₂| ≤ L * ‖η₁ - η₂‖) : lipSeminormOnW τd n γ Lθ ψ ≤ L :=
  sSup_quot_le (d := fun a b ↦ ‖a - b‖) norm_sub_pos_iff.mpr hL0 hL
end LipWProps

/-- Supremum norm $\|\tilde{\psi}\|_\infty$ on $\mathcal{Z}$
(Eq. (12), `main.tex:650–673`). -/
noncomputable def supNormOnZ (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) (ψ : DiscretizedSpace M n → ℝ) : ℝ :=
  sSup ((fun ζ ↦ |ψ ζ|) '' discretizedDomain τd M n γ Lθ)
/-- Block-supremum Lipschitz seminorm $\mathrm{Lip}_{\mathcal{Z}}(\tilde{\psi})$
(Eq. (12), `main.tex:650–673`). -/
noncomputable def lipSeminormOnZ (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ)
    (ψ : DiscretizedSpace M n → ℝ) : ℝ :=
  sSup {q : ℝ | ∃ ζ₁ ∈ discretizedDomain τd M n γ Lθ, ∃ ζ₂ ∈ discretizedDomain τd M n γ Lθ,
    ζ₁ ≠ ζ₂ ∧ q = |ψ ζ₁ - ψ ζ₂| / blockSupNorm (ζ₁ - ζ₂)}
/-- Lipschitz norm $\|\tilde{\psi}\|_{\mathrm{Lip}_{\mathcal{Z}}}$ on $\mathcal{Z}$
(Eq. (12), `main.tex:650–673`). -/
noncomputable def lipNormOnZ (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) (ψ : DiscretizedSpace M n → ℝ) : ℝ :=
  supNormOnZ τd M n γ Lθ ψ + lipSeminormOnZ τd M n γ Lθ ψ
theorem lipNormOnZ_def (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) (ψ : DiscretizedSpace M n → ℝ) :
    lipNormOnZ τd M n γ Lθ ψ = supNormOnZ τd M n γ Lθ ψ + lipSeminormOnZ τd M n γ Lθ ψ := by rfl
/-- Membership predicate for $\mathrm{Lip}(\mathcal{Z})$ of bounded Lipschitz functions on
$\mathcal{Z}$ (Eq. (12), `main.tex:650–673`). -/
def IsLipschitzObservableOnZ (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ)
    (ψ : DiscretizedSpace M n → ℝ) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ discretizedDomain τd M n γ Lθ, |ψ ζ| ≤ B) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ ζ₁ ∈ discretizedDomain τd M n γ Lθ, ∀ ζ₂ ∈ discretizedDomain τd M n γ Lθ,
      |ψ ζ₁ - ψ ζ₂| ≤ L * blockSupNorm (ζ₁ - ζ₂))
theorem supNormOnZ_nonneg (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) (ψ : DiscretizedSpace M n → ℝ) :
    0 ≤ supNormOnZ τd M n γ Lθ ψ := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
theorem lipSeminormOnZ_nonneg (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) (ψ : DiscretizedSpace M n → ℝ) :
    0 ≤ lipSeminormOnZ τd M n γ Lθ ψ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ div_nonneg (abs_nonneg _) (blockSupNorm_nonneg _)
theorem lipNormOnZ_nonneg (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) (ψ : DiscretizedSpace M n → ℝ) :
    0 ≤ lipNormOnZ τd M n γ Lθ ψ :=
  add_nonneg (supNormOnZ_nonneg τd M n γ Lθ ψ) (lipSeminormOnZ_nonneg τd M n γ Lθ ψ)

section LipZProps
variable {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ} {ψ : DiscretizedSpace M n → ℝ}
theorem abs_apply_le_supNormOnZ (hψ : IsLipschitzObservableOnZ τd M n γ Lθ ψ)
    {ζ : DiscretizedSpace M n} (hζ : ζ ∈ discretizedDomain τd M n γ Lθ) :
    |ψ ζ| ≤ supNormOnZ τd M n γ Lθ ψ :=
  let ⟨⟨B, _, hB⟩, _⟩ := hψ
  le_csSup ⟨B, fun _ ⟨_, h, he⟩ ↦ he ▸ hB _ h⟩ (Set.mem_image_of_mem _ hζ)
theorem supNormOnZ_le_of_bound {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, |ψ ζ| ≤ B) : supNormOnZ τd M n γ Lθ ψ ≤ B :=
  sSup_abs_le hB0 hB
theorem abs_sub_le_lipSeminormOnZ_mul (hψ : IsLipschitzObservableOnZ τd M n γ Lθ ψ)
    {ζ₁ ζ₂ : DiscretizedSpace M n} (hζ₁ : ζ₁ ∈ discretizedDomain τd M n γ Lθ)
    (hζ₂ : ζ₂ ∈ discretizedDomain τd M n γ Lθ) :
    |ψ ζ₁ - ψ ζ₂| ≤ lipSeminormOnZ τd M n γ Lθ ψ * blockSupNorm (ζ₁ - ζ₂) :=
  abs_sub_le_quot_mul (d := fun a b ↦ blockSupNorm (a - b)) (fun _ ↦ by simp)
    blockSupNorm_sub_pos hψ.2 hζ₁ hζ₂
theorem lipSeminormOnZ_le_of_bound {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ ζ₁ ∈ discretizedDomain τd M n γ Lθ, ∀ ζ₂ ∈ discretizedDomain τd M n γ Lθ,
      |ψ ζ₁ - ψ ζ₂| ≤ L * blockSupNorm (ζ₁ - ζ₂)) : lipSeminormOnZ τd M n γ Lθ ψ ≤ L :=
  sSup_quot_le (d := fun a b ↦ blockSupNorm (a - b)) blockSupNorm_sub_pos hL0 hL
end LipZProps

/-! ### 2. Induced Observable $\tilde{\psi} := \psi \circ \mathcal{R}$ -/

/-- The induced observable $\tilde{\psi} := \psi \circ \mathcal{R}$ on $\mathbb{R}^{nM}$. -/
noncomputable def inducedObservable (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (ψ : HistorySpace τd n → ℝ) : DiscretizedSpace M n → ℝ :=
  ψ ∘ reconstructionCLM τd M n hτ hM
@[simp, grind =]
theorem inducedObservable_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (ψ : HistorySpace τd n → ℝ) (ζ : DiscretizedSpace M n) :
    inducedObservable τd M n hτ hM ψ ζ = ψ (reconstructionCLM τd M n hτ hM ζ) := by rfl

section InducedObs
variable {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ : ℝ} {ψ : HistorySpace τd n → ℝ}

/-- **Lemma 3 (`\label{lem:induced_obs}`, `main.tex:677–727`)**: If $\psi \in \mathrm{Lip}(W)$,
then $\tilde{\psi} := \psi \circ \mathcal{R} \in \mathrm{Lip}(\mathcal{Z})$. -/
theorem isLipschitzObservableOnZ_inducedObservable (hψ : IsLipschitzObservableOnW τd n γ Lθ ψ) :
    IsLipschitzObservableOnZ τd M n γ Lθ (inducedObservable τd M n hτ hM ψ) := by
  obtain ⟨⟨B, hB0, hB⟩, ⟨L, hL0, hL⟩⟩ := hψ
  exact ⟨⟨B, hB0, fun _ hζ ↦ hB _ (reconstructionCLM_mem_operationalDomain hτ hM hζ)⟩,
    ⟨L, hL0, fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ (hL _ (reconstructionCLM_mem_operationalDomain hτ hM hζ₁) _
      (reconstructionCLM_mem_operationalDomain hτ hM hζ₂)).trans
      (mul_le_mul_of_nonneg_left (norm_reconstructionCLM_sub_le hτ hM ζ₁ ζ₂) hL0)⟩⟩
theorem supNormOnZ_inducedObservable_le (hψ : IsLipschitzObservableOnW τd n γ Lθ ψ) :
    supNormOnZ τd M n γ Lθ (inducedObservable τd M n hτ hM ψ) ≤ supNormOnW τd n γ Lθ ψ :=
  supNormOnZ_le_of_bound (supNormOnW_nonneg τd n γ Lθ ψ) fun _ hζ ↦
    abs_apply_le_supNormOnW hψ (reconstructionCLM_mem_operationalDomain hτ hM hζ)
theorem lipSeminormOnZ_inducedObservable_le (hψ : IsLipschitzObservableOnW τd n γ Lθ ψ) :
    lipSeminormOnZ τd M n γ Lθ (inducedObservable τd M n hτ hM ψ) ≤
      lipSeminormOnW τd n γ Lθ ψ :=
  lipSeminormOnZ_le_of_bound (lipSeminormOnW_nonneg τd n γ Lθ ψ) fun ζ₁ hζ₁ ζ₂ hζ₂ ↦
    (abs_sub_le_lipSeminormOnW_mul hψ (reconstructionCLM_mem_operationalDomain hτ hM hζ₁)
      (reconstructionCLM_mem_operationalDomain hτ hM hζ₂)).trans
      (mul_le_mul_of_nonneg_left (norm_reconstructionCLM_sub_le hτ hM ζ₁ ζ₂)
        (lipSeminormOnW_nonneg τd n γ Lθ ψ))
/-- **Lemma 3 (`\label{lem:induced_obs}`, `main.tex:677–727`)**: For $\psi \in \mathrm{Lip}(W)$,
$\|\psi \circ \mathcal{R}\|_{\mathrm{Lip}_{\mathcal{Z}}} \le \|\psi\|_{\mathrm{Lip}_W}$. -/
theorem lipNormOnZ_inducedObservable_le (hψ : IsLipschitzObservableOnW τd n γ Lθ ψ) :
    lipNormOnZ τd M n γ Lθ (inducedObservable τd M n hτ hM ψ) ≤ lipNormOnW τd n γ Lθ ψ :=
  add_le_add (supNormOnZ_inducedObservable_le hτ hM hψ)
    (lipSeminormOnZ_inducedObservable_le hτ hM hψ)
end InducedObs

/-! ### 3. RKHS Embedding into $\mathrm{Lip}(\mathcal{Z})$ and $C^2$ Kernel Producers -/

/-- Kernel feature regularity bounds on $\mathcal{Z}$ (Lemma 4,
`main.tex:761–838`): $\|\varphi_\zeta\|_{\mathcal{H}} \le C_0$ and
$\|\varphi_{\zeta_1} - \varphi_{\zeta_2}\|_{\mathcal{H}} \le
C_1\,\|\zeta_1 - \zeta_2\|_{b,\infty}$. -/
structure HasBoundedLipschitzKernelFeatures (τd : ℝ) (M n : ℕ) (γ Lθ C₀ C₁ : ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] : Prop where
  C₀_pos : 0 < C₀
  C₁_pos : 0 < C₁
  kerFun_norm_le : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ‖RKHS.kerFun H ζ 1‖ ≤ C₀
  kerFun_sub_norm_le : ∀ ζ₁ ∈ discretizedDomain τd M n γ Lθ,
    ∀ ζ₂ ∈ discretizedDomain τd M n γ Lθ,
      ‖RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1‖ ≤ C₁ * blockSupNorm (ζ₁ - ζ₂)

section RkhsEmbedding
variable {τd : ℝ} {M n : ℕ} {γ Lθ C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]

/-- Reproducing Cauchy–Schwarz estimate (Lemma 4, `main.tex:773–787`):
$|g(\zeta)| \le \|g\|_{\mathcal{H}}\,\|\varphi_\zeta\|_{\mathcal{H}}$. -/
theorem abs_rkhs_apply_le_norm_mul_kerFun (Ψ : H) (ζ : DiscretizedSpace M n) :
    |Ψ ζ| ≤ ‖Ψ‖ * ‖RKHS.kerFun H ζ 1‖ := by
  have hrep : Ψ ζ = ⟪Ψ, RKHS.kerFun H ζ 1⟫_ℝ := by simp
  rw [hrep]; exact abs_real_inner_le_norm Ψ (RKHS.kerFun H ζ 1)
/-- Reproducing difference Cauchy–Schwarz estimate (Lemma 4, `main.tex:801–814`). -/
theorem abs_rkhs_sub_apply_le_norm_mul_kerFun_sub (Ψ : H) (ζ₁ ζ₂ : DiscretizedSpace M n) :
    |Ψ ζ₁ - Ψ ζ₂| ≤ ‖Ψ‖ * ‖RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1‖ := by
  simpa only [mul_comm] using RKHS.abs_sub_le_norm_kerFun_sub_mul_norm Ψ ζ₁ ζ₂
theorem abs_rkhs_apply_le_C₀_mul_norm
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H) (Ψ : H)
    {ζ : DiscretizedSpace M n} (hζ : ζ ∈ discretizedDomain τd M n γ Lθ) : |Ψ ζ| ≤ C₀ * ‖Ψ‖ :=
  (abs_rkhs_apply_le_norm_mul_kerFun Ψ ζ).trans <|
    (mul_le_mul_of_nonneg_left (hK.kerFun_norm_le ζ hζ) (norm_nonneg Ψ)).trans_eq (mul_comm _ _)
theorem abs_rkhs_sub_le_C₁_mul_norm_mul_blockSupNorm
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H) (Ψ : H)
    {ζ₁ ζ₂ : DiscretizedSpace M n} (hζ₁ : ζ₁ ∈ discretizedDomain τd M n γ Lθ)
    (hζ₂ : ζ₂ ∈ discretizedDomain τd M n γ Lθ) :
    |Ψ ζ₁ - Ψ ζ₂| ≤ C₁ * ‖Ψ‖ * blockSupNorm (ζ₁ - ζ₂) :=
  (abs_rkhs_sub_apply_le_norm_mul_kerFun_sub Ψ ζ₁ ζ₂).trans <|
    (mul_le_mul_of_nonneg_left (hK.kerFun_sub_norm_le ζ₁ hζ₁ ζ₂ hζ₂) (norm_nonneg Ψ)).trans_eq
      (by ring)
theorem supNormOnZ_rkhs_le (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H) (Ψ : H) :
    supNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ≤ C₀ * ‖Ψ‖ :=
  supNormOnZ_le_of_bound (mul_nonneg hK.C₀_pos.le (norm_nonneg Ψ))
    fun _ hζ ↦ abs_rkhs_apply_le_C₀_mul_norm hK Ψ hζ
theorem lipSeminormOnZ_rkhs_le (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    (Ψ : H) : lipSeminormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ≤ C₁ * ‖Ψ‖ :=
  lipSeminormOnZ_le_of_bound (mul_nonneg hK.C₁_pos.le (norm_nonneg Ψ))
    fun _ hζ₁ _ hζ₂ ↦ abs_rkhs_sub_le_C₁_mul_norm_mul_blockSupNorm hK Ψ hζ₁ hζ₂
theorem isLipschitzObservableOnZ_rkhs (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    (Ψ : H) : IsLipschitzObservableOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) :=
  ⟨⟨C₀ * ‖Ψ‖, mul_nonneg hK.C₀_pos.le (norm_nonneg Ψ),
      fun _ hζ ↦ abs_rkhs_apply_le_C₀_mul_norm hK Ψ hζ⟩,
    ⟨C₁ * ‖Ψ‖, mul_nonneg hK.C₁_pos.le (norm_nonneg Ψ),
      fun _ hζ₁ _ hζ₂ ↦ abs_rkhs_sub_le_C₁_mul_norm_mul_blockSupNorm hK Ψ hζ₁ hζ₂⟩⟩
/-- **Lemma 4 (`\label{lem:rkhs_lip}`, `main.tex:761–838`)**: Continuous RKHS embedding bound
$\|g\|_{\mathrm{Lip}_{\mathcal{Z}}} \le (C_0 + C_1)\,\|g\|_{\mathcal{H}}$. -/
theorem lipNormOnZ_rkhs_le (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H) (Ψ : H) :
    lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ≤ (C₀ + C₁) * ‖Ψ‖ := by
  rw [lipNormOnZ_def, add_mul]
  exact add_le_add (supNormOnZ_rkhs_le hK Ψ) (lipSeminormOnZ_rkhs_le hK Ψ)

/-- Any reproducing kernel $k$ that is $C^2$ on an open neighborhood $V \supseteq \mathcal{Z}$
has bounded Lipschitz canonical features on $\mathcal{Z}$ (`main.tex:788–822`). -/
theorem hasBoundedLipschitzKernelFeatures_of_contDiffOn [NeZero M]
    {V : Set (DiscretizedSpace M n)} (hV : IsOpen V) (hZV : discretizedDomain τd M n γ Lθ ⊆ V)
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (V ×ˢ V))
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) :
    ∃ C₀ C₁ : ℝ, HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H := by
  have hZc := isCompact_discretizedDomain τd M n γ Lθ
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := RKHS.exists_norm_kerFun_le_of_isCompact hZc
    (hk_c2.continuousOn.mono (Set.prod_mono hZV hZV)) hk
  obtain ⟨Lφ, hLφ_nn, hLφ⟩ := RKHS.exists_norm_kerFun_sub_le_of_isCompact hZc hV hZV hk_c2 hk
  refine ⟨B₀ + 1, Lφ * Real.sqrt M + 1, by linarith,
    by linarith [mul_nonneg hLφ_nn (Real.sqrt_nonneg M)],
    fun ζ hζ ↦ by linarith [hB₀ ζ hζ], fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
  calc ‖RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1‖ ≤ Lφ * ‖ζ₁ - ζ₂‖ := hLφ ζ₁ hζ₁ ζ₂ hζ₂
    _ ≤ Lφ * (Real.sqrt M * blockSupNorm (ζ₁ - ζ₂)) :=
        mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_blockSupNorm (ζ₁ - ζ₂)) hLφ_nn
    _ ≤ (Lφ * Real.sqrt M + 1) * blockSupNorm (ζ₁ - ζ₂) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (blockSupNorm_nonneg _)

/-- **Lemma 4 (`\label{lem:rkhs_lip}`, `main.tex:761–838`)**: Direct continuous embedding
$\mathcal{H} \hookrightarrow \mathrm{Lip}(\mathcal{Z})$ from $C^2$ regularity of the reproducing
kernel on an open neighborhood $V \supseteq \mathcal{Z}$. -/
theorem exists_lipNormOnZ_rkhs_le_of_contDiffOn [NeZero M]
    {V : Set (DiscretizedSpace M n)} (hV : IsOpen V) (hZV : discretizedDomain τd M n γ Lθ ⊆ V)
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (V ×ˢ V))
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) :
    ∃ CH : ℝ, 0 < CH ∧ ∀ Ψ : H,
      IsLipschitzObservableOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ∧
        lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ≤ CH * ‖Ψ‖ := by
  obtain ⟨C₀, C₁, hK⟩ := hasBoundedLipschitzKernelFeatures_of_contDiffOn hV hZV hk_c2 hk
  exact ⟨C₀ + C₁, add_pos hK.C₀_pos hK.C₁_pos, fun Ψ ↦
    ⟨isLipschitzObservableOnZ_rkhs hK Ψ, lipNormOnZ_rkhs_le hK Ψ⟩⟩

/-- Explicit feature bounds on $\mathcal{Z}$ for `wendlandKernel1 M n` (`main.tex:618–627`), with
$C_0 = 1$ and $C_1 = \mathrm{wendlandLipConst}(M, n)$. -/
theorem hasBoundedLipschitzKernelFeatures_wendlandKernel1 (hM : 1 ≤ M)
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y) :
    HasBoundedLipschitzKernelFeatures τd M n γ Lθ 1 (wendlandLipConst M n) H := by
  refine ⟨one_pos, wendlandLipConst_pos hM, fun ζ _ ↦ (norm_kerFun_wendlandKernel1 hK ζ).le,
    fun ζ₁ _ ζ₂ _ ↦ ?_⟩
  let c : ℝ := Real.sqrt ((((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1))
  calc ‖RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1‖
      ≤ c * ‖ζ₁ - ζ₂‖ := norm_kerFun_sub_wendlandKernel1_le hK ζ₁ ζ₂
    _ ≤ c * (Real.sqrt M * blockSupNorm (ζ₁ - ζ₂)) :=
        mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_blockSupNorm (ζ₁ - ζ₂)) (Real.sqrt_nonneg _)
    _ = wendlandLipConst M n * blockSupNorm (ζ₁ - ζ₂) := by
        rw [wendlandLipConst_def]; dsimp [c]; ring

/-- Explicit feature bounds on $\mathcal{Z}$ for `RadialBasis.maternC2Kernel c` ($c \ge 0$),
with $C_0 = 1$ and $C_1 = c\sqrt{M} + 1$. -/
theorem hasBoundedLipschitzKernelFeatures_maternC2Kernel {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ x y, RKHS.kernel H x y 1 = RadialBasis.maternC2Kernel c x y) :
    HasBoundedLipschitzKernelFeatures τd M n γ Lθ 1 (c * Real.sqrt M + 1) H := by
  refine ⟨one_pos, by linarith [mul_nonneg hc (Real.sqrt_nonneg M)],
    fun ζ _ ↦ (RadialBasis.norm_kerFun_maternC2Kernel hK ζ).le, fun ζ₁ _ ζ₂ _ ↦ ?_⟩
  calc ‖RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1‖
      ≤ c * ‖ζ₁ - ζ₂‖ := RadialBasis.norm_kerFun_sub_maternC2Kernel_le hc hK ζ₁ ζ₂
    _ ≤ c * (Real.sqrt M * blockSupNorm (ζ₁ - ζ₂)) :=
        mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_blockSupNorm (ζ₁ - ζ₂)) hc
    _ ≤ (c * Real.sqrt M + 1) * blockSupNorm (ζ₁ - ζ₂) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (blockSupNorm_nonneg _)
end RkhsEmbedding

/-! ### 4. Sampled Observable $\widehat{g} := g \circ \mathcal{Q}$ -/

/-- The sampled observable $\widehat{g} := g \circ \mathcal{Q}$ on $\mathscr{C}$
(Corollary 1, `main.tex:888–910`). -/
noncomputable def sampledObservable (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (Ψ : DiscretizedSpace M n → ℝ) : HistorySpace τd n → ℝ :=
  Ψ ∘ samplingCLM τd M n hτ hM
@[simp, grind =]
theorem sampledObservable_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (Ψ : DiscretizedSpace M n → ℝ) (η : HistorySpace τd n) :
    sampledObservable τd M n hτ hM Ψ η = Ψ (samplingCLM τd M n hτ hM η) := by rfl

section SampledObs
variable {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ : ℝ} {Ψ : DiscretizedSpace M n → ℝ}

/-- **Corollary 1 (`\label{cor1}`, `main.tex:888–910`)**: If $g \in \mathrm{Lip}(\mathcal{Z})$,
then $\widehat{g} := g \circ \mathcal{Q} \in \mathrm{Lip}(W)$. -/
theorem isLipschitzObservableOnW_sampledObservable (hΨ : IsLipschitzObservableOnZ τd M n γ Lθ Ψ) :
    IsLipschitzObservableOnW τd n γ Lθ (sampledObservable τd M n hτ hM Ψ) := by
  obtain ⟨⟨B, hB0, hB⟩, ⟨L, hL0, hL⟩⟩ := hΨ
  refine ⟨⟨B, hB0, fun _ hη ↦ hB _ (samplingCLM_mem_discretizedDomain hτ hM hη)⟩,
    ⟨L, hL0, fun η₁ hη₁ η₂ hη₂ ↦ ?_⟩⟩
  calc |Ψ (samplingCLM τd M n hτ hM η₁) - Ψ (samplingCLM τd M n hτ hM η₂)|
      ≤ L * blockSupNorm (samplingCLM τd M n hτ hM (η₁ - η₂)) := by
        rw [map_sub]; exact hL _ (samplingCLM_mem_discretizedDomain hτ hM hη₁) _
          (samplingCLM_mem_discretizedDomain hτ hM hη₂)
    _ ≤ L * ‖η₁ - η₂‖ :=
        mul_le_mul_of_nonneg_left (blockSupNorm_samplingCLM_le τd M n hτ hM (η₁ - η₂)) hL0
theorem supNormOnW_sampledObservable_le (hΨ : IsLipschitzObservableOnZ τd M n γ Lθ Ψ) :
    supNormOnW τd n γ Lθ (sampledObservable τd M n hτ hM Ψ) ≤ supNormOnZ τd M n γ Lθ Ψ :=
  supNormOnW_le_of_bound (supNormOnZ_nonneg τd M n γ Lθ Ψ) fun _ hη ↦
    abs_apply_le_supNormOnZ hΨ (samplingCLM_mem_discretizedDomain hτ hM hη)
theorem lipSeminormOnW_sampledObservable_le (hΨ : IsLipschitzObservableOnZ τd M n γ Lθ Ψ) :
    lipSeminormOnW τd n γ Lθ (sampledObservable τd M n hτ hM Ψ) ≤
      lipSeminormOnZ τd M n γ Lθ Ψ := by
  refine lipSeminormOnW_le_of_bound (lipSeminormOnZ_nonneg τd M n γ Lθ Ψ) fun η₁ hη₁ η₂ hη₂ ↦ ?_
  calc |Ψ (samplingCLM τd M n hτ hM η₁) - Ψ (samplingCLM τd M n hτ hM η₂)|
      ≤ lipSeminormOnZ τd M n γ Lθ Ψ * blockSupNorm (samplingCLM τd M n hτ hM (η₁ - η₂)) := by
        rw [map_sub]; exact abs_sub_le_lipSeminormOnZ_mul hΨ
          (samplingCLM_mem_discretizedDomain hτ hM hη₁)
          (samplingCLM_mem_discretizedDomain hτ hM hη₂)
    _ ≤ lipSeminormOnZ τd M n γ Lθ Ψ * ‖η₁ - η₂‖ :=
        mul_le_mul_of_nonneg_left (blockSupNorm_samplingCLM_le τd M n hτ hM (η₁ - η₂))
          (lipSeminormOnZ_nonneg τd M n γ Lθ Ψ)
theorem lipNormOnW_sampledObservable_le (hΨ : IsLipschitzObservableOnZ τd M n γ Lθ Ψ) :
    lipNormOnW τd n γ Lθ (sampledObservable τd M n hτ hM Ψ) ≤ lipNormOnZ τd M n γ Lθ Ψ :=
  add_le_add (supNormOnW_sampledObservable_le hτ hM hΨ)
    (lipSeminormOnW_sampledObservable_le hτ hM hΨ)
end SampledObs

section SampledRkhs
variable {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ : ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (DiscretizedSpace M n) ℝ]

/-- **Corollary 1 (`\label{cor1}`, `main.tex:888–910`)**: For $g \in \mathcal{H}$,
$\widehat{g} := g \circ \mathcal{Q} \in \mathrm{Lip}(W)$ satisfies
$\|\widehat{g}\|_{\mathrm{Lip}(W)} \le \|g\|_{\mathrm{Lip}(\mathcal{Z})} \le
(C_0 + C_1)\,\|g\|_{\mathcal{H}}$. -/
theorem lipNormOnW_sampledObservable_rkhs_le {C₀ C₁ : ℝ}
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H) (Ψ : H) :
    IsLipschitzObservableOnW τd n γ Lθ (sampledObservable τd M n hτ hM (fun ζ ↦ Ψ ζ)) ∧
      lipNormOnW τd n γ Lθ (sampledObservable τd M n hτ hM (fun ζ ↦ Ψ ζ)) ≤
        lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ∧
      lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ≤ (C₀ + C₁) * ‖Ψ‖ :=
  ⟨isLipschitzObservableOnW_sampledObservable hτ hM (isLipschitzObservableOnZ_rkhs hK Ψ),
    lipNormOnW_sampledObservable_le hτ hM (isLipschitzObservableOnZ_rkhs hK Ψ),
    lipNormOnZ_rkhs_le hK Ψ⟩
/-- **Corollary 1 (`\label{cor1}`, `main.tex:888–910`)**: Sampled observable embedding directly
from $C^2$ regularity of the reproducing kernel on an open neighborhood $V \supseteq \mathcal{Z}$.
-/
theorem exists_lipNormOnW_sampledObservable_of_contDiffOn {V : Set (DiscretizedSpace M n)}
    (hV : IsOpen V) (hZV : discretizedDomain τd M n γ Lθ ⊆ V)
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (V ×ˢ V))
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) :
    ∃ CH : ℝ, 0 < CH ∧ ∀ Ψ : H,
      IsLipschitzObservableOnW τd n γ Lθ (sampledObservable τd M n hτ hM (fun ζ ↦ Ψ ζ)) ∧
        lipNormOnW τd n γ Lθ (sampledObservable τd M n hτ hM (fun ζ ↦ Ψ ζ)) ≤
          lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ∧
        lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ≤ CH * ‖Ψ‖ := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨C₀, C₁, hK⟩ := hasBoundedLipschitzKernelFeatures_of_contDiffOn hV hZV hk_c2 hk
  exact ⟨C₀ + C₁, add_pos hK.C₀_pos hK.C₁_pos,
    fun Ψ ↦ lipNormOnW_sampledObservable_rkhs_le hτ hM hK Ψ⟩
/-- Explicit sampled-observable bound for `wendlandKernel1 M n`. -/
theorem lipNormOnW_sampledObservable_wendlandKernel1_le
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y) (Ψ : H) :
    IsLipschitzObservableOnW τd n γ Lθ (sampledObservable τd M n hτ hM (fun ζ ↦ Ψ ζ)) ∧
      lipNormOnW τd n γ Lθ (sampledObservable τd M n hτ hM (fun ζ ↦ Ψ ζ)) ≤
        lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ∧
      lipNormOnZ τd M n γ Lθ (fun ζ ↦ Ψ ζ) ≤ (1 + wendlandLipConst M n) * ‖Ψ‖ :=
  lipNormOnW_sampledObservable_rkhs_le hτ hM
    (hasBoundedLipschitzKernelFeatures_wendlandKernel1 (by omega) hK) Ψ
end SampledRkhs

/-! ### 5. Koopman Operators, Lifted Features, Operator Matrices, and Nodal Projection -/

/-- Exact Koopman operator $(\mathcal{K}\psi)(\phi) := \psi(F(\phi))$ on $\mathscr{C}$
(Section III-A, Eq. (13), `main.tex:916–919`). -/
def koopmanOp {τd : ℝ} {n : ℕ} (F : HistorySpace τd n → HistorySpace τd n)
    (ψ : HistorySpace τd n → ℝ) : HistorySpace τd n → ℝ := ψ ∘ F
@[simp, grind =]
theorem koopmanOp_apply {τd : ℝ} {n : ℕ} (F : HistorySpace τd n → HistorySpace τd n)
    (ψ : HistorySpace τd n → ℝ) (φ : HistorySpace τd n) :
    koopmanOp F ψ φ = ψ (F φ) := by rfl

/-- Induced Koopman operator $(\tilde{\mathcal{K}}\tilde{\psi})(z) := \tilde{\psi}(\tilde{F}(z))$
on $\mathbb{R}^{nM}$ (Section III-A, `main.tex:920–927`). -/
noncomputable def inducedKoopmanOp (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (ψ : DiscretizedSpace M n → ℝ) :
    DiscretizedSpace M n → ℝ := ψ ∘ inducedFlow τd M n hτ hM F
@[simp, grind =]
theorem inducedKoopmanOp_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (ψ : DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) :
    inducedKoopmanOp τd M n hτ hM F ψ z = ψ (inducedFlow τd M n hτ hM F z) := by rfl
theorem inducedKoopmanOp_inducedObservable_samplingCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd)
    (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n) (ψ : HistorySpace τd n → ℝ)
    (φ : HistorySpace τd n) :
    inducedKoopmanOp τd M n hτ hM F (inducedObservable τd M n hτ hM ψ)
        (samplingCLM τd M n hτ hM φ) =
      ψ (projectionCLM τd M n hτ hM (F (projectionCLM τd M n hτ hM φ))) := by
  simp only [inducedKoopmanOp_apply, inducedObservable_apply, inducedFlow_samplingCLM_apply,
    projectionCLM_apply]

/-- Lifted feature vector $\boldsymbol{\Psi}(z) = [\Psi_1(z) \ \cdots \ \Psi_p(z)]^\top$
(Section III-B, Eq. (17), `main.tex:985–987`, cf. `main.tex:928–932`). -/
def liftedFeatureVec {M n p : ℕ} (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun ℓ : Fin p ↦ Ψ ℓ z
@[simp, grind =]
theorem liftedFeatureVec_apply {M n p : ℕ} (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) (ℓ : Fin p) : liftedFeatureVec Ψ z ℓ = Ψ ℓ z := by rfl
/-- Sampled lifted feature vector $\widehat{\boldsymbol{\Psi}}(\phi) :=
(\boldsymbol{\Psi} \circ \mathcal{Q})(\phi)$ (Appendix V-B, `main.tex:1382`). -/
noncomputable def sampledLiftedFeatureVec (τd : ℝ) (M n : ℕ) {p : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) (Ψ : Fin p → DiscretizedSpace M n → ℝ) (φ : HistorySpace τd n) :
    EuclideanSpace ℝ (Fin p) := liftedFeatureVec Ψ (samplingCLM τd M n hτ hM φ)
@[simp, grind =]
theorem sampledLiftedFeatureVec_apply (τd : ℝ) (M n : ℕ) {p : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (Ψ : Fin p → DiscretizedSpace M n → ℝ) (φ : HistorySpace τd n) (ℓ : Fin p) :
    sampledLiftedFeatureVec τd M n hτ hM Ψ φ ℓ = Ψ ℓ (samplingCLM τd M n hτ hM φ) := by rfl

section LiftedNorm
variable {p : ℕ} {H : Type*} [NormedAddCommGroup H]

/-- Combined RKHS norm $\|\boldsymbol{\Psi}\|_{\mathcal{H}} :=
\|[\|\Psi_1\|_{\mathcal{H}} \ \cdots \ \|\Psi_p\|_{\mathcal{H}}]^\top\|_2$
(Theorem 1, `main.tex:1021–1026`). -/
noncomputable def liftedFeatureRkhsNorm (Ψ : Fin p → H) : ℝ :=
  ‖(WithLp.toLp 2 fun ℓ : Fin p ↦ ‖Ψ ℓ‖ : EuclideanSpace ℝ (Fin p))‖
theorem liftedFeatureRkhsNorm_def (Ψ : Fin p → H) :
    liftedFeatureRkhsNorm Ψ =
      ‖(WithLp.toLp 2 fun ℓ : Fin p ↦ ‖Ψ ℓ‖ : EuclideanSpace ℝ (Fin p))‖ := by rfl
theorem liftedFeatureRkhsNorm_nonneg (Ψ : Fin p → H) : 0 ≤ liftedFeatureRkhsNorm Ψ := norm_nonneg _
theorem liftedFeatureRkhsNorm_sq (Ψ : Fin p → H) :
    liftedFeatureRkhsNorm Ψ ^ 2 = ∑ ℓ : Fin p, ‖Ψ ℓ‖ ^ 2 := by
  rw [liftedFeatureRkhsNorm_def, EuclideanSpace.norm_sq_eq]; simp
theorem norm_vec_le_mul_liftedFeatureRkhsNorm (Ψ : Fin p → H) {v : EuclideanSpace ℝ (Fin p)}
    {c : ℝ} (hc : 0 ≤ c) (hv : ∀ ℓ : Fin p, |v ℓ| ≤ c * ‖Ψ ℓ‖) :
    ‖v‖ ≤ c * liftedFeatureRkhsNorm Ψ := by
  refine (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hc (liftedFeatureRkhsNorm_nonneg Ψ))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, liftedFeatureRkhsNorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun ℓ _ ↦ by
    rw [Real.norm_eq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv ℓ) 2
end LiftedNorm

theorem norm_liftedFeatureVec_le {τd : ℝ} {M n p : ℕ} {γ Lθ C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H) (Ψ : Fin p → H)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    ‖liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z‖ ≤ C₀ * liftedFeatureRkhsNorm Ψ :=
  norm_vec_le_mul_liftedFeatureRkhsNorm Ψ hK.C₀_pos.le fun ℓ ↦
    abs_rkhs_apply_le_C₀_mul_norm hK (Ψ ℓ) hz

section KoopmanMatrices
variable {M n p : ℕ} (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)

/-- Cross-kernel matrix $K_Y$ with $(i, j)$-entry $\mathrm{k}(z_j, y_i)$
(Section III-A, Eq. (15), `main.tex:960–968`). -/
def crossKernelMatrix (zCenter yTarget : Fin p → DiscretizedSpace M n) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ k (zCenter j) (yTarget i)
@[simp, grind =]
theorem crossKernelMatrix_apply (zCenter yTarget : Fin p → DiscretizedSpace M n) (i j : Fin p) :
    crossKernelMatrix k zCenter yTarget i j = k (zCenter j) (yTarget i) := by rfl
@[simp, grind =]
theorem crossKernelMatrix_self (zCenter : Fin p → DiscretizedSpace M n) :
    crossKernelMatrix k zCenter zCenter = kernelMatrix k zCenter := by
  ext i j; rw [crossKernelMatrix_apply, kernelMatrix_apply]
/-- Exact Koopman operator matrix
$\tilde{K} := K_{\mathds{X}}^{-1} K_{\tilde{F}(\mathds{X})} K_{\mathds{X}}^{-1}$
(Section III-A, Eq. (14), `main.tex:949–959`). -/
def exactOperatorMatrix (zCenter yExact : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Kinv * crossKernelMatrix k zCenter yExact * Kinv
theorem exactOperatorMatrix_def (zCenter yExact : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    exactOperatorMatrix k zCenter yExact Kinv =
      Kinv * crossKernelMatrix k zCenter yExact * Kinv := by rfl
/-- Exact projected Koopman surrogate matrix
$\mathbf{A}^\star := K_{\tilde{F}(\mathds{X})}^\top K_{\mathds{X}}^{-1}$
(Appendix V-B, `main.tex:1425`). -/
def exactSurrogateMatrix (zCenter yExact : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (crossKernelMatrix k zCenter yExact).transpose * Kinv
theorem exactSurrogateMatrix_def (zCenter yExact : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    exactSurrogateMatrix k zCenter yExact Kinv =
      (crossKernelMatrix k zCenter yExact).transpose * Kinv := by rfl
/-- Data-driven kEDMD surrogate transition matrix
$\mathbf{A} := K_{\hat{F}(\mathds{X})}^\top K_{\mathds{X}}^{-1}$
(Section III-B, Eq. (18), `main.tex:989–992`). -/
def dataSurrogateMatrix (zCenter Fhat : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (crossKernelMatrix k zCenter Fhat).transpose * Kinv
theorem dataSurrogateMatrix_def (zCenter Fhat : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    dataSurrogateMatrix k zCenter Fhat Kinv =
      (crossKernelMatrix k zCenter Fhat).transpose * Kinv := by rfl
theorem exactSurrogateMatrix_sub_dataSurrogateMatrix
    (zCenter yExact Fhat : Fin p → DiscretizedSpace M n) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    exactSurrogateMatrix k zCenter yExact Kinv - dataSurrogateMatrix k zCenter Fhat Kinv =
      ((crossKernelMatrix k zCenter yExact).transpose -
        (crossKernelMatrix k zCenter Fhat).transpose) * Kinv := by
  rw [exactSurrogateMatrix, dataSurrogateMatrix, sub_mul]
end KoopmanMatrices

section NodalProjection
variable {M n p : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (DiscretizedSpace M n) ℝ]

/-- RKHS kernel interpolation (nodal projection) operator
$\mathcal{I}_{\mathds{X}} g := \sum_{m=1}^p (K_{\mathds{X}}^{-1} g_{\mathds{X}})_m\,\varphi_{z_m}$
(Section III-A, `main.tex:933–945`). -/
noncomputable def nodalProjectionElem (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (g : DiscretizedSpace M n → ℝ) : H :=
  ∑ m : Fin p, (Kinv.mulVec (fun r ↦ g (zCenter r)) m) • RKHS.kerFun H (zCenter m) 1
theorem nodalProjectionElem_def (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (g : DiscretizedSpace M n → ℝ) :
    nodalProjectionElem H zCenter Kinv g =
      ∑ m : Fin p, (Kinv.mulVec (fun r ↦ g (zCenter r)) m) • RKHS.kerFun H (zCenter m) 1 := by rfl
/-- For `Kinv = (RKHS.collocationMatrix H zCenter)⁻¹`, `nodalProjectionElem` equals
`RKHS.kernelInterpolant` (`main.tex:933–945`). -/
theorem nodalProjectionElem_eq_kernelInterpolant (zCenter : Fin p → DiscretizedSpace M n)
    (g : DiscretizedSpace M n → ℝ) :
    nodalProjectionElem H zCenter (RKHS.collocationMatrix H zCenter)⁻¹ g =
      RKHS.kernelInterpolant H zCenter (fun r ↦ g (zCenter r)) := by
  rw [nodalProjectionElem_def, RKHS.kernelInterpolant_def]; simp only [RKHS.interpCoeffs_def]
theorem nodalProjectionElem_mem_nodalSubspace (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (g : DiscretizedSpace M n → ℝ) :
    nodalProjectionElem H zCenter Kinv g ∈ RKHS.nodalSubspace H zCenter := by
  rw [nodalProjectionElem]
  exact Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ _ (RKHS.kerFun_mem_nodalSubspace zCenter m)
theorem nodalProjectionElem_apply (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (g : DiscretizedSpace M n → ℝ) (z : DiscretizedSpace M n) :
    nodalProjectionElem H zCenter Kinv g z =
      ∑ m : Fin p, (Kinv.mulVec (fun r ↦ g (zCenter r)) m) * RKHS.kernel H z (zCenter m) 1 := by
  rw [← RKHS.eval_apply z, nodalProjectionElem, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, RKHS.eval_apply, RKHS.kerFun_apply, smul_eq_mul]
theorem nodalProjectionElem_interpolates (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    (g : DiscretizedSpace M n → ℝ) (r : Fin p) :
    nodalProjectionElem H zCenter Kinv g (zCenter r) = g (zCenter r) := by
  rw [nodalProjectionElem_apply]
  have hmul : (∑ m : Fin p, Kinv.mulVec (fun s ↦ g (zCenter s)) m *
        RKHS.kernel H (zCenter r) (zCenter m) 1) =
      ((kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv).mulVec
        (fun s ↦ g (zCenter s))) r := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm, kernelMatrix_apply]
  rw [hmul, hKinv, Matrix.one_mulVec]
theorem inner_sub_nodalProjectionElem_eq_zero (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    (f : H) {v : H} (hv : v ∈ RKHS.nodalSubspace H zCenter) :
    ⟪f - nodalProjectionElem H zCenter Kinv (fun z ↦ f z), v⟫_ℝ = 0 :=
  RKHS.inner_sub_eq_zero_of_mem_nodalSubspace
    (nodalProjectionElem_interpolates H zCenter Kinv hKinv (fun z ↦ f z)) hv
theorem abs_sub_nodalProjectionElem_le_powerFunction_mul_norm
    (zCenter : Fin p → DiscretizedSpace M n) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    (f : H) (z : DiscretizedSpace M n) :
    |f z - nodalProjectionElem H zCenter Kinv (fun w ↦ f w) z| ≤
      RKHS.powerFunction H zCenter z * ‖f‖ :=
  RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (nodalProjectionElem_mem_nodalSubspace H zCenter Kinv (fun w ↦ f w))
    (nodalProjectionElem_interpolates H zCenter Kinv hKinv (fun w ↦ f w)) z

/-- **Eq. (14) (`\label{eq:koop_ev}`, `main.tex:946–959`)**: Nodal operator matrix representation
for any $g \in V_{\mathds{X}} = \mathrm{RKHS.nodalSubspace}\ H\ \mathds{X}$:
$(\mathcal{I}_{\mathds{X}} \tilde{\mathcal{K}} g)(z) =
\sum_{\ell=1}^p (\tilde{K} g_{\mathds{X}})_\ell\,\varphi_{z_\ell}(z)$. -/
theorem nodalProjectionElem_inducedKoopman_eq_exactOperatorMatrix_of_mem_nodalSubspace
    {τd : ℝ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) (hkSym : ∀ x y, k x y = k y x)
    (F : HistorySpace τd n → HistorySpace τd n) (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (hKinv : kernelMatrix k zCenter * Kinv = 1)
    {f : H} (hf : f ∈ RKHS.nodalSubspace H zCenter) (z : DiscretizedSpace M n) :
    nodalProjectionElem H zCenter Kinv (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) z =
      ∑ ℓ : Fin p,
        (exactOperatorMatrix k zCenter (fun r ↦ inducedFlow τd M n hτ hM F (zCenter r))
          Kinv).mulVec (fun m ↦ f (zCenter m)) ℓ * RKHS.kerFun H (zCenter ℓ) 1 z := by
  rw [RKHS.nodalSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  have hKinvL : Kinv * kernelMatrix k zCenter = 1 := mul_eq_one_comm.mp hKinv
  have heval_sum : ∀ w : DiscretizedSpace M n,
      (∑ j : Fin p, c j • RKHS.kerFun H (zCenter j) 1) w =
        ∑ j : Fin p, k (zCenter j) w * c j := fun w ↦ by
    rw [← RKHS.eval_apply w, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, RKHS.eval_apply, RKHS.kerFun_apply, hk, hkSym, smul_eq_mul, mul_comm]
  have hfX : (fun m : Fin p ↦ (∑ j : Fin p, c j • RKHS.kerFun H (zCenter j) 1) (zCenter m)) =
      (kernelMatrix k zCenter).mulVec c := by
    ext m; rw [heval_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [kernelMatrix_apply]
  have hc_eq : Kinv.mulVec
      (fun m : Fin p ↦ (∑ j : Fin p, c j • RKHS.kerFun H (zCenter j) 1) (zCenter m)) = c := by
    rw [hfX, Matrix.mulVec_mulVec, hKinvL, Matrix.one_mulVec]
  have hKf : (fun r : Fin p ↦ inducedKoopmanOp τd M n hτ hM F
        (fun w ↦ (∑ j : Fin p, c j • RKHS.kerFun H (zCenter j) 1) w) (zCenter r)) =
      (crossKernelMatrix k zCenter
        (fun r ↦ inducedFlow τd M n hτ hM F (zCenter r))).mulVec c := by
    ext r; rw [inducedKoopmanOp_apply, heval_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [crossKernelMatrix_apply]
  rw [nodalProjectionElem_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [RKHS.kerFun_apply]; congr 1
  rw [exactOperatorMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hc_eq, ← hKf]
end NodalProjection

section NodalKoopmanVec
variable (τd : ℝ) (M n : ℕ) {p : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
  (F : HistorySpace τd n → HistorySpace τd n) (zCenter : Fin p → DiscretizedSpace M n)
  (Kinv : Matrix (Fin p) (Fin p) ℝ)

/-- Vector of kernel interpolants
$\mathcal{I}_{\mathds{X}} \tilde{\mathcal{K}} \boldsymbol{\Psi}(z)$
(Section III-A, Eq. (14), `main.tex:949–958`). -/
noncomputable def nodalProjectedKoopmanVec (Ψ : Fin p → H) (z : DiscretizedSpace M n) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun ℓ : Fin p ↦
    nodalProjectionElem H zCenter Kinv
      (inducedKoopmanOp τd M n hτ hM F (fun w ↦ Ψ ℓ w)) z
@[simp, grind =]
theorem nodalProjectedKoopmanVec_apply (Ψ : Fin p → H) (z : DiscretizedSpace M n) (ℓ : Fin p) :
    nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z ℓ =
      nodalProjectionElem H zCenter Kinv
        (inducedKoopmanOp τd M n hτ hM F (fun w ↦ Ψ ℓ w)) z := by rfl

/-- On the canonical kernel basis $\Psi_\ell = \varphi_{z_\ell}$,
$\mathcal{I}_{\mathds{X}} \tilde{\mathcal{K}} \boldsymbol{\Psi}(z) =
\mathbf{A}^\star \boldsymbol{\Psi}(z)$ (Appendix V-B, `main.tex:1425`). -/
theorem nodalProjection_inducedKoopman_eq_exactSurrogateMatrix_mulVec (hKsymm : Kinv.IsSymm)
    (z : DiscretizedSpace M n) :
    let k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ := fun x y ↦ RKHS.kernel H y x 1
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z =
      WithLp.toLp 2
        ((exactSurrogateMatrix k zCenter (fun r ↦ inducedFlow τd M n hτ hM F (zCenter r))
            Kinv).mulVec (fun m ↦ Ψ m z)) := by
  intro k Ψ; ext ℓ
  rw [nodalProjectedKoopmanVec_apply, nodalProjectionElem_apply]
  simp only [exactSurrogateMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, crossKernelMatrix_apply]
  have hval : ∀ r : Fin p, inducedKoopmanOp τd M n hτ hM F (fun w ↦ Ψ ℓ w) (zCenter r) =
      k (zCenter ℓ) (inducedFlow τd M n hτ hM F (zCenter r)) := fun r ↦ by
    simp [inducedKoopmanOp, Ψ, k, RKHS.kerFun_apply]
  simp_rw [hval]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show Ψ m z = RKHS.kernel H z (zCenter m) 1 by simp [Ψ, RKHS.kerFun_apply]]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hK : Kinv m r = Kinv r m := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hKsymm r) m
  rw [hK, mul_comm]

/-- Compatibility of `exactOperatorMatrix` ($\tilde{K}$) and `exactSurrogateMatrix`
($\mathbf{A}^\star$) on the canonical kernel basis $\Psi_\ell = \varphi_{z_\ell}$:
$\tilde{K} K_{\mathds{X}} = (\mathbf{A}^\star)^\top$ and each component of
$\mathcal{I}_{\mathds{X}} \tilde{\mathcal{K}} \boldsymbol{\Psi}(z)$ is represented by $\tilde{K}$
(Section III-A, Eq. (14), `main.tex:949–959`). -/
theorem nodalProjectedKoopmanVec_eq_exactOperatorMatrix
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) (hkSym : ∀ x y, k x y = k y x)
    (hKsymm : Kinv.IsSymm) (hKinv : kernelMatrix k zCenter * Kinv = 1)
    (z : DiscretizedSpace M n) (ℓ : Fin p) :
    let yExact := fun r ↦ inducedFlow τd M n hτ hM F (zCenter r)
    let Ψ : Fin p → H := fun j ↦ RKHS.kerFun H (zCenter j) 1
    exactOperatorMatrix k zCenter yExact Kinv * kernelMatrix k zCenter =
        (exactSurrogateMatrix k zCenter yExact Kinv).transpose ∧
      nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z ℓ =
        ∑ m : Fin p,
          (exactOperatorMatrix k zCenter yExact Kinv).mulVec (fun r ↦ Ψ ℓ (zCenter r)) m *
            Ψ m z := by
  intro yExact Ψ
  have hKinvL : Kinv * kernelMatrix k zCenter = 1 := mul_eq_one_comm.mp hKinv
  refine ⟨?_, ?_⟩
  · rw [exactOperatorMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc, hKinvL, Matrix.mul_one,
      exactSurrogateMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, hKsymm.eq]
  · rw [nodalProjectedKoopmanVec_apply]
    exact nodalProjectionElem_inducedKoopman_eq_exactOperatorMatrix_of_mem_nodalSubspace H hτ hM
      hk hkSym F zCenter Kinv hKinv (RKHS.kerFun_mem_nodalSubspace zCenter ℓ) z
end NodalKoopmanVec

/-! ### 6. Kernel-Interpolant and Induced-Koopman Lipschitz Bounds for Theorem 1 -/

section Theorem1Support

/-- Under Assumption 2, $\tilde{F} = \mathcal{Q} \circ F \circ \mathcal{R}$ is Lipschitz on
$\mathcal{Z}$ with respect to $\|\cdot\|_{b,\infty}$ with constant $L_F$
(Appendix V-B, `main.tex:1391`). -/
theorem blockSupNorm_inducedFlow_sub_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z₁ z₂ : DiscretizedSpace M n} (hz₁ : z₁ ∈ discretizedDomain τd M n γ Lθ)
    (hz₂ : z₂ ∈ discretizedDomain τd M n γ Lθ) :
    blockSupNorm (inducedFlow τd M n hτ hM F z₁ - inducedFlow τd M n hτ hM F z₂) ≤
      LF * blockSupNorm (z₁ - z₂) := by
  simp only [inducedFlow_apply, ← map_sub]
  have hR₁ := reconstructionCLM_mem_operationalDomain hτ hM hz₁
  have hR₂ := reconstructionCLM_mem_operationalDomain hτ hM hz₂
  calc blockSupNorm (samplingCLM τd M n hτ hM
        (F (reconstructionCLM τd M n hτ hM z₁) - F (reconstructionCLM τd M n hτ hM z₂)))
      ≤ ‖F (reconstructionCLM τd M n hτ hM z₁) - F (reconstructionCLM τd M n hτ hM z₂)‖ :=
        blockSupNorm_samplingCLM_le τd M n hτ hM _
    _ ≤ LF * ‖reconstructionCLM τd M n hτ hM z₁ - reconstructionCLM τd M n hτ hM z₂‖ :=
        hF.lipschitzOn _ hR₁ _ hR₂
    _ ≤ LF * blockSupNorm (z₁ - z₂) :=
        mul_le_mul_of_nonneg_left (norm_reconstructionCLM_sub_le hτ hM z₁ z₂) hF.LF_pos.le

/-- For any $f \in \mathcal{H}$, $\tilde{\mathcal{K}} f = f \circ \tilde{F}$ satisfies
$|\tilde{\mathcal{K}} f(z_1) - \tilde{\mathcal{K}} f(z_2)| \le
C_1\,L_F\,\|f\|_{\mathcal{H}}\,\|z_1 - z_2\|_{b,\infty}$ on $\mathcal{Z}$
(Appendix V-B, `main.tex:1391`). -/
theorem abs_inducedKoopmanOp_rkhs_sub_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) (f : H)
    {z₁ z₂ : DiscretizedSpace M n} (hz₁ : z₁ ∈ discretizedDomain τd M n γ Lθ)
    (hz₂ : z₂ ∈ discretizedDomain τd M n γ Lθ) :
    |inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w) z₁ -
        inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w) z₂| ≤
      C₁ * LF * ‖f‖ * blockSupNorm (z₁ - z₂) := by
  rw [inducedKoopmanOp_apply, inducedKoopmanOp_apply]
  have hFz₁ := inducedFlow_mem_discretizedDomain hτ hM hF.mapsTo hz₁
  have hFz₂ := inducedFlow_mem_discretizedDomain hτ hM hF.mapsTo hz₂
  calc |f (inducedFlow τd M n hτ hM F z₁) - f (inducedFlow τd M n hτ hM F z₂)|
      ≤ C₁ * ‖f‖ * blockSupNorm (inducedFlow τd M n hτ hM F z₁ - inducedFlow τd M n hτ hM F z₂) :=
        abs_rkhs_sub_le_C₁_mul_norm_mul_blockSupNorm hK f hFz₁ hFz₂
    _ ≤ C₁ * ‖f‖ * (LF * blockSupNorm (z₁ - z₂)) :=
        mul_le_mul_of_nonneg_left (blockSupNorm_inducedFlow_sub_le hτ hM hF hz₁ hz₂)
          (mul_nonneg hK.C₁_pos.le (norm_nonneg f))
    _ = C₁ * LF * ‖f‖ * blockSupNorm (z₁ - z₂) := by ring

/-- Lipschitz seminorm bound $\mathrm{Lip}_{\mathcal{Z}}(\tilde{\mathcal{K}} f) \le
C_1\,L_F\,\|f\|_{\mathcal{H}}$ for $f \in \mathcal{H}$ (Appendix V-B, `main.tex:1391`). -/
theorem lipSeminormOnZ_inducedKoopmanOp_rkhs_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) (f : H) :
    lipSeminormOnZ τd M n γ Lθ (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) ≤
      C₁ * LF * ‖f‖ :=
  lipSeminormOnZ_le_of_bound
    (mul_nonneg (mul_nonneg hK.C₁_pos.le hF.LF_pos.le) (norm_nonneg f))
    fun _ hz₁ _ hz₂ ↦ abs_inducedKoopmanOp_rkhs_sub_le hτ hM hK hF f hz₁ hz₂

/-- Lipschitz estimate for the RKHS kernel interpolant `nodalProjectionElem` on $\mathcal{Z}$:
$|\mathcal{I}_{\mathds{X}} g(z_1) - \mathcal{I}_{\mathds{X}} g(z_2)| \le
C_1\,\sqrt{p}\,B_g\,\|K_{\mathds{X}}^{-1}\|\,\|\boldsymbol{\Psi}\|_{\mathcal{H}}\,
\|z_1 - z_2\|_{b,\infty}$ whenever $|g(z_m)| \le B_g$ for all $m \in [1:p]$
(Appendix V-B, `main.tex:1392–1400`). -/
theorem abs_nodalProjectionElem_sub_le {τd : ℝ} {M n p : ℕ} {γ Lθ C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {zCenter : Fin p → DiscretizedSpace M n} (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (_hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (g : DiscretizedSpace M n → ℝ) {Bg : ℝ} (hBg : 0 ≤ Bg)
    (hg : ∀ ℓ : Fin p, |g (zCenter ℓ)| ≤ Bg)
    {z₁ z₂ : DiscretizedSpace M n} (hz₁ : z₁ ∈ discretizedDomain τd M n γ Lθ)
    (hz₂ : z₂ ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    |nodalProjectionElem H zCenter Kinv g z₁ - nodalProjectionElem H zCenter Kinv g z₂| ≤
      C₁ * (Real.sqrt p * Bg * ‖Kinv‖) * liftedFeatureRkhsNorm Ψ *
        blockSupNorm (z₁ - z₂) := by
  intro Ψ
  let gVec : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun m : Fin p ↦ g (zCenter m)
  let α : Fin p → ℝ := Kinv.mulVec fun m ↦ g (zCenter m)
  let αVec : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 α
  have hgVec : ‖gVec‖ ≤ Real.sqrt p * Bg := by
    refine (sq_le_sq₀ (norm_nonneg gVec) (mul_nonneg (Real.sqrt_nonneg p) hBg)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    calc ∑ m : Fin p, ‖gVec m‖ ^ 2
        = ∑ m : Fin p, |g (zCenter m)| ^ 2 := by simp [gVec, Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin p, Bg ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hg m) 2
      _ = (p : ℝ) * Bg ^ 2 := by simp
  have hα_op : ‖αVec‖ ≤ ‖Kinv‖ * ‖gVec‖ := Matrix.l2_opNorm_mulVec Kinv gVec
  have hα_bound : ‖αVec‖ ≤ Real.sqrt p * Bg * ‖Kinv‖ :=
    hα_op.trans <| (mul_le_mul_of_nonneg_left hgVec (norm_nonneg Kinv)).trans_eq (mul_comm _ _)
  have hsub : nodalProjectionElem H zCenter Kinv g z₁ - nodalProjectionElem H zCenter Kinv g z₂ =
      ∑ m : Fin p, α m * (Ψ m z₁ - Ψ m z₂) := by
    rw [nodalProjectionElem_apply, nodalProjectionElem_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [α, Ψ, RKHS.kerFun_apply, mul_sub]
  have hcs : ∑ m : Fin p, |α m| * ‖Ψ m‖ ≤ ‖αVec‖ * liftedFeatureRkhsNorm Ψ := by
    refine (sq_le_sq₀
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg αVec) (liftedFeatureRkhsNorm_nonneg Ψ))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, liftedFeatureRkhsNorm_sq]
    calc (∑ m : Fin p, |α m| * ‖Ψ m‖) ^ 2
        ≤ (∑ m : Fin p, |α m| ^ 2) * (∑ m : Fin p, ‖Ψ m‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ |α m|) (fun m ↦ ‖Ψ m‖)
      _ = (∑ m : Fin p, ‖αVec m‖ ^ 2) * (∑ m : Fin p, ‖Ψ m‖ ^ 2) := by
          simp [αVec, Real.norm_eq_abs]
  have hker : ∀ m : Fin p, |Ψ m z₁ - Ψ m z₂| ≤ C₁ * ‖Ψ m‖ * blockSupNorm (z₁ - z₂) := fun m ↦
    (abs_rkhs_sub_apply_le_norm_mul_kerFun_sub (Ψ m) z₁ z₂).trans <|
      (mul_le_mul_of_nonneg_left (hK.kerFun_sub_norm_le z₁ hz₁ z₂ hz₂)
        (norm_nonneg (Ψ m))).trans_eq (by ring)
  calc |nodalProjectionElem H zCenter Kinv g z₁ - nodalProjectionElem H zCenter Kinv g z₂|
      = |∑ m : Fin p, α m * (Ψ m z₁ - Ψ m z₂)| := by rw [hsub]
    _ ≤ ∑ m : Fin p, |α m * (Ψ m z₁ - Ψ m z₂)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin p, |α m| * |Ψ m z₁ - Ψ m z₂| := by simp [abs_mul]
    _ ≤ ∑ m : Fin p, |α m| * (C₁ * ‖Ψ m‖ * blockSupNorm (z₁ - z₂)) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hker m) (abs_nonneg _)
    _ = (C₁ * blockSupNorm (z₁ - z₂)) * ∑ m : Fin p, |α m| * ‖Ψ m‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (C₁ * blockSupNorm (z₁ - z₂)) * (‖αVec‖ * liftedFeatureRkhsNorm Ψ) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg hK.C₁_pos.le (blockSupNorm_nonneg _))
    _ ≤ (C₁ * blockSupNorm (z₁ - z₂)) *
          ((Real.sqrt p * Bg * ‖Kinv‖) * liftedFeatureRkhsNorm Ψ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hα_bound (liftedFeatureRkhsNorm_nonneg Ψ))
          (mul_nonneg hK.C₁_pos.le (blockSupNorm_nonneg _))
    _ = C₁ * (Real.sqrt p * Bg * ‖Kinv‖) * liftedFeatureRkhsNorm Ψ * blockSupNorm (z₁ - z₂) := by
        ring

/-- Lipschitz seminorm bound
$\mathrm{Lip}_{\mathcal{Z}}(\mathcal{I}_{\mathds{X}} g) \le
C_1\,\sqrt{p}\,B_g\,\|K_{\mathds{X}}^{-1}\|\,\|\boldsymbol{\Psi}\|_{\mathcal{H}}$
(Appendix V-B, `main.tex:1397–1400`). -/
theorem lipSeminormOnZ_nodalProjectionElem_le {τd : ℝ} {M n p : ℕ} {γ Lθ C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {zCenter : Fin p → DiscretizedSpace M n} (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (g : DiscretizedSpace M n → ℝ) {Bg : ℝ} (hBg : 0 ≤ Bg)
    (hg : ∀ ℓ : Fin p, |g (zCenter ℓ)| ≤ Bg) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    lipSeminormOnZ τd M n γ Lθ (fun z ↦ nodalProjectionElem H zCenter Kinv g z) ≤
      C₁ * (Real.sqrt p * Bg * ‖Kinv‖) * liftedFeatureRkhsNorm Ψ :=
  lipSeminormOnZ_le_of_bound
    (mul_nonneg
      (mul_nonneg hK.C₁_pos.le
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg p) hBg) (norm_nonneg Kinv)))
      (liftedFeatureRkhsNorm_nonneg _))
    fun _ hz₁ _ hz₂ ↦ abs_nodalProjectionElem_sub_le hK Kinv hzCenter g hBg hg hz₁ hz₂

/-- Specialization of `abs_nodalProjectionElem_sub_le` to $g = \tilde{\mathcal{K}} f$ for
$f \in \mathcal{H}$ with $B_g = C_0\,\|f\|_{\mathcal{H}}$ (Appendix V-B, `main.tex:1396–1400`). -/
theorem abs_nodalProjectionElem_inducedKoopman_sub_le {τd : ℝ} {M n p : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ) (f : H)
    {z₁ z₂ : DiscretizedSpace M n} (hz₁ : z₁ ∈ discretizedDomain τd M n γ Lθ)
    (hz₂ : z₂ ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    |nodalProjectionElem H zCenter Kinv (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) z₁ -
        nodalProjectionElem H zCenter Kinv (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) z₂| ≤
      C₁ * (Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) * ‖f‖ *
        blockSupNorm (z₁ - z₂) := by
  intro Ψ
  have hg : ∀ ℓ : Fin p,
      |inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w) (zCenter ℓ)| ≤ C₀ * ‖f‖ := fun ℓ ↦ by
    rw [inducedKoopmanOp_apply]
    exact abs_rkhs_apply_le_C₀_mul_norm hK f
      (inducedFlow_mem_discretizedDomain hτ hM hF.mapsTo (hzCenter ℓ))
  calc |nodalProjectionElem H zCenter Kinv (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) z₁ -
          nodalProjectionElem H zCenter Kinv (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) z₂|
      ≤ C₁ * (Real.sqrt p * (C₀ * ‖f‖) * ‖Kinv‖) * liftedFeatureRkhsNorm Ψ *
          blockSupNorm (z₁ - z₂) :=
        abs_nodalProjectionElem_sub_le hK Kinv hzCenter
          (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w))
          (mul_nonneg hK.C₀_pos.le (norm_nonneg f)) hg hz₁ hz₂
    _ = C₁ * (Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) * ‖f‖ *
          blockSupNorm (z₁ - z₂) := by ring

/-- Pointwise kernel interpolation error in terms of $\mathrm{dist}(z, \mathds{X})$:
$|\tilde{\mathcal{K}} f(z) - (\mathcal{I}_{\mathds{X}} \tilde{\mathcal{K}} f)(z)| \le
B_{\mathds{X}}\,\|f\|_{\mathcal{H}}\,\mathrm{dist}(z, \mathds{X})$ with
$B_{\mathds{X}} = C_1(L_F +
\sqrt{p}\,C_0\,\|K_{\mathds{X}}^{-1}\|\,\|\boldsymbol{\Psi}\|_{\mathcal{H}})$
(Appendix V-B, `main.tex:1401–1409`). -/
theorem abs_inducedKoopmanOp_sub_nodalProjectionElem_le_infDist {τd : ℝ} {M n p : ℕ}
    [NeZero p] (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    (f : H) {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    |inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w) z -
        nodalProjectionElem H zCenter Kinv (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) z| ≤
      C₁ * (LF + Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) * ‖f‖ *
        Metric.infDist z (centerSet zCenter) := by
  intro Ψ
  let g := inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)
  let K : ℝ := C₁ * (LF + Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) * ‖f‖
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ C₁ := hK.C₁_pos.le
    have h2 : 0 ≤ LF := hF.LF_pos.le
    have h3 : 0 ≤ C₀ := hK.C₀_pos.le
    have h4 : 0 ≤ liftedFeatureRkhsNorm Ψ := liftedFeatureRkhsNorm_nonneg Ψ
    positivity
  have hpt : ∀ m : Fin p, |g z - nodalProjectionElem H zCenter Kinv g z| ≤ K * dist z (zCenter m) :=
    fun m ↦ by
      have hinterp : nodalProjectionElem H zCenter Kinv g (zCenter m) = g (zCenter m) :=
        nodalProjectionElem_interpolates H zCenter Kinv hKinv g m
      have h1 := abs_inducedKoopmanOp_rkhs_sub_le hτ hM hK hF f hz (hzCenter m)
      have h2 := abs_nodalProjectionElem_inducedKoopman_sub_le hτ hM hK hF Kinv hzCenter f hz
        (hzCenter m)
      calc |g z - nodalProjectionElem H zCenter Kinv g z|
          = |(g z - g (zCenter m)) -
              (nodalProjectionElem H zCenter Kinv g z -
                nodalProjectionElem H zCenter Kinv g (zCenter m))| := by
            rw [hinterp, sub_sub_sub_cancel_right]
        _ ≤ |g z - g (zCenter m)| +
              |nodalProjectionElem H zCenter Kinv g z -
                nodalProjectionElem H zCenter Kinv g (zCenter m)| := abs_sub _ _
        _ ≤ C₁ * LF * ‖f‖ * blockSupNorm (z - zCenter m) +
              C₁ * (Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) * ‖f‖ *
                blockSupNorm (z - zCenter m) := add_le_add h1 h2
        _ = K * blockSupNorm (z - zCenter m) := by dsimp only [K]; ring
        _ ≤ K * ‖z - zCenter m‖ := mul_le_mul_of_nonneg_left (blockSupNorm_le_norm _) hK0
        _ = K * dist z (zCenter m) := by rw [dist_eq_norm]
  change |g z - nodalProjectionElem H zCenter Kinv g z| ≤ K * Metric.infDist z (centerSet zCenter)
  rcases hK0.eq_or_lt with hKzero | hKpos
  · have hm0 := hpt 0
    rw [← hKzero, zero_mul] at hm0 ⊢
    exact hm0
  · rw [← div_le_iff₀' hKpos, Metric.le_infDist]
    · intro w hw
      rw [centerSet_def] at hw
      obtain ⟨m, rfl⟩ := hw
      exact (div_le_iff₀' hKpos).mpr (hpt m)
    · rw [centerSet_def]
      exact Set.range_nonempty zCenter

/-- Pointwise kernel interpolation error in terms of fill distance $h_{\mathds{X}}$
(Appendix V-B, `main.tex:1401–1410`). -/
theorem abs_inducedKoopmanOp_sub_nodalProjectionElem_le_fillDistance {τd : ℝ} {M n p : ℕ}
    [NeZero p] (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    (f : H) {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    |inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w) z -
        nodalProjectionElem H zCenter Kinv (inducedKoopmanOp τd M n hτ hM F (fun w ↦ f w)) z| ≤
      C₁ * (LF + Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) * ‖f‖ *
        centerFillDistance τd M n p γ Lθ zCenter := by
  intro Ψ
  have : NeZero M := ⟨by omega⟩
  have hB0 : 0 ≤ C₁ * (LF + Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) * ‖f‖ := by
    have h1 : 0 ≤ C₁ := hK.C₁_pos.le
    have h2 : 0 ≤ LF := hF.LF_pos.le
    have h3 : 0 ≤ C₀ := hK.C₀_pos.le
    have h4 : 0 ≤ liftedFeatureRkhsNorm Ψ := liftedFeatureRkhsNorm_nonneg Ψ
    positivity
  exact (abs_inducedKoopmanOp_sub_nodalProjectionElem_le_infDist hτ hM hK hF Kinv hzCenter hKinv
    f hz).trans (mul_le_mul_of_nonneg_left (infDist_le_centerFillDistance zCenter hz) hB0)

/-- **Eq. (`\label{eq:ri}`, `main.tex:1406–1410`)**: Vector fill-distance interpolation error bound
$\|\tilde{\mathcal{K}}\boldsymbol{\Psi}(z) -
\mathcal{I}_{\mathds{X}}\tilde{\mathcal{K}}\boldsymbol{\Psi}(z)\| \le
B_{\mathds{X}}\,\|\boldsymbol{\Psi}\|_{\mathcal{H}}\,h_{\mathds{X}}$ on the canonical basis
$\Psi_\ell = \varphi_{z_\ell}$. -/
theorem norm_inducedKoopman_sub_nodalProjectedKoopmanVec_le_fillDistance {τd : ℝ} {M n p : ℕ}
    [NeZero p] (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let BX : ℝ := C₁ * (LF + Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ)
    ‖liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (inducedFlow τd M n hτ hM F z) -
        nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z‖ ≤
      BX * liftedFeatureRkhsNorm Ψ * centerFillDistance τd M n p γ Lθ zCenter := by
  intro Ψ BX
  have hBX0 : 0 ≤ BX := by
    have h1 : 0 ≤ C₁ := hK.C₁_pos.le
    have h2 : 0 ≤ LF := hF.LF_pos.le
    have h3 : 0 ≤ C₀ := hK.C₀_pos.le
    have h4 : 0 ≤ liftedFeatureRkhsNorm Ψ := liftedFeatureRkhsNorm_nonneg Ψ
    dsimp only [BX]; positivity
  have hhX0 : 0 ≤ centerFillDistance τd M n p γ Lθ zCenter :=
    centerFillDistance_nonneg τd M n p γ Lθ zCenter
  have hcomp : ∀ ℓ : Fin p,
      |(liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (inducedFlow τd M n hτ hM F z) -
          nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z) ℓ| ≤
        (BX * centerFillDistance τd M n p γ Lθ zCenter) * ‖Ψ ℓ‖ := fun ℓ ↦ by
    have hℓ := abs_inducedKoopmanOp_sub_nodalProjectionElem_le_fillDistance hτ hM hK hF Kinv
      hzCenter hKinv (Ψ ℓ) hz
    simpa only [PiLp.sub_apply, liftedFeatureVec_apply, nodalProjectedKoopmanVec_apply,
      inducedKoopmanOp_apply, BX, mul_assoc, mul_comm (centerFillDistance _ _ _ _ _ _ _),
      mul_left_comm] using hℓ
  calc ‖liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (inducedFlow τd M n hτ hM F z) -
          nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z‖
      ≤ (BX * centerFillDistance τd M n p γ Lθ zCenter) * liftedFeatureRkhsNorm Ψ :=
        norm_vec_le_mul_liftedFeatureRkhsNorm Ψ (mul_nonneg hBX0 hhX0) hcomp
    _ = BX * liftedFeatureRkhsNorm Ψ * centerFillDistance τd M n p γ Lθ zCenter := by ring
end Theorem1Support

end Papers.arxiv_2604_03086
