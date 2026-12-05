module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.Parameters
public import Papers.arxiv_2601_23035.ViscosityCurve

/-!
# TRIGA Algorithm, Phase-Space Representation, and Energy Estimates

Formalization of the Tikhonov Regularized Inertial Gradient Algorithm (`TRIGA`,
`\eqref{algo:triga}`), its discrete phase-space representation (`\eqref{phase-space}`),
the Lyapunov energy functional (`\eqref{def:energy-function-grad-algo}`) and auxiliary coefficient
sequences, and the elementary energy estimates from
Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`),
in an arbitrary real Hilbert space `H`.

## Main declarations

* **Algorithm (`\eqref{algo:triga}`) and phase-space identities (`\eqref{phase-space}`)**:
  `Papers.arxiv_2601_23035.trigaPair`, `Papers.arxiv_2601_23035.trigaIter`,
  `Papers.arxiv_2601_23035.trigaAuxIter`, `Papers.arxiv_2601_23035.IsTrigaSeq`,
  `Papers.arxiv_2601_23035.isTrigaSeq_def`, `Papers.arxiv_2601_23035.isTrigaSeq_iff`,
  `Papers.arxiv_2601_23035.isTrigaSeq_trigaIter`,
  `Papers.arxiv_2601_23035.IsTrigaSeq.y_eq`,
  `Papers.arxiv_2601_23035.IsTrigaSeq.x_succ_eq`,
  `Papers.arxiv_2601_23035.IsTrigaSeq.eq_trigaIter`,
  `Papers.arxiv_2601_23035.IsTrigaSeq.y_sub_x_eq_prev`,
  `Papers.arxiv_2601_23035.IsTrigaSeq.y_sub_x_eq_succ`,
  `Papers.arxiv_2601_23035.IsTrigaSeq.phase_diff`,
  `Papers.arxiv_2601_23035.IsTrigaSeq.prev_diff_eq`.
* **Lyapunov parameters and energy (`\eqref{def:energy-function-grad-algo}`)**:
  `Papers.arxiv_2601_23035.trigaAlpha`, `Papers.arxiv_2601_23035.trigaBeta`,
  `Papers.arxiv_2601_23035.trigaTau`, `Papers.arxiv_2601_23035.trigaMu`,
  `Papers.arxiv_2601_23035.trigaTheta`, `Papers.arxiv_2601_23035.trigaGamma`,
  `Papers.arxiv_2601_23035.trigaEnergyPot`, `Papers.arxiv_2601_23035.trigaEnergyMix`,
  `Papers.arxiv_2601_23035.trigaEnergyKin`, `Papers.arxiv_2601_23035.trigaEnergy`,
  `Papers.arxiv_2601_23035.trigaStdEnergy`, plus their `_def`, positivity, and monotonicity API.
* **Energy bounds and strong convergence**:
  `Papers.arxiv_2601_23035.trigaEnergy_suboptimality_le`,
  `Papers.arxiv_2601_23035.trigaEnergy_viscosity_dist_sq_le`,
  `Papers.arxiv_2601_23035.trigaEnergy_velocity_sq_le`,
  `Papers.arxiv_2601_23035.tendsto_minNormMinimizer_of_tendsto_trigaEnergy_div`,
  and standard-parameter versions `trigaStdEnergy_suboptimality_le`,
  `trigaStdEnergy_viscosity_dist_sq_le`, `trigaStdEnergy_velocity_sq_le`,
  `tendsto_minNormMinimizer_of_tendsto_trigaStdEnergy_div`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
* `\eqref{algo:triga}` (lines 346–361): `trigaPair`, `trigaIter`, `trigaAuxIter`, `IsTrigaSeq`,
  `isTrigaSeq_trigaIter`.
* `\eqref{phase-space}` (lines 470–480): `IsTrigaSeq.y_sub_x_eq_prev`,
  `IsTrigaSeq.y_sub_x_eq_succ`, `IsTrigaSeq.phase_diff`, `IsTrigaSeq.prev_diff_eq`.
* `\eqref{def:energy-function-grad-algo}` (lines 399–408) and
  definitions (lines 487–492, 588, 663–666): `trigaAlpha`, `trigaBeta`, `trigaTau`, `trigaMu`,
  `trigaTheta`, `trigaGamma`, `trigaEnergyPot`, `trigaEnergyMix`, `trigaEnergyKin`,
  `trigaEnergy`, `trigaStdEnergy`.
*  (lines 412–455): `trigaEnergy_suboptimality_le`,
  `trigaEnergy_viscosity_dist_sq_le`, `trigaEnergy_velocity_sq_le`,
  `tendsto_minNormMinimizer_of_tendsto_trigaEnergy_div`.

## Formalization Notes

None in this module; the threshold hypotheses `1 - δ √(s ε_k) > 0` and `1 - s ε_k > 0` needed
for positivity of `trigaAlpha` and `trigaBeta` in the energy estimates are recorded explicitly
(see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators

/-! ### Algorithm TRIGA and phase-space identities -/

section Algorithm

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Auxiliary state-pair recurrence `(x k, x (k + 1))` generating the `TRIGA` iterates from
initial points `x₀, x₁ : H`. -/
def trigaPair (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) : ℕ → H × H
  | 0 => (x₀, x₁)
  | k + 1 =>
    let p := trigaPair g ε δ s x₀ x₁ k
    let y := p.2 + (1 - δ * Real.sqrt (s * ε (k + 1))) • (p.2 - p.1)
    (p.2, y - s • tikhonovGrad g (ε (k + 1)) y)

/-- Explicit iterate sequence `(x_k)` produced by `TRIGA` from initial points `x₀, x₁ : H`. -/
def trigaIter (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  (trigaPair g ε δ s x₀ x₁ k).1

/-- Definitional formula for `trigaIter`. -/
theorem trigaIter_def (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) (k : ℕ) :
    trigaIter g ε δ s x₀ x₁ k = (trigaPair g ε δ s x₀ x₁ k).1 := by rfl

/-- Initial value `trigaIter ... 0 = x₀`. -/
@[simp, grind =]
theorem trigaIter_zero (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) :
    trigaIter g ε δ s x₀ x₁ 0 = x₀ := by rfl

/-- Second initial value `trigaIter ... 1 = x₁`. -/
@[simp, grind =]
theorem trigaIter_one (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) :
    trigaIter g ε δ s x₀ x₁ 1 = x₁ := by rfl

/-- Auxiliary extrapolated iterate sequence `(y_k)` of `TRIGA` for `k ≥ 1`. -/
def trigaAuxIter (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  trigaIter g ε δ s x₀ x₁ k +
    (1 - δ * Real.sqrt (s * ε k)) •
      (trigaIter g ε δ s x₀ x₁ k - trigaIter g ε δ s x₀ x₁ (k - 1))

/-- Definitional formula for `trigaAuxIter`. -/
theorem trigaAuxIter_def (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) (k : ℕ) :
    trigaAuxIter g ε δ s x₀ x₁ k =
      trigaIter g ε δ s x₀ x₁ k +
        (1 - δ * Real.sqrt (s * ε k)) •
          (trigaIter g ε δ s x₀ x₁ k - trigaIter g ε δ s x₀ x₁ (k - 1)) := by rfl

private lemma trigaPair_fst_succ (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) (k : ℕ) :
    (trigaPair g ε δ s x₀ x₁ (k + 1)).1 = (trigaPair g ε δ s x₀ x₁ k).2 := by rfl

private lemma trigaPair_snd_succ (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) (k : ℕ) :
    (trigaPair g ε δ s x₀ x₁ (k + 1)).2 =
      let y := (trigaPair g ε δ s x₀ x₁ k).2 +
        (1 - δ * Real.sqrt (s * ε (k + 1))) •
          ((trigaPair g ε δ s x₀ x₁ k).2 - (trigaPair g ε δ s x₀ x₁ k).1)
      y - s • tikhonovGrad g (ε (k + 1)) y := by rfl

/-- Predicate expressing that `(x, y)` is a trajectory generated by Algorithm `TRIGA` with
gradient `g`, Tikhonov schedule `ε`, damping `δ`, and step size `s`. -/
def IsTrigaSeq (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x y : ℕ → H) : Prop :=
  ∀ k ≥ 1,
    y k = x k + (1 - δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) ∧
    x (k + 1) = y k - s • tikhonovGrad g (ε k) (y k)

/-- Definitional equality for `IsTrigaSeq`. -/
theorem isTrigaSeq_def (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x y : ℕ → H) :
    IsTrigaSeq g ε δ s x y =
      (∀ k ≥ 1,
        y k = x k + (1 - δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) ∧
        x (k + 1) = y k - s • tikhonovGrad g (ε k) (y k)) := by rfl

/-- Characterization of `IsTrigaSeq`. -/
@[simp, grind =]
theorem isTrigaSeq_iff {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H} :
    IsTrigaSeq g ε δ s x y ↔
      ∀ k ≥ 1,
        y k = x k + (1 - δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) ∧
        x (k + 1) = y k - s • tikhonovGrad g (ε k) (y k) := by exact Iff.rfl

/-- The canonical recursive trajectory `(trigaIter, trigaAuxIter)` satisfies `IsTrigaSeq`. -/
theorem isTrigaSeq_trigaIter (g : H → H) (ε : ℕ → ℝ) (δ s : ℝ) (x₀ x₁ : H) :
    IsTrigaSeq g ε δ s (trigaIter g ε δ s x₀ x₁) (trigaAuxIter g ε δ s x₀ x₁) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  refine ⟨rfl, ?_⟩
  rw [Nat.succ_eq_add_one, trigaIter_def, trigaPair_fst_succ, trigaPair_snd_succ, trigaAuxIter_def,
    Nat.add_sub_cancel, trigaIter_def, trigaIter_def, trigaPair_fst_succ]

namespace IsTrigaSeq

/-- Extrapolation update `y k = x k + (1 - δ * √(s * ε k)) • (x k - x (k - 1))` for `k ≥ 1`. -/
theorem y_eq {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) {k : ℕ} (hk : 1 ≤ k) :
    y k = x k + (1 - δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) :=
  (h k hk).1

/-- Gradient step `x (k + 1) = y k - s • tikhonovGrad g (ε k) (y k)` for `k ≥ 1`. -/
theorem x_succ_eq {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = y k - s • tikhonovGrad g (ε k) (y k) :=
  (h k hk).2

/-- Uniqueness of the `TRIGA` iterate sequence given `x 0` and `x 1`. -/
theorem eq_trigaIter {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) (k : ℕ) :
    x k = trigaIter g ε δ s (x 0) (x 1) k := by
  have hpair : ∀ n : ℕ, (x n, x (n + 1)) = trigaPair g ε δ s (x 0) (x 1) n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      have hm1 : x m = (trigaPair g ε δ s (x 0) (x 1) m).1 := by
        simpa using congrArg Prod.fst ihm
      have hm2 : x (m + 1) = (trigaPair g ε δ s (x 0) (x 1) m).2 := by
        simpa using congrArg Prod.snd ihm
      have hy := h.y_eq (k := m + 1) (by omega)
      have hxs := h.x_succ_eq (k := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hy
      rw [trigaPair]
      apply Prod.ext
      · exact hm2
      · rw [hxs, hy, hm1, hm2]
  simpa [trigaIter] using congrArg Prod.fst (hpair k)

/-- Uniqueness of the auxiliary sequence `y k` for `k ≥ 1`. -/
theorem y_eq_trigaAuxIter {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) {k : ℕ} (hk : 1 ≤ k) :
    y k = trigaAuxIter g ε δ s (x 0) (x 1) k := by
  rw [h.y_eq hk, trigaAuxIter_def, h.eq_trigaIter k, h.eq_trigaIter (k - 1)]

/-- Phase-space identity: `y k - x k = (1 - δ * √(s * ε k)) • (x k - x (k - 1))`. -/
theorem y_sub_x_eq_prev {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) {k : ℕ} (hk : 1 ≤ k) :
    y k - x k = (1 - δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) := by
  rw [h.y_eq hk, add_sub_cancel_left]

/-- Phase-space identity: `y k - x k = (x (k + 1) - x k) + s • tikhonovGrad g (ε k) (y k)`. -/
theorem y_sub_x_eq_succ {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) {k : ℕ} (hk : 1 ≤ k) :
    y k - x k = (x (k + 1) - x k) + s • tikhonovGrad g (ε k) (y k) := by
  rw [h.x_succ_eq hk]
  abel

/-- Phase-space velocity identity:
`(x (k + 1) - x k) - (x k - x (k - 1)) = -(δ * √(s * ε k)) • (x k - x (k - 1)) - s • ∇φ_k(y_k)`. -/
theorem phase_diff {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) {k : ℕ} (hk : 1 ≤ k) :
    (x (k + 1) - x k) - (x k - x (k - 1)) =
      -(δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) - s • tikhonovGrad g (ε k) (y k) := by
  have heq : (x (k + 1) - x k) + s • tikhonovGrad g (ε k) (y k) =
      (x k - x (k - 1)) - (δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) := by
    have hcomb := (h.y_sub_x_eq_succ hk).symm.trans (h.y_sub_x_eq_prev hk)
    rwa [sub_smul, one_smul] at hcomb
  calc
    (x (k + 1) - x k) - (x k - x (k - 1))
        = ((x (k + 1) - x k) + s • tikhonovGrad g (ε k) (y k)) -
            (x k - x (k - 1)) - s • tikhonovGrad g (ε k) (y k) := by abel
    _ = ((x k - x (k - 1)) - (δ * Real.sqrt (s * ε k)) • (x k - x (k - 1))) -
            (x k - x (k - 1)) - s • tikhonovGrad g (ε k) (y k) := by rw [heq]
    _ = -(δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) -
            s • tikhonovGrad g (ε k) (y k) := by rw [neg_smul]; abel

/-- Backward velocity inversion from the phase-space identity when `1 - δ * √(s * ε k) ≠ 0`. -/
theorem prev_diff_eq {g : H → H} {ε : ℕ → ℝ} {δ s : ℝ} {x y : ℕ → H}
    (h : IsTrigaSeq g ε δ s x y) {k : ℕ} (hk : 1 ≤ k)
    (hne : 1 - δ * Real.sqrt (s * ε k) ≠ 0) :
    x k - x (k - 1) =
      (1 - δ * Real.sqrt (s * ε k))⁻¹ • ((x (k + 1) - x k) + s • tikhonovGrad g (ε k) (y k)) := by
  rw [← h.y_sub_x_eq_succ hk, h.y_sub_x_eq_prev hk, smul_smul, inv_mul_cancel₀ hne, one_smul]

end IsTrigaSeq

end Algorithm

/-! ### Lyapunov coefficient sequences and energy functional -/

section LyapunovParams

/-- Potential-energy weight `α_k = (1 + q) * s / ((1 - δ * √(s * ε_k)) * (1 - s * ε_k))`. -/
def trigaAlpha (s q δ : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 + q) * s / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))

/-- Definitional formula for `trigaAlpha`. -/
theorem trigaAlpha_def (s q δ : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    trigaAlpha s q δ ε k = (1 + q) * s / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) := by rfl

/-- Kinetic-energy weight `β_k = q * (1 - δ * √(s * ε_k))`. -/
def trigaBeta (s q δ : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  q * (1 - δ * Real.sqrt (s * ε k))

/-- Definitional formula for `trigaBeta`. -/
theorem trigaBeta_def (s q δ : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    trigaBeta s q δ ε k = q * (1 - δ * Real.sqrt (s * ε k)) := by rfl

/-- Mixed-energy weight `τ_k = lam * √(s * ε_k)`. -/
def trigaTau (s lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  lam * Real.sqrt (s * ε k)

/-- Definitional formula for `trigaTau`. -/
theorem trigaTau_def (s lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    trigaTau s lam ε k = lam * Real.sqrt (s * ε k) := by rfl

/-- Discrete Lyapunov decay rate `μ_k` indexed so `trigaMu s δ lam ε (k + 1)` equals
`(√(ε_k) - √(ε_{k+1})) / √(ε_{k+1}) + (δ / (1 - δ * √(s * ε_k)) - lam) * √(s * ε_k)`. -/
def trigaMu (s δ lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (ε (k - 1)) - Real.sqrt (ε k)) / Real.sqrt (ε k) +
    (δ / (1 - δ * Real.sqrt (s * ε (k - 1))) - lam) * Real.sqrt (s * ε (k - 1))

/-- Definitional formula for `trigaMu`. -/
theorem trigaMu_def (s δ lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    trigaMu s δ lam ε k =
      (Real.sqrt (ε (k - 1)) - Real.sqrt (ε k)) / Real.sqrt (ε k) +
        (δ / (1 - δ * Real.sqrt (s * ε (k - 1))) - lam) * Real.sqrt (s * ε (k - 1)) := by rfl

/-- Evaluation of `trigaMu` at `k + 1`. -/
@[simp, grind =]
theorem trigaMu_succ (s δ lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    trigaMu s δ lam ε (k + 1) =
      (Real.sqrt (ε k) - Real.sqrt (ε (k + 1))) / Real.sqrt (ε (k + 1)) +
        (δ / (1 - δ * Real.sqrt (s * ε k)) - lam) * Real.sqrt (s * ε k) := by
  simp [trigaMu]

/-- Shifted identity `1 + μ_{k+1} = √(ε_k / ε_{k+1}) + (δ / (1 - δ √(s ε_k)) - lam) √(s ε_k)`
for positive `ε (k + 1)` and nonnegative `ε k`. -/
theorem one_add_trigaMu_succ (s δ lam : ℝ) {ε : ℕ → ℝ} {k : ℕ}
    (hk : 0 ≤ ε k) (hk1 : 0 < ε (k + 1)) :
    1 + trigaMu s δ lam ε (k + 1) =
      Real.sqrt (ε k / ε (k + 1)) +
        (δ / (1 - δ * Real.sqrt (s * ε k)) - lam) * Real.sqrt (s * ε k) := by
  rw [trigaMu_succ, Real.sqrt_div hk]
  have hs1 : Real.sqrt (ε (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
  field_simp [hs1]
  ring

/-- Error-forcing coefficient `θ_k` in the discrete Lyapunov step inequality. -/
def trigaTheta (s a b q δ lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  (a + b) * lam * Real.sqrt (s * ε k) * ((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) -
    (1 + q) * s * (ε (k + 1) - ε k) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) *
      (1 + trigaMu s δ lam ε (k + 1))

/-- Definitional formula for `trigaTheta`. -/
theorem trigaTheta_def (s a b q δ lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    trigaTheta s a b q δ lam ε k =
      (a + b) * lam * Real.sqrt (s * ε k) * ((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) -
        (1 + q) * s * (ε (k + 1) - ε k) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) *
          (1 + trigaMu s δ lam ε (k + 1)) := by rfl

/-- Equivalent expression for `trigaTheta` in terms of `trigaTau` and `trigaAlpha`. -/
theorem trigaTheta_eq_tau_alpha (s a b q δ lam : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    trigaTheta s a b q δ lam ε k =
      (a + b) * trigaTau s lam ε k * ((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) -
        trigaAlpha s q δ ε k * (1 + trigaMu s δ lam ε (k + 1)) * (ε (k + 1) - ε k) := by
  rw [trigaTheta_def, trigaTau_def, trigaAlpha_def]
  ring

/-- Multiplicative integrating factor `γ_k = ∏ j ∈ Finset.Icc k₀ k, (1 + μ_j)`. -/
def trigaGamma (s δ lam : ℝ) (ε : ℕ → ℝ) (k₀ k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc k₀ k, (1 + trigaMu s δ lam ε j)

/-- Definitional formula for `trigaGamma`. -/
theorem trigaGamma_def (s δ lam : ℝ) (ε : ℕ → ℝ) (k₀ k : ℕ) :
    trigaGamma s δ lam ε k₀ k = ∏ j ∈ Finset.Icc k₀ k, (1 + trigaMu s δ lam ε j) := by rfl

/-- Base value `γ_{k₀} = 1 + μ_{k₀}`. -/
@[simp, grind =]
theorem trigaGamma_self (s δ lam : ℝ) (ε : ℕ → ℝ) (k₀ : ℕ) :
    trigaGamma s δ lam ε k₀ k₀ = 1 + trigaMu s δ lam ε k₀ := by
  simp [trigaGamma_def]

/-- Product step relation `γ_{k+1} = γ_k * (1 + μ_{k+1})` for `k₀ ≤ k + 1`. -/
theorem trigaGamma_succ (s δ lam : ℝ) (ε : ℕ → ℝ) {k₀ k : ℕ} (hk : k₀ ≤ k + 1) :
    trigaGamma s δ lam ε k₀ (k + 1) =
      trigaGamma s δ lam ε k₀ k * (1 + trigaMu s δ lam ε (k + 1)) := by
  rw [trigaGamma_def, trigaGamma_def, Finset.prod_Icc_succ_top hk]

/-- Strictly positive lower bound `s < trigaAlpha s q δ ε k` when `0 < s`, `0 < q`,
`0 < ε k`, `s * ε k < 1`, `0 < δ`, and `δ * √(s * ε k) < 1`. -/
theorem s_lt_trigaAlpha {s q δ : ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hs : 0 < s) (hq : 0 < q) (hδ : 0 < δ) (hε : 0 < ε k)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    s < trigaAlpha s q δ ε k := by
  rw [trigaAlpha_def]
  have h1sε_pos : 0 < 1 - s * ε k := sub_pos.mpr hsε
  have h1δ_pos : 0 < 1 - δ * Real.sqrt (s * ε k) := sub_pos.mpr hδsε
  have hden_pos : 0 < (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) :=
    mul_pos h1δ_pos h1sε_pos
  have h1δ_lt : 1 - δ * Real.sqrt (s * ε k) < 1 :=
    sub_lt_self 1 (mul_pos hδ (Real.sqrt_pos.mpr (mul_pos hs hε)))
  have h1sε_lt : 1 - s * ε k < 1 := sub_lt_self 1 (mul_pos hs hε)
  have hden_lt : (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) < 1 := by
    calc
      (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) < 1 * (1 - s * ε k) :=
        mul_lt_mul_of_pos_right h1δ_lt h1sε_pos
      _ = 1 - s * ε k := one_mul _
      _ < 1 := h1sε_lt
  rw [lt_div_iff₀ hden_pos]
  calc
    s * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) < s * 1 :=
      mul_lt_mul_of_pos_left hden_lt hs
    _ = s := mul_one s
    _ < (1 + q) * s := lt_mul_of_one_lt_left hs (by linarith)

/-- Positivity of `trigaAlpha s q δ ε k`. -/
theorem trigaAlpha_pos {s q δ : ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hs : 0 < s) (hq : 0 < q) (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    0 < trigaAlpha s q δ ε k := by
  rw [trigaAlpha_def]
  exact div_pos (mul_pos (by linarith) hs) (mul_pos (sub_pos.mpr hδsε) (sub_pos.mpr hsε))

/-- Antitonicity of `trigaAlpha` on `[k₀, ∞)` when `ε` is antitone and nonnegative and the
denominators remain positive. -/
theorem trigaAlpha_antitoneOn {s q δ : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ}
    (hs : 0 ≤ s) (hq : 0 ≤ 1 + q) (hδ : 0 ≤ δ) (hanti : AntitoneOn ε (Set.Ici k₀))
    (hsε : ∀ k ≥ k₀, s * ε k < 1) (hδsε : ∀ k ≥ k₀, δ * Real.sqrt (s * ε k) < 1) :
    AntitoneOn (trigaAlpha s q δ ε) (Set.Ici k₀) := by
  intro i hi j hj hij
  rw [trigaAlpha_def, trigaAlpha_def]
  have hε_le : ε j ≤ ε i := hanti hi hj hij
  have h1 : 1 - s * ε i ≤ 1 - s * ε j :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hε_le hs) 1
  have h2 : 1 - δ * Real.sqrt (s * ε i) ≤ 1 - δ * Real.sqrt (s * ε j) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hε_le hs)) hδ) 1
  have h1pos : 0 < 1 - s * ε i := sub_pos.mpr (hsε i hi)
  have h2pos : 0 < 1 - δ * Real.sqrt (s * ε i) := sub_pos.mpr (hδsε i hi)
  have hden_le :
      (1 - δ * Real.sqrt (s * ε i)) * (1 - s * ε i) ≤
        (1 - δ * Real.sqrt (s * ε j)) * (1 - s * ε j) :=
    mul_le_mul h2 h1 h1pos.le (h2pos.le.trans h2)
  exact div_le_div_of_nonneg_left (mul_nonneg hq hs) (mul_pos h2pos h1pos) hden_le

/-- Positivity of `trigaBeta s q δ ε k`. -/
theorem trigaBeta_pos {s q δ : ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hq : 0 < q) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    0 < trigaBeta s q δ ε k :=
  mul_pos hq (sub_pos.mpr hδsε)

/-- Positivity of `trigaTau s lam ε k`. -/
theorem trigaTau_pos {s lam : ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hlam : 0 < lam) (hs : 0 < s) (hε : 0 < ε k) :
    0 < trigaTau s lam ε k :=
  mul_pos hlam (Real.sqrt_pos.mpr (mul_pos hs hε))

/-- Antitonicity of `trigaTau` on `[k₀, ∞)` for antitone `ε` and `0 ≤ lam`, `0 ≤ s`. -/
theorem trigaTau_antitoneOn {s lam : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hanti : AntitoneOn ε (Set.Ici k₀)) :
    AntitoneOn (trigaTau s lam ε) (Set.Ici k₀) := fun _ hi _ hj hij ↦
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hanti hi hj hij) hs))
    hlam

/-- Positivity of `trigaMu s δ lam ε (k + 1)` for `k ≥ 1` under `IsTikhonovSchedule ε`, `0 < s`,
`0 < δ`, `0 ≤ lam < δ`, and `δ * √(s * ε k) < 1`. -/
theorem trigaMu_succ_pos {s δ lam : ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hε : IsTikhonovSchedule ε) (hk : 1 ≤ k) (hs : 0 < s) (hδ : 0 < δ)
    (hlam : lam < δ) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    0 < trigaMu s δ lam ε (k + 1) := by
  rw [trigaMu_succ]
  have hεk : 0 < ε k := hε.pos hk
  have hεk1 : 0 < ε (k + 1) := hε.pos (by omega)
  have hle : ε (k + 1) ≤ ε k := hε.le_of_le hk (Nat.le_succ k)
  have ht1 : 0 ≤ (Real.sqrt (ε k) - Real.sqrt (ε (k + 1))) / Real.sqrt (ε (k + 1)) :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hle)) (Real.sqrt_nonneg _)
  have hden : 0 < 1 - δ * Real.sqrt (s * ε k) := sub_pos.mpr hδsε
  have hden_lt : 1 - δ * Real.sqrt (s * ε k) < 1 :=
    sub_lt_self 1 (mul_pos hδ (Real.sqrt_pos.mpr (mul_pos hs hεk)))
  have hdiv : δ < δ / (1 - δ * Real.sqrt (s * ε k)) :=
    (lt_div_iff₀ hden).mpr (mul_lt_of_lt_one_right hδ hden_lt)
  have ht2 : 0 < (δ / (1 - δ * Real.sqrt (s * ε k)) - lam) * Real.sqrt (s * ε k) :=
    mul_pos (sub_pos.mpr (hlam.trans hdiv)) (Real.sqrt_pos.mpr (mul_pos hs hεk))
  linarith

/-- Positivity of `trigaGamma` when every step `k` in `[k₀, k₁]` has `1 + μ_k > 0`. -/
theorem trigaGamma_pos_of_forall {s δ lam : ℝ} {ε : ℕ → ℝ} {k₀ k : ℕ}
    (hpos : ∀ j ∈ Finset.Icc k₀ k, 0 < 1 + trigaMu s δ lam ε j) :
    0 < trigaGamma s δ lam ε k₀ k := by
  rw [trigaGamma_def]
  exact Finset.prod_pos hpos

/-- Positivity of `trigaGamma` when `2 ≤ k₀`, `IsTikhonovSchedule ε`, `0 < s`, `0 < δ`,
`lam < δ`, and `δ * √(s * ε j) < 1` for all `j ≥ k₀ - 1`. -/
theorem trigaGamma_pos {s δ lam : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ}
    (hε : IsTikhonovSchedule ε) (hk₀ : 2 ≤ k₀) (hs : 0 < s) (hδ : 0 < δ) (hlam : lam < δ)
    (hδsε : ∀ j ≥ k₀ - 1, δ * Real.sqrt (s * ε j) < 1) (k : ℕ) :
    0 < trigaGamma s δ lam ε k₀ k := by
  refine trigaGamma_pos_of_forall fun j hj ↦ ?_
  have hj_ge : k₀ ≤ j := (Finset.mem_Icc.mp hj).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hm1 : 1 ≤ m := by omega
  have hmk : k₀ - 1 ≤ m := by omega
  linarith [trigaMu_succ_pos hε hm1 hs hδ hlam (hδsε m hmk)]

/-- Nonnegativity of `trigaTheta s a b q δ lam ε k` for `k ≥ 1` under `IsTikhonovSchedule ε`. -/
theorem trigaTheta_nonneg {s a b q δ lam : ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hε : IsTikhonovSchedule ε) (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hs : 0 < s) (hδ : 0 < δ) (hlam0 : 0 ≤ lam) (hlam : lam < δ)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    0 ≤ trigaTheta s a b q δ lam ε k := by
  rw [trigaTheta_def]
  have ht1 : 0 ≤ (a + b) * lam * Real.sqrt (s * ε k) * ((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) :=
    by positivity
  have hdiff : ε (k + 1) - ε k ≤ 0 := sub_nonpos.mpr (hε.le_of_le hk (Nat.le_succ k))
  have hden : 0 < (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) :=
    mul_pos (sub_pos.mpr hδsε) (sub_pos.mpr hsε)
  have hmu : 0 ≤ 1 + trigaMu s δ lam ε (k + 1) := by
    linarith [trigaMu_succ_pos hε hk hs hδ hlam hδsε]
  have ht2 :
      (1 + q) * s * (ε (k + 1) - ε k) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) *
        (1 + trigaMu s δ lam ε (k + 1)) ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hmu
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hs.le) hdiff) hden.le
  linarith

end LyapunovParams

/-! ### Energy functional and Lemma `lemma:convergence_rate_grad_algo` -/

section Energy

variable {H : Type*} [NormedAddCommGroup H]

/-- Potential-energy weight component `E_{pot,k} = α_k * (φ_k(x_k) - φ_k(x_{ε_k}))`. -/
def trigaEnergyPot (f : H → ℝ) (ε α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  α k * (tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k)))

/-- Definitional formula for `trigaEnergyPot`. -/
theorem trigaEnergyPot_def (f : H → ℝ) (ε α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    trigaEnergyPot f ε α x k =
      α k * (tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) := by rfl

/-- Kinetic energy component `E_{kin,k} = (β_k / 2) * ‖x_k - x_{k-1}‖^2`. -/
def trigaEnergyKin (β : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  β k / 2 * ‖x k - x (k - 1)‖ ^ 2

/-- Definitional formula for `trigaEnergyKin`. -/
theorem trigaEnergyKin_def (β : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    trigaEnergyKin β x k = β k / 2 * ‖x k - x (k - 1)‖ ^ 2 := by rfl

/-- Nonnegativity of `trigaEnergyKin` when `0 ≤ β k`. -/
theorem trigaEnergyKin_nonneg {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k) (x : ℕ → H) (k : ℕ) :
    0 ≤ trigaEnergyKin β x k := by
  rw [trigaEnergyKin_def]
  exact mul_nonneg (div_nonneg (hβ k) two_pos.le) (sq_nonneg _)

section ModuleEnergy

variable [Module ℝ H]

/-- Mixed energy component `E_{mix,k} = 1/2 * ‖τ_k (x_k - x_{ε_{k-1}}) + (x_k - x_{k-1})‖^2`. -/
def trigaEnergyMix (f : H → ℝ) (ε τ : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  1 / 2 * ‖τ k • (x k - viscosityPoint f (ε (k - 1))) + (x k - x (k - 1))‖ ^ 2

/-- Definitional formula for `trigaEnergyMix`. -/
theorem trigaEnergyMix_def (f : H → ℝ) (ε τ : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    trigaEnergyMix f ε τ x k =
      1 / 2 * ‖τ k • (x k - viscosityPoint f (ε (k - 1))) + (x k - x (k - 1))‖ ^ 2 := by rfl

/-- Discrete Lyapunov energy `E_k = E_{pot,k} + E_{mix,k} + E_{kin,k}`. -/
def trigaEnergy (f : H → ℝ) (ε α β τ : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  trigaEnergyPot f ε α x k + trigaEnergyMix f ε τ x k + trigaEnergyKin β x k

/-- Definitional formula for `trigaEnergy`. -/
theorem trigaEnergy_def (f : H → ℝ) (ε α β τ : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    trigaEnergy f ε α β τ x k =
      trigaEnergyPot f ε α x k + trigaEnergyMix f ε τ x k + trigaEnergyKin β x k := by rfl

/-- Standard-parameter Lyapunov energy using `trigaAlpha`, `trigaBeta`, and `trigaTau`. -/
def trigaStdEnergy (f : H → ℝ) (ε : ℕ → ℝ) (s q δ lam : ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  trigaEnergy f ε (trigaAlpha s q δ ε) (trigaBeta s q δ ε) (trigaTau s lam ε) x k

/-- Definitional formula for `trigaStdEnergy`. -/
theorem trigaStdEnergy_def (f : H → ℝ) (ε : ℕ → ℝ) (s q δ lam : ℝ) (x : ℕ → H) (k : ℕ) :
    trigaStdEnergy f ε s q δ lam x k =
      trigaEnergy f ε (trigaAlpha s q δ ε) (trigaBeta s q δ ε) (trigaTau s lam ε) x k := by rfl

/-- Nonnegativity of `trigaEnergyMix`. -/
theorem trigaEnergyMix_nonneg (f : H → ℝ) (ε τ : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    0 ≤ trigaEnergyMix f ε τ x k := by
  rw [trigaEnergyMix_def]
  positivity

/-- Potential energy satisfies `trigaEnergyPot f ε α x k ≤ trigaEnergy f ε α β τ x k`
when `0 ≤ β k`. -/
theorem trigaEnergyPot_le_trigaEnergy {f : H → ℝ} {ε α β τ : ℕ → ℝ} {x : ℕ → H} {k : ℕ}
    (hβ : 0 ≤ β k) :
    trigaEnergyPot f ε α x k ≤ trigaEnergy f ε α β τ x k := by
  rw [trigaEnergy_def]
  have hmix : 0 ≤ trigaEnergyMix f ε τ x k := trigaEnergyMix_nonneg f ε τ x k
  have hkin : 0 ≤ trigaEnergyKin β x k := by
    rw [trigaEnergyKin_def]
    exact mul_nonneg (div_nonneg hβ two_pos.le) (sq_nonneg _)
  linarith

end ModuleEnergy

section HilbertEnergy

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonnegativity of `trigaEnergyPot` for convex continuous `f` when `0 ≤ α k` and `0 < ε k`. -/
theorem trigaEnergyPot_nonneg {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {ε α : ℕ → ℝ} {x : ℕ → H} {k : ℕ} (hα : 0 ≤ α k) (hε : 0 < ε k) :
    0 ≤ trigaEnergyPot f ε α x k := by
  rw [trigaEnergyPot_def]
  have hmin := isMinOn_iff.mp (viscosityPoint_isMinOn hf_conv hf_cont hε) (x k) (Set.mem_univ _)
  exact mul_nonneg hα (sub_nonneg.mpr hmin)

/-- Nonnegativity of `trigaEnergy` for convex continuous `f` when `0 ≤ α k`, `0 ≤ β k`, `0 < ε k`.
-/
theorem trigaEnergy_nonneg {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {ε α β τ : ℕ → ℝ} {x : ℕ → H} {k : ℕ} (hα : 0 ≤ α k) (hβ : 0 ≤ β k) (hε : 0 < ε k) :
    0 ≤ trigaEnergy f ε α β τ x k := by
  have hpot := trigaEnergyPot_nonneg hf_conv hf_cont (x := x) hα hε
  exact hpot.trans (trigaEnergyPot_le_trigaEnergy hβ)

/-- Objective suboptimality bound in terms of the discrete Lyapunov energy:
`f (x k) - f (minNormMinimizer f) ≤ E_k / α_k + (ε_k / 2) * ‖minNormMinimizer f‖^2`. -/
theorem trigaEnergy_suboptimality_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {ε α β τ : ℕ → ℝ} {x : ℕ → H} {k : ℕ}
    (hα : 0 < α k) (hβ : 0 ≤ β k) (hε : 0 < ε k) :
    f (x k) - f (minNormMinimizer f) ≤
      trigaEnergy f ε α β τ x k / α k + ε k / 2 * ‖minNormMinimizer f‖ ^ 2 := by
  have hmin_phi :
      tikhonovObj f (ε k) (viscosityPoint f (ε k)) ≤
        tikhonovObj f (ε k) (minNormMinimizer f) :=
    isMinOn_iff.mp (viscosityPoint_isMinOn hf_conv hf_cont hε) (minNormMinimizer f)
      (Set.mem_univ _)
  have h2 : 0 ≤ ε k / 2 * ‖x k‖ ^ 2 := mul_nonneg (div_nonneg hε.le two_pos.le) (sq_nonneg _)
  have hphi_sub :
      f (x k) - f (minNormMinimizer f) ≤
        tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k)) +
          ε k / 2 * ‖minNormMinimizer f‖ ^ 2 := by
    simp only [tikhonovObj_apply] at hmin_phi ⊢
    linarith
  have hpot_div :
      tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k)) ≤
        trigaEnergy f ε α β τ x k / α k := by
    have hpot_eq :
        tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k)) =
          trigaEnergyPot f ε α x k / α k := by
      rw [trigaEnergyPot_def, mul_div_cancel_left₀ _ hα.ne']
    rw [hpot_eq]
    exact div_le_div_of_nonneg_right (trigaEnergyPot_le_trigaEnergy hβ) hα.le
  linarith

/-- Viscosity-curve distance squared bound in terms of the discrete Lyapunov energy:
`‖x k - viscosityPoint f (ε k)‖^2 ≤ 2 * E_k / (α_k * ε_k)`. -/
theorem trigaEnergy_viscosity_dist_sq_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {ε α β τ : ℕ → ℝ} {x : ℕ → H} {k : ℕ}
    (hα : 0 < α k) (hβ : 0 ≤ β k) (hε : 0 < ε k) :
    ‖x k - viscosityPoint f (ε k)‖ ^ 2 ≤
      2 * trigaEnergy f ε α β τ x k / (α k * ε k) := by
  have hqg := tikhonovObj_viscosityPoint_add_half_le hf_conv hf_cont hε (x k)
  have hpot_div :
      tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k)) ≤
        trigaEnergy f ε α β τ x k / α k := by
    have hpot_eq :
        tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k)) =
          trigaEnergyPot f ε α x k / α k := by
      rw [trigaEnergyPot_def, mul_div_cancel_left₀ _ hα.ne']
    rw [hpot_eq]
    exact div_le_div_of_nonneg_right (trigaEnergyPot_le_trigaEnergy hβ) hα.le
  have hhalf : ε k / 2 * ‖x k - viscosityPoint f (ε k)‖ ^ 2 ≤
      trigaEnergy f ε α β τ x k / α k := by linarith
  have hmul : ‖x k - viscosityPoint f (ε k)‖ ^ 2 * ε k ≤
      2 * trigaEnergy f ε α β τ x k / α k := by
    rw [mul_div_assoc]
    linarith
  calc
    ‖x k - viscosityPoint f (ε k)‖ ^ 2
        ≤ (2 * trigaEnergy f ε α β τ x k / α k) / ε k := (le_div_iff₀ hε).mpr hmul
    _ = 2 * trigaEnergy f ε α β τ x k / (α k * ε k) := by rw [div_div]

/-- Discrete velocity squared bound in terms of the discrete Lyapunov energy:
`‖x k - x (k - 1)‖^2 ≤ 2 * E_k / β_k`. -/
theorem trigaEnergy_velocity_sq_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {ε α β τ : ℕ → ℝ} {x : ℕ → H} {k : ℕ}
    (hα : 0 ≤ α k) (hβ : 0 < β k) (hε : 0 < ε k) :
    ‖x k - x (k - 1)‖ ^ 2 ≤ 2 * trigaEnergy f ε α β τ x k / β k := by
  have hpot : 0 ≤ trigaEnergyPot f ε α x k :=
    trigaEnergyPot_nonneg hf_conv hf_cont hα hε
  have hmix : 0 ≤ trigaEnergyMix f ε τ x k := trigaEnergyMix_nonneg f ε τ x k
  have hkin_le : trigaEnergyKin β x k ≤ trigaEnergy f ε α β τ x k := by
    rw [trigaEnergy_def]
    linarith
  rw [trigaEnergyKin_def] at hkin_le
  rw [le_div_iff₀ hβ]
  linarith

/-- Strong convergence criterion:
if `E_k / (α_k * ε_k) → 0`, then `x_k → minNormMinimizer f` strongly in `H`. -/
theorem tendsto_minNormMinimizer_of_tendsto_trigaEnergy_div {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) {ε α β τ : ℕ → ℝ} (hε : IsTikhonovSchedule ε)
    {x : ℕ → H} (hpos : ∀ᶠ k in atTop, 0 < α k ∧ 0 ≤ β k)
    (hlim : Tendsto (fun k ↦ trigaEnergy f ε α β τ x k / (α k * ε k)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (minNormMinimizer f)) := by
  have hvisc : Tendsto (fun k ↦ viscosityPoint f (ε k)) atTop (𝓝 (minNormMinimizer f)) :=
    tendsto_viscosityPoint_minNormMinimizer hf_conv hf_lip hne hε
  have hsq : Tendsto (fun k ↦ ‖x k - viscosityPoint f (ε k)‖ ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ 2 * trigaEnergy f ε α β τ x k / (α k * ε k)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k ↦ 2 * (trigaEnergy f ε α β τ x k / (α k * ε k))) atTop (𝓝 0) :=
        by simpa only [mul_zero] using hlim.const_mul 2
      exact hmul.congr fun k ↦ (mul_div_assoc (2 : ℝ) _ _).symm
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ h2
    filter_upwards [hpos, eventually_ge_atTop 1] with k ⟨hαk, hβk⟩ hk1
    exact trigaEnergy_viscosity_dist_sq_le hf_conv hf_lip.continuous hαk hβk (hε.pos hk1)
  have hnorm0 : Tendsto (fun k ↦ ‖x k - viscosityPoint f (ε k)‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x k - viscosityPoint f (ε k)‖ ^ 2)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
      rwa [Real.sqrt_zero] at h0
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hdiff0 : Tendsto (fun k ↦ x k - viscosityPoint f (ε k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  simpa using hdiff0.add hvisc

/-- Standard-parameter version of `trigaEnergy_suboptimality_le`. -/
theorem trigaStdEnergy_suboptimality_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {ε : ℕ → ℝ} {s q δ lam : ℝ} {x : ℕ → H} {k : ℕ}
    (hs : 0 < s) (hq : 0 < q) (hε : 0 < ε k)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    f (x k) - f (minNormMinimizer f) ≤
      trigaStdEnergy f ε s q δ lam x k / trigaAlpha s q δ ε k +
        ε k / 2 * ‖minNormMinimizer f‖ ^ 2 :=
  trigaEnergy_suboptimality_le hf_conv hf_cont
    (trigaAlpha_pos hs hq hsε hδsε) (trigaBeta_pos hq hδsε).le hε

/-- Standard-parameter version of `trigaEnergy_viscosity_dist_sq_le`. -/
theorem trigaStdEnergy_viscosity_dist_sq_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {ε : ℕ → ℝ} {s q δ lam : ℝ} {x : ℕ → H} {k : ℕ}
    (hs : 0 < s) (hq : 0 < q) (hε : 0 < ε k)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    ‖x k - viscosityPoint f (ε k)‖ ^ 2 ≤
      2 * trigaStdEnergy f ε s q δ lam x k / (trigaAlpha s q δ ε k * ε k) :=
  trigaEnergy_viscosity_dist_sq_le hf_conv hf_cont
    (trigaAlpha_pos hs hq hsε hδsε) (trigaBeta_pos hq hδsε).le hε

/-- Standard-parameter version of `trigaEnergy_velocity_sq_le`. -/
theorem trigaStdEnergy_velocity_sq_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {ε : ℕ → ℝ} {s q δ lam : ℝ} {x : ℕ → H} {k : ℕ}
    (hs : 0 < s) (hq : 0 < q) (hε : 0 < ε k)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    ‖x k - x (k - 1)‖ ^ 2 ≤
      2 * trigaStdEnergy f ε s q δ lam x k / trigaBeta s q δ ε k :=
  trigaEnergy_velocity_sq_le hf_conv hf_cont
    (trigaAlpha_pos hs hq hsε hδsε).le (trigaBeta_pos hq hδsε) hε

/-- Standard-parameter version of `tendsto_minNormMinimizer_of_tendsto_trigaEnergy_div`. -/
theorem tendsto_minNormMinimizer_of_tendsto_trigaStdEnergy_div {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) {ε : ℕ → ℝ} {s q δ lam : ℝ} (hε : IsTikhonovSchedule ε)
    (hs : 0 < s) (hq : 0 < q) {x : ℕ → H}
    (hlim : Tendsto
      (fun k ↦ trigaStdEnergy f ε s q δ lam x k / (trigaAlpha s q δ ε k * ε k)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (minNormMinimizer f)) := by
  have hev_s : ∀ᶠ k in atTop, s * ε k < 1 := by
    have h0 : Tendsto (fun k ↦ s * ε k) atTop (𝓝 0) := by
      simpa using hε.tendsto_zero.const_mul s
    exact h0.eventually (gt_mem_nhds zero_lt_one)
  have hev_d : ∀ᶠ k in atTop, δ * Real.sqrt (s * ε k) < 1 := by
    have hmul : Tendsto (fun k ↦ s * ε k) atTop (𝓝 0) := by
      simpa using hε.tendsto_zero.const_mul s
    have hsqrt : Tendsto (fun k ↦ δ * Real.sqrt (s * ε k)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hmul
      rw [Real.sqrt_zero] at h0
      simpa using h0.const_mul δ
    exact hsqrt.eventually (gt_mem_nhds zero_lt_one)
  have hpos : ∀ᶠ k in atTop, 0 < trigaAlpha s q δ ε k ∧ 0 ≤ trigaBeta s q δ ε k := by
    filter_upwards [hev_s, hev_d] with k hsk hdk
    exact ⟨trigaAlpha_pos hs hq hsk hdk, (trigaBeta_pos hq hdk).le⟩
  exact tendsto_minNormMinimizer_of_tendsto_trigaEnergy_div hf_conv hf_lip hne hε hpos hlim

end HilbertEnergy

end Energy

end

end Papers.arxiv_2601_23035
