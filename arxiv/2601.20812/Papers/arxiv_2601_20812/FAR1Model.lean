module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20812.FAR1Operator
public import Papers.arxiv_2601_20812.FAR1ProcessWitness

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Weighted Harmonic Mean Formula and Parameter Sensitivity for FAR(1) Functional ESS

Formalization of the closed-form trace-covariogram, normalized modal weights, marginal scalar
$\mathrm{AR}(1)$ effective sample sizes, weighted harmonic mean identity
$\mathrm{ESS}_{\mathcal{F}} = \left(\sum_{k=0}^\infty p_k / \mathrm{ESS}_k\right)^{-1}$, and
monotonicity and white-noise limit theorems from Section 3 (`sec:results`, Subsections 3.3–3.4) of:

- Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos,
  *Effective Sample Size for Functional Spatial Data*, `arXiv:2601.20812v1` (2026).

## Main declarations (in `Papers.arxiv_2601_20812`)

- `far1ModalVar`, `far1TraceCov`, `summable_far1TraceCov`, `far1TraceCov_nonneg`,
  `far1TraceCov_antitone`, `FAR1Process.traceCov_eq_far1TraceCov`:
  closed-form modal variances $\eta_k^2 / (1 - \lambda_k^2)$ and lag-$h$ trace-covariogram
  $\sigma_{\mathrm{tr}}(h) = \sum_{k=0}^\infty \lambda_k^h \frac{\eta_k^2}{1 - \lambda_k^2}$.
- `far1Weight`, `tsum_far1Weight_eq_one`, `marginalAR1ESS`, `sum_pow_natAbs_eq`,
  `marginalAR1ESS_bounds`, `far1TemporalESS`, `far1TemporalESS_eq_functionalESSOfTraceCov`,
  `far1TemporalESS_eq_harmonicMean`, `far1TemporalESS_bounds`,
  `inv_far1TemporalESS_eq_sum_ratio`, `exists_nondegenerate_far1TemporalESS`:
  normalized modal weights $p_k$ ($\sum_k p_k = 1$), marginal effective sample sizes
  $\mathrm{ESS}_k$, the weighted harmonic mean representation, $1 \le \mathrm{ESS}_{\mathcal{F}}
  \le n$, and non-degenerate instantiation.
- `far1TemporalESS_zero`, `tendsto_far1TemporalESS_geometric_zero`, `marginalAR1ESS_antiOn`,
  `marginalAR1ESS_strictAntiOn`, `far1TemporalESS_strictAnti_geometric_lam`,
  `far1TemporalESS_strictMono_geometric_eta`:
  white-noise limit $\lim_{\lambda_0 \to 0^+} \mathrm{ESS}_{\mathcal{F}}(\lambda_0) = n$,
  strict decrease of $\mathrm{ESS}_{\mathcal{F}}$ with respect to the autocorrelation decay base
  $\lambda_0 \in (0, 1)$, and strict increase with respect to the innovation decay base
  $\eta_0 \in (0, 1)$.

## Source correspondence (`main.tex`, lines 492–548)

- Subsection 3.3 (, lines 492–514): `far1ModalVar`, `far1TraceCov`,
  `FAR1Process.traceCov_eq_far1TraceCov`, `far1Weight`, `marginalAR1ESS`, `far1TemporalESS`,
  `far1TemporalESS_eq_harmonicMean`, `far1TemporalESS_bounds`,
  `inv_far1TemporalESS_eq_sum_ratio`.
- Subsection 3.4 (, lines 519–548): `far1TemporalESS_zero`,
  `tendsto_far1TemporalESS_geometric_zero`, `far1TemporalESS_strictAnti_geometric_lam`,
  `far1TemporalESS_strictMono_geometric_eta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_20812

open MeasureTheory Filter Topology Finset
open scoped ENNReal InnerProductSpace BigOperators

/-! ### Section 3.3: Weighted harmonic mean formula for FAR(1) functional ESS -/

section FAR1HarmonicMean

/-- Stationary modal variance $\frac{\eta_k^2}{1 - \lambda_k^2}$ of mode $k \in \mathbb{N}$ in a
$\mathrm{FAR}(1)$ model. -/
noncomputable def far1ModalVar (lam eta : ℕ → ℝ) (k : ℕ) : ℝ :=
  eta k ^ 2 / (1 - lam k ^ 2)

/-- Definitional characterization of `far1ModalVar`. -/
theorem far1ModalVar_def (lam eta : ℕ → ℝ) (k : ℕ) :
    far1ModalVar lam eta k = eta k ^ 2 / (1 - lam k ^ 2) := by rfl

/-- Pointwise evaluation of `far1ModalVar`. -/
@[simp, grind =]
theorem far1ModalVar_apply (lam eta : ℕ → ℝ) (k : ℕ) :
    far1ModalVar lam eta k = eta k ^ 2 / (1 - lam k ^ 2) := by rfl

/-- Nonnegativity of `far1ModalVar` when $0 \le \lambda_k \le 1$. -/
theorem far1ModalVar_nonneg {lam eta : ℕ → ℝ} {k : ℕ} (h0 : 0 ≤ lam k) (h1 : lam k ≤ 1) :
    0 ≤ far1ModalVar lam eta k :=
  div_nonneg (sq_nonneg _) (by nlinarith)

/-- Closed-form $h$-lag trace-covariogram $\sigma_{\mathrm{tr}}(h) =
\sum_{k=0}^\infty \lambda_k^h \frac{\eta_k^2}{1 - \lambda_k^2}$ for $h \in \mathbb{N}$. -/
noncomputable def far1TraceCov (lam eta : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑' k : ℕ, lam k ^ h * far1ModalVar lam eta k

/-- Definitional characterization of `far1TraceCov`. -/
theorem far1TraceCov_def (lam eta : ℕ → ℝ) (h : ℕ) :
    far1TraceCov lam eta h = ∑' k : ℕ, lam k ^ h * far1ModalVar lam eta k := by rfl

/-- Pointwise evaluation of `far1TraceCov`. -/
@[simp, grind =]
theorem far1TraceCov_apply (lam eta : ℕ → ℝ) (h : ℕ) :
    far1TraceCov lam eta h = ∑' k : ℕ, lam k ^ h * far1ModalVar lam eta k := by rfl

/-- Identification of the stationary `FAR1Process` lag-$h$ trace-covariogram with
`far1TraceCov`. -/
theorem FAR1Process.traceCov_eq_far1TraceCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) (n h : ℕ) :
    ∫ ω, ⟪proc.χ (n + h) ω, proc.χ n ω⟫_ℝ ∂P = far1TraceCov lam eta h :=
  proc.traceCov_eq_tsum n h

/-- Summability of $k \mapsto \lambda_k^h \frac{\eta_k^2}{1 - \lambda_k^2}$ for all $h \in
\mathbb{N}$ whenever $0 \le \lambda_k \le M < 1$ and $\sum_{k=0}^\infty \eta_k^2 < \infty$. -/
theorem summable_far1TraceCov {lam eta : ℕ → ℝ} {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k)
    (hlam_le : ∀ k, lam k ≤ M) (hM : M < 1) (heta : Summable fun k : ℕ ↦ eta k ^ 2) (h : ℕ) :
    Summable fun k : ℕ ↦ lam k ^ h * far1ModalVar lam eta k := by
  have hM_nn : 0 ≤ M := (hlam_nn 0).trans (hlam_le 0)
  have hM2_pos : 0 < 1 - M ^ 2 := by nlinarith
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (hlam_nn k) h)
      (far1ModalVar_nonneg (hlam_nn k) ((hlam_le k).trans hM.le)))
    (fun k ↦ ?_) (heta.mul_left (1 - M ^ 2)⁻¹)
  have hpow : lam k ^ h ≤ 1 := pow_le_one₀ (hlam_nn k) ((hlam_le k).trans hM.le)
  have hden : 1 - M ^ 2 ≤ 1 - lam k ^ 2 := by
    have hk_le : lam k ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hlam_nn k) (hlam_le k) 2
    linarith
  calc lam k ^ h * far1ModalVar lam eta k
      ≤ 1 * far1ModalVar lam eta k :=
        mul_le_mul_of_nonneg_right hpow
          (far1ModalVar_nonneg (hlam_nn k) ((hlam_le k).trans hM.le))
    _ = eta k ^ 2 / (1 - lam k ^ 2) := one_mul _
    _ ≤ eta k ^ 2 / (1 - M ^ 2) := div_le_div_of_nonneg_left (sq_nonneg _) hM2_pos hden
    _ = (1 - M ^ 2)⁻¹ * eta k ^ 2 := by ring

/-- Nonnegativity of `far1TraceCov` when $0 \le \lambda_k \le 1$. -/
theorem far1TraceCov_nonneg {lam eta : ℕ → ℝ} (h0 : ∀ k, 0 ≤ lam k) (h1 : ∀ k, lam k ≤ 1)
    (h : ℕ) : 0 ≤ far1TraceCov lam eta h :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (h0 k) h) (far1ModalVar_nonneg (h0 k) (h1 k))

/-- Antitonicity of `far1TraceCov` in lag $h \in \mathbb{N}$ when $0 \le \lambda_k \le M < 1$ and
$\sum_k \eta_k^2 < \infty$. -/
theorem far1TraceCov_antitone {lam eta : ℕ → ℝ} {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k)
    (hlam_le : ∀ k, lam k ≤ M) (hM : M < 1) (heta : Summable fun k : ℕ ↦ eta k ^ 2) :
    Antitone (far1TraceCov lam eta) := by
  intro h₁ h₂ hle
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_far1TraceCov hlam_nn hlam_le hM heta h₂)
    (summable_far1TraceCov hlam_nn hlam_le hM heta h₁)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (hlam_nn k) ((hlam_le k).trans hM.le) hle)
    (far1ModalVar_nonneg (hlam_nn k) ((hlam_le k).trans hM.le))

/-- Normalized modal weight $p_k = \frac{\eta_k^2}{1 - \lambda_k^2}
\left(\sum_{r=0}^\infty \frac{\eta_r^2}{1 - \lambda_r^2}\right)^{-1}$ of eigenmode $k$. -/
noncomputable def far1Weight (lam eta : ℕ → ℝ) (k : ℕ) : ℝ :=
  far1ModalVar lam eta k * (far1TraceCov lam eta 0)⁻¹

/-- Definitional characterization of `far1Weight`. -/
theorem far1Weight_def (lam eta : ℕ → ℝ) (k : ℕ) :
    far1Weight lam eta k = far1ModalVar lam eta k * (far1TraceCov lam eta 0)⁻¹ := by rfl

/-- Pointwise evaluation of `far1Weight`. -/
@[simp, grind =]
theorem far1Weight_apply (lam eta : ℕ → ℝ) (k : ℕ) :
    far1Weight lam eta k = far1ModalVar lam eta k * (far1TraceCov lam eta 0)⁻¹ := by rfl

/-- Nonnegativity of `far1Weight` when $0 \le \lambda_k \le 1$. -/
theorem far1Weight_nonneg {lam eta : ℕ → ℝ} (h0 : ∀ k, 0 ≤ lam k) (h1 : ∀ k, lam k ≤ 1)
    (k : ℕ) : 0 ≤ far1Weight lam eta k :=
  mul_nonneg (far1ModalVar_nonneg (h0 k) (h1 k)) (inv_nonneg.2 (far1TraceCov_nonneg h0 h1 0))

/-- Normalization of the modal weights: $\sum_{k=0}^\infty p_k = 1$. -/
theorem tsum_far1Weight_eq_one {lam eta : ℕ → ℝ} (hpos : 0 < far1TraceCov lam eta 0) :
    (∑' k : ℕ, far1Weight lam eta k) = 1 := by
  simp_rw [far1Weight_apply]
  rw [tsum_mul_right]
  have h0 : (∑' k : ℕ, far1ModalVar lam eta k) = far1TraceCov lam eta 0 := by
    simp [far1TraceCov_apply]
  rw [h0, mul_inv_cancel₀ hpos.ne']

/-- Marginal scalar $\mathrm{AR}(1)$ effective sample size
$\mathrm{ESS}_k = n^2 \left(\sum_{i=0}^{n-1} \sum_{j=0}^{n-1} r^{|i - j|}\right)^{-1}$
for autoregressive coefficient $r = \lambda_k$ and sample size $n$. -/
noncomputable def marginalAR1ESS (r : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j))⁻¹

/-- Definitional characterization of `marginalAR1ESS`. -/
theorem marginalAR1ESS_def (r : ℝ) (n : ℕ) :
    marginalAR1ESS r n =
      (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j))⁻¹ := by rfl

/-- Pointwise evaluation of `marginalAR1ESS`. -/
@[simp, grind =]
theorem marginalAR1ESS_apply (r : ℝ) (n : ℕ) :
    marginalAR1ESS r n =
      (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j))⁻¹ := by rfl

private lemma sum_fin_succ_double_far1 {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → α) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j) =
      (∑ i : Fin n, ∑ j : Fin n, f i.castSucc j.castSucc) +
        (∑ i : Fin n, f i.castSucc (Fin.last n)) +
        (∑ j : Fin n, f (Fin.last n) j.castSucc) +
        f (Fin.last n) (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ i : Fin n, ∑ j : Fin (n + 1), f i.castSucc j) =
      (∑ i : Fin n, ∑ j : Fin n, f i.castSucc j.castSucc) +
        ∑ i : Fin n, f i.castSucc (Fin.last n) := by
    simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  have h2 : (∑ j : Fin (n + 1), f (Fin.last n) j) =
      (∑ j : Fin n, f (Fin.last n) j.castSucc) + f (Fin.last n) (Fin.last n) :=
    Fin.sum_univ_castSucc _
  rw [h1, h2]
  abel

/-- Toeplitz double-sum identity for geometric powers $r^{|i - j|}$:
$\sum_{i=0}^{n-1} \sum_{j=0}^{n-1} r^{|i - j|} = n + 2 \sum_{h=1}^{n-1} (n - h) r^h$. -/
theorem sum_pow_natAbs_eq (r : ℝ) (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j)) =
      (n : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * r ^ h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_fin_succ_double_far1 (fun i j ↦ r ^ Int.natAbs ((i : ℤ) - j))]
    have hdiag :
        Int.natAbs (((Fin.last n : Fin (n + 1)) : ℤ) - (Fin.last n : Fin (n + 1))) = 0 := by
      simp
    have hcol : (∑ i : Fin n, r ^ Int.natAbs (((i.castSucc : Fin (n + 1)) : ℤ) -
        (Fin.last n : Fin (n + 1)))) = ∑ h ∈ Finset.Ico 1 (n + 1), r ^ h := by
      have hid : ∀ i : Fin n, Int.natAbs (((i.castSucc : Fin (n + 1)) : ℤ) -
          (Fin.last n : Fin (n + 1))) = n - i := fun i ↦ by
        simp only [Fin.val_castSucc, Fin.val_last]
        omega
      simp_rw [hid]
      refine Finset.sum_bij (fun (i : Fin n) _ ↦ n - i)
        (fun i _ ↦ Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
        (fun h hh ↦ ⟨⟨n - h, by rw [Finset.mem_Ico] at hh; omega⟩, Finset.mem_univ _, by
          dsimp; rw [Finset.mem_Ico] at hh; omega⟩)
        (fun _ _ ↦ rfl)
    have hrow : (∑ j : Fin n, r ^ Int.natAbs (((Fin.last n : Fin (n + 1)) : ℤ) -
        (j.castSucc : Fin (n + 1)))) = ∑ h ∈ Finset.Ico 1 (n + 1), r ^ h := by
      have hsymm : ∀ j : Fin n,
          Int.natAbs (((Fin.last n : Fin (n + 1)) : ℤ) - (j.castSucc : Fin (n + 1))) =
            Int.natAbs (((j.castSucc : Fin (n + 1)) : ℤ) - (Fin.last n : Fin (n + 1))) :=
        fun j ↦ by rw [← Int.natAbs_neg]; ring_nf
      simp_rw [hsymm]
      exact hcol
    rw [hdiag, pow_zero, hcol, hrow]
    have hcast : (∑ i : Fin n, ∑ j : Fin n,
        r ^ Int.natAbs (((i.castSucc : Fin (n + 1)) : ℤ) - (j.castSucc : Fin (n + 1)))) =
        (n : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * r ^ h := by
      simpa using ih
    rw [hcast]
    have hsplit : (∑ h ∈ Finset.Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - h) * r ^ h) =
        (∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * r ^ h) + ∑ h ∈ Finset.Ico 1 (n + 1), r ^ h := by
      rcases n with _ | n
      · simp
      · have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
          ext h; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h1 : (((n + 1 + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * r ^ (n + 1) = r ^ (n + 1) := by
          push_cast; ring
        have h2 : (∑ x ∈ Finset.Ico 1 (n + 1), ((((n + 1 + 1 : ℕ) : ℝ) - x) * r ^ x)) =
            (∑ x ∈ Finset.Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - x) * r ^ x) +
              ∑ x ∈ Finset.Ico 1 (n + 1), r ^ x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          push_cast; ring
        rw [h1, h2]
        ring
    rw [hsplit]
    push_cast
    ring

/-- Lower and upper bounds on the Toeplitz double sum $n \le \sum_{i,j} r^{|i - j|} \le n^2$
for $0 \le r \le 1$. -/
theorem card_le_sum_pow_natAbs_and_le_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    (n : ℝ) ≤ (∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j)) ∧
      (∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j)) ≤ (n : ℝ) ^ 2 := by
  constructor
  · rw [sum_pow_natAbs_eq]
    have hnn : 0 ≤ ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * r ^ h :=
      Finset.sum_nonneg fun h hh ↦ by
        rw [Finset.mem_Ico] at hh
        exact mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hh.2.le)) (pow_nonneg hr0 h)
    linarith
  · calc (∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j))
        ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hr0 hr1
      _ = (n : ℝ) ^ 2 := by simp [sq]

/-- Bounds $1 \le \mathrm{ESS}_k \le n$ for the marginal $\mathrm{AR}(1)$ effective sample size
whenever $0 < n$ and $0 \le r \le 1$. -/
theorem marginalAR1ESS_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {n : ℕ} (hn : 0 < n) :
    1 ≤ marginalAR1ESS r n ∧ marginalAR1ESS r n ≤ n := by
  obtain ⟨hlo, hhi⟩ := card_le_sum_pow_natAbs_and_le_sq hr0 hr1 n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j) := hn_pos.trans_le hlo
  rw [marginalAR1ESS_apply, ← div_eq_mul_inv]
  refine ⟨(one_le_div hS_pos).2 hhi, (div_le_iff₀ hS_pos).2 ?_⟩
  calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := by ring
    _ ≤ (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, r ^ Int.natAbs ((i : ℤ) - j) :=
        mul_le_mul_of_nonneg_left hlo hn_pos.le

/-- Functional effective sample size for a stationary $\mathrm{FAR}(1)$ time series observed at $n$
consecutive unit-spaced steps $t = 0, 1, \dots, n - 1$:
$\mathrm{ESS}_{\mathcal{F}} = \frac{n^2 \sigma_{\mathrm{tr}}(0)}
{\sum_{i=0}^{n-1} \sum_{j=0}^{n-1} \sigma_{\mathrm{tr}}(|i - j|)}$. -/
noncomputable def far1TemporalESS (lam eta : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * far1TraceCov lam eta 0 *
    (∑ i : Fin n, ∑ j : Fin n, far1TraceCov lam eta (Int.natAbs ((i : ℤ) - j)))⁻¹

/-- Definitional characterization of `far1TemporalESS`. -/
theorem far1TemporalESS_def (lam eta : ℕ → ℝ) (n : ℕ) :
    far1TemporalESS lam eta n =
      (n : ℝ) ^ 2 * far1TraceCov lam eta 0 *
        (∑ i : Fin n, ∑ j : Fin n, far1TraceCov lam eta (Int.natAbs ((i : ℤ) - j)))⁻¹ := by rfl

/-- Pointwise evaluation of `far1TemporalESS`. -/
@[simp, grind =]
theorem far1TemporalESS_apply (lam eta : ℕ → ℝ) (n : ℕ) :
    far1TemporalESS lam eta n =
      (n : ℝ) ^ 2 * far1TraceCov lam eta 0 *
        (∑ i : Fin n, ∑ j : Fin n, far1TraceCov lam eta (Int.natAbs ((i : ℤ) - j)))⁻¹ := by rfl

/-- Bridge theorem showing that `far1TemporalESS lam eta n` coincides with `functionalESSOfTraceCov`
evaluated on unit-spaced locations $s_i = i \in \mathbb{R}^1$ with trace-covariogram
$h \mapsto \sigma_{\mathrm{tr}}(\lfloor h \rfloor_+)$. -/
theorem far1TemporalESS_eq_functionalESSOfTraceCov (lam eta : ℕ → ℝ) (n : ℕ) :
    far1TemporalESS lam eta n =
      functionalESSOfTraceCov (fun h : ℝ ↦ far1TraceCov lam eta ⌊h⌋₊)
        (fun i : Fin n ↦ EuclideanSpace.single (0 : Fin 1) (i : ℝ)) := by
  simp only [far1TemporalESS_apply, functionalESSOfTraceCov_apply, Nat.floor_zero]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (i : ℝ) -
      EuclideanSpace.single (0 : Fin 1) (j : ℝ)‖ = |(i : ℝ) - j| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hfloor : ⌊|(i : ℝ) - j|⌋₊ = Int.natAbs ((i : ℤ) - j) := by
    have habs : |(i : ℝ) - j| = ((Int.natAbs ((i : ℤ) - j) : ℕ) : ℝ) := by
      simp [Int.cast_abs]
    rw [habs, Nat.floor_natCast]
  rw [hnorm, hfloor]

/-- Weighted harmonic mean representation for the $\mathrm{FAR}(1)$ functional effective sample
size:
$\mathrm{ESS}_{\mathcal{F}} = \left(\sum_{k=0}^\infty \frac{p_k}{\mathrm{ESS}_k}\right)^{-1}$,
where $p_k = \mathrm{far1Weight}\,\lambda\,\eta\,k$ and
$\mathrm{ESS}_k = \mathrm{marginalAR1ESS}\,(\lambda_k)\,n$. -/
theorem far1TemporalESS_eq_harmonicMean {lam eta : ℕ → ℝ} {M : ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) (hM : M < 1)
    (heta : Summable fun k : ℕ ↦ eta k ^ 2) (hpos : 0 < far1TraceCov lam eta 0)
    {n : ℕ} (hn : 0 < n) :
    far1TemporalESS lam eta n =
      (∑' k : ℕ, far1Weight lam eta k / marginalAR1ESS (lam k) n)⁻¹ := by
  have hsumm_h : ∀ h : ℕ, Summable fun k : ℕ ↦ lam k ^ h * far1ModalVar lam eta k :=
    summable_far1TraceCov hlam_nn hlam_le hM heta
  have hden_swap :
      (∑ i : Fin n, ∑ j : Fin n, far1TraceCov lam eta (Int.natAbs ((i : ℤ) - j))) =
        ∑' k : ℕ, far1ModalVar lam eta k *
          (∑ i : Fin n, ∑ j : Fin n, lam k ^ Int.natAbs ((i : ℤ) - j)) := by
    simp only [far1TraceCov_apply]
    simp_rw [← Summable.tsum_finsetSum (fun j _ ↦ hsumm_h _)]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ summable_sum fun j _ ↦ hsumm_h _)]
    refine tsum_congr fun k ↦ ?_
    simp_rw [mul_comm (lam k ^ _) (far1ModalVar lam eta k), ← Finset.mul_sum]
  have hterm : ∀ k : ℕ,
      far1Weight lam eta k / marginalAR1ESS (lam k) n =
        ((n : ℝ) ^ 2 * far1TraceCov lam eta 0)⁻¹ *
          (far1ModalVar lam eta k *
            (∑ i : Fin n, ∑ j : Fin n, lam k ^ Int.natAbs ((i : ℤ) - j))) := fun k ↦ by
    rw [far1Weight_apply, marginalAR1ESS_apply, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← hden_swap, far1TemporalESS_apply]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp [hn_ne, hpos.ne']

/-- Bounds $1 \le \mathrm{ESS}_{\mathcal{F}} \le n$ for the $\mathrm{FAR}(1)$ functional
effective sample size whenever $0 < n$, $0 \le \lambda_k \le M < 1$,
$\sum_{k=0}^\infty \eta_k^2 < \infty$, and $\sigma_{\mathrm{tr}}(0) > 0$. -/
theorem far1TemporalESS_bounds {lam eta : ℕ → ℝ} {M : ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) (hM : M < 1)
    (heta : Summable fun k : ℕ ↦ eta k ^ 2) (hpos : 0 < far1TraceCov lam eta 0)
    {n : ℕ} (hn : 0 < n) :
    1 ≤ far1TemporalESS lam eta n ∧ far1TemporalESS lam eta n ≤ n := by
  rw [far1TemporalESS_eq_functionalESSOfTraceCov]
  refine functionalESSOfTraceCov_bounds hn _ (by simpa using hpos) (fun h hh ↦ ?_) _
  have hnn : 0 ≤ far1TraceCov lam eta ⌊h⌋₊ :=
    far1TraceCov_nonneg hlam_nn (fun k ↦ (hlam_le k).trans hM.le) ⌊h⌋₊
  have hle : far1TraceCov lam eta ⌊h⌋₊ ≤ far1TraceCov lam eta 0 :=
    far1TraceCov_antitone hlam_nn hlam_le hM heta (Nat.zero_le ⌊h⌋₊)
  simpa only [far1TraceCov_apply, Nat.floor_zero] using ⟨hnn, hle⟩

/-- Reciprocal decomposition of `far1TemporalESS` into the white-noise baseline `1 / n` plus a
weighted sum of lag-`h` autocorrelation ratios `far1TraceCov lam eta h / far1TraceCov lam eta 0`
over `h ∈ Finset.Ico 1 n`. -/
theorem inv_far1TemporalESS_eq_sum_ratio {lam eta : ℕ → ℝ} {M : ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) (hM : M < 1)
    (heta : Summable fun k : ℕ ↦ eta k ^ 2) (hpos : 0 < far1TraceCov lam eta 0)
    {n : ℕ} (hn : 0 < n) :
    (far1TemporalESS lam eta n)⁻¹ =
      (n : ℝ)⁻¹ + 2 * ((n : ℝ) ^ 2)⁻¹ *
        ∑ h ∈ Finset.Ico 1 n,
          ((n : ℝ) - h) * (far1TraceCov lam eta h / far1TraceCov lam eta 0) := by
  have hsumm_h : ∀ h : ℕ, Summable fun k : ℕ ↦ lam k ^ h * far1ModalVar lam eta k :=
    summable_far1TraceCov hlam_nn hlam_le hM heta
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, far1TraceCov lam eta (Int.natAbs ((i : ℤ) - j))) =
        (n : ℝ) * far1TraceCov lam eta 0 +
          2 * ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * far1TraceCov lam eta h := by
    simp only [far1TraceCov_apply]
    simp_rw [← Summable.tsum_finsetSum (fun j _ ↦ hsumm_h _)]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ summable_sum fun j _ ↦ hsumm_h _)]
    have hinner : ∀ k : ℕ,
        (∑ i : Fin n, ∑ j : Fin n, lam k ^ Int.natAbs ((i : ℤ) - j) * far1ModalVar lam eta k) =
          (n : ℝ) * (lam k ^ 0 * far1ModalVar lam eta k) +
            2 * ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * (lam k ^ h * far1ModalVar lam eta k) :=
      fun k ↦ by
        simp_rw [← Finset.sum_mul]
        rw [sum_pow_natAbs_eq (lam k) n, add_mul, mul_assoc, Finset.sum_mul]
        congr 1
        · simp
        · exact congrArg (2 * ·) (Finset.sum_congr rfl fun h _ ↦ by ring)
    simp_rw [hinner]
    rw [Summable.tsum_add ((hsumm_h 0).mul_left _)
      ((summable_sum fun h _ ↦ (hsumm_h h).mul_left _).mul_left _),
      tsum_mul_left, tsum_mul_left]
    congr 2
    rw [Summable.tsum_finsetSum fun h _ ↦ (hsumm_h h).mul_left _]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [tsum_mul_left]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hσ_ne : far1TraceCov lam eta 0 ≠ 0 := hpos.ne'
  calc (far1TemporalESS lam eta n)⁻¹
      = ((n : ℝ) ^ 2 * far1TraceCov lam eta 0)⁻¹ *
          ((n : ℝ) * far1TraceCov lam eta 0 +
            2 * ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * far1TraceCov lam eta h) := by
          rw [far1TemporalESS_apply, hswap, mul_inv, inv_inv]
    _ = ((n : ℝ) ^ 2 * far1TraceCov lam eta 0)⁻¹ * ((n : ℝ) * far1TraceCov lam eta 0) +
          2 * ((n : ℝ) ^ 2)⁻¹ *
            ((far1TraceCov lam eta 0)⁻¹ *
              ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * far1TraceCov lam eta h) := by
          ring
    _ = (n : ℝ)⁻¹ + 2 * ((n : ℝ) ^ 2)⁻¹ *
          ∑ h ∈ Finset.Ico 1 n,
            ((n : ℝ) - h) * (far1TraceCov lam eta h / far1TraceCov lam eta 0) := by
          rw [Finset.mul_sum]
          have h1 : ((n : ℝ) ^ 2 * far1TraceCov lam eta 0)⁻¹ *
              ((n : ℝ) * far1TraceCov lam eta 0) = (n : ℝ)⁻¹ := by
            field_simp [hn_ne, hσ_ne]
          rw [h1]
          congr 2
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          ring

/-- Automatic square-summability $\sum_{k=0}^\infty \eta_k^2 < \infty$ of modal innovation
variances for any `FAR1Process`, via Parseval's identity in `FunctionalSpace`. -/
theorem FAR1Process.summable_eta_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) :
    Summable fun k : ℕ ↦ eta k ^ 2 := by
  have hofReal : ∀ k : ℕ,
      ENNReal.ofReal (eta k ^ 2) = ∫⁻ ω, ENNReal.ofReal (⟪proc.eps 1 ω, φ k⟫_ℝ ^ 2) ∂P := fun k ↦ by
    rw [← proc.eps_modal_var 0 k]
    exact ofReal_integral_eq_lintegral_ofReal
      (memLp_inner_const (proc.eps_memLp 1) (φ k)).integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  have hne_top : (∑' k : ℕ, ENNReal.ofReal (eta k ^ 2)) ≠ ⊤ := by
    simp_rw [hofReal, lintegral_tsum_enorm_sq_inner (proc.eps_memLp 1) φ]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hne_top).congr fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)

/-- End-to-end instantiation of the weighted harmonic mean identity and `[1, n]` bounds on the
explicit non-degenerate two-mode `FAR1Process` constructed in `exists_nondegenerate_far1Process`.
-/
theorem exists_nondegenerate_far1TemporalESS {n : ℕ} (hn : 0 < n) :
    ∃ (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam eta : ℕ → ℝ)
      (_ : FAR1Process unitIntervalMeas φ lam eta (1 / 2 : ℝ)),
      far1TemporalESS lam eta n =
        (∑' k : ℕ, far1Weight lam eta k / marginalAR1ESS (lam k) n)⁻¹ ∧
      1 ≤ far1TemporalESS lam eta n ∧ far1TemporalESS lam eta n ≤ n := by
  obtain ⟨φ, lam, eta, proc, hlam0, hlam1, heta0, _⟩ := exists_nondegenerate_far1Process
  have heta_sum : Summable fun k : ℕ ↦ eta k ^ 2 := proc.summable_eta_sq
  have hsumm0 : Summable fun k : ℕ ↦ lam k ^ 0 * far1ModalVar lam eta k :=
    summable_far1TraceCov proc.hlam_nn proc.hlam_le proc.hM_lt heta_sum 0
  have hpos : 0 < far1TraceCov lam eta 0 := by
    rw [far1TraceCov_apply]
    have h0_pos : 0 < lam 0 ^ 0 * far1ModalVar lam eta 0 := by
      rw [pow_zero, one_mul, far1ModalVar_apply, hlam0, heta0]
      norm_num
    exact h0_pos.trans_le (Summable.le_tsum hsumm0 0 fun k _ ↦
      mul_nonneg (pow_nonneg (proc.hlam_nn k) 0)
        (far1ModalVar_nonneg (proc.hlam_nn k) ((proc.hlam_le k).trans proc.hM_lt.le)))
  obtain ⟨hlo, hhi⟩ := far1TemporalESS_bounds proc.hlam_nn proc.hlam_le proc.hM_lt heta_sum hpos hn
  exact ⟨φ, lam, eta, proc,
    far1TemporalESS_eq_harmonicMean proc.hlam_nn proc.hlam_le proc.hM_lt heta_sum hpos hn,
    hlo, hhi⟩

end FAR1HarmonicMean

/-! ### Section 3.4: White-noise limit and parameter monotonicity for FAR(1) functional ESS -/

section FAR1ParameterSensitivity

/-- White-noise regime ($\lambda_k = 0$ for all $k \in \mathbb{N}$): when temporal
autocorrelation vanishes across all eigenmodes and $\sum_k \eta_k^2 > 0$,
$\mathrm{ESS}_{\mathcal{F}} = n$. -/
theorem far1TemporalESS_zero {eta : ℕ → ℝ} (heta : Summable fun k : ℕ ↦ eta k ^ 2)
    (hpos : 0 < ∑' k : ℕ, eta k ^ 2) {n : ℕ} (hn : 0 < n) :
    far1TemporalESS (fun _ ↦ 0) eta n = n := by
  have htr0 : far1TraceCov (fun _ ↦ 0) eta 0 = ∑' k : ℕ, eta k ^ 2 := by
    simp [far1TraceCov_apply, far1ModalVar_apply]
  have hinv := inv_far1TemporalESS_eq_sum_ratio (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) zero_lt_one
    heta (htr0.symm ▸ hpos) hn
  have hsum0 : (∑ h ∈ Finset.Ico 1 n,
      ((n : ℝ) - h) * (far1TraceCov (fun _ ↦ 0) eta h / far1TraceCov (fun _ ↦ 0) eta 0)) = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hh1 : 1 ≤ h := (Finset.mem_Ico.1 hh).1
    have htrh : far1TraceCov (fun _ ↦ 0) eta h = 0 := by
      simp [far1TraceCov_apply, zero_pow (Nat.ne_of_gt hh1)]
    rw [htrh, zero_div, mul_zero]
  rw [hsum0, mul_zero, add_zero] at hinv
  exact inv_inj.1 hinv

/-- White-noise limit as $\lambda_0 \to 0^+$ under geometric eigenvalue decay
$\lambda_k(\lambda_0) = \lambda_0^{k+1}$: for any square-summable innovation amplitudes $\eta$
with $\sum_k \eta_k^2 > 0$ and $n > 0$,
$\lim_{\lambda_0 \to 0^+} \mathrm{ESS}_{\mathcal{F}}(\lambda_0) = n$. -/
theorem tendsto_far1TemporalESS_geometric_zero {eta : ℕ → ℝ}
    (heta : Summable fun k : ℕ ↦ eta k ^ 2) (hpos : 0 < ∑' k : ℕ, eta k ^ 2)
    {n : ℕ} (hn : 0 < n) :
    Tendsto (fun lam₀ : ℝ ↦ far1TemporalESS (fun k ↦ lam₀ ^ (k + 1)) eta n)
      (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  have hinv_tendsto :
      Tendsto (fun lam₀ : ℝ ↦ (far1TemporalESS (fun k ↦ lam₀ ^ (k + 1)) eta n)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ)⁻¹)) := by
    have hev : ∀ᶠ lam₀ : ℝ in 𝓝[>] (0 : ℝ),
        (far1TemporalESS (fun k ↦ lam₀ ^ (k + 1)) eta n)⁻¹ =
          (n : ℝ)⁻¹ + 2 * ((n : ℝ) ^ 2)⁻¹ *
            ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) *
              (far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta h /
                far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta 0) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam₀ hlam₀
      have hnn : ∀ k, 0 ≤ lam₀ ^ (k + 1) := fun k ↦ pow_nonneg hlam₀.1.le _
      have hle : ∀ k, lam₀ ^ (k + 1) ≤ (1 / 2 : ℝ) := fun k ↦
        (pow_le_pow_of_le_one hlam₀.1.le (by linarith [hlam₀.2] : lam₀ ≤ 1)
          (Nat.le_add_left 1 k)).trans ((pow_one lam₀).le.trans hlam₀.2.le)
      have hsumm0 := summable_far1TraceCov hnn hle (by norm_num : (1 / 2 : ℝ) < 1) heta 0
      have htr0_pos : 0 < far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta 0 := by
        refine lt_of_lt_of_le hpos ?_
        rw [far1TraceCov_apply]
        refine Summable.tsum_le_tsum (fun k ↦ ?_) heta hsumm0
        rw [pow_zero, one_mul, far1ModalVar_apply]
        have hden_pos : 0 < 1 - (lam₀ ^ (k + 1)) ^ 2 := by
          have := hnn k; have := hle k; nlinarith
        exact le_div_iff₀ hden_pos |>.2
          (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hnn k]))
      exact inv_far1TemporalESS_eq_sum_ratio hnn hle (by norm_num) heta htr0_pos hn
    rw [tendsto_congr' hev]
    suffices hsum_zero : Tendsto (fun lam₀ : ℝ ↦
        ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) *
          (far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta h /
            far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) by
      simpa using tendsto_const_nhds.add (hsum_zero.const_mul (2 * ((n : ℝ) ^ 2)⁻¹))
    let C : ℝ := ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h)
    have htop_lim : Tendsto (fun lam₀ : ℝ ↦ C * lam₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun lam₀ : ℝ ↦ C * lam₀) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
      (h := fun lam₀ ↦ C * lam₀) tendsto_const_nhds htop_lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam₀ hlam₀
      have hnn : ∀ k, 0 ≤ lam₀ ^ (k + 1) := fun k ↦ pow_nonneg hlam₀.1.le _
      have hle1 : ∀ k, lam₀ ^ (k + 1) ≤ 1 := fun k ↦
        pow_le_one₀ hlam₀.1.le (by linarith [hlam₀.2])
      refine Finset.sum_nonneg fun h hh ↦ mul_nonneg
        (sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_Ico.1 hh).2.le))
        (div_nonneg (far1TraceCov_nonneg hnn hle1 h) (far1TraceCov_nonneg hnn hle1 0))
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam₀ hlam₀
      have hnn : ∀ k, 0 ≤ lam₀ ^ (k + 1) := fun k ↦ pow_nonneg hlam₀.1.le _
      have hle : ∀ k, lam₀ ^ (k + 1) ≤ (1 / 2 : ℝ) := fun k ↦
        (pow_le_pow_of_le_one hlam₀.1.le (by linarith [hlam₀.2] : lam₀ ≤ 1)
          (Nat.le_add_left 1 k)).trans ((pow_one lam₀).le.trans hlam₀.2.le)
      have hsumm0 := summable_far1TraceCov hnn hle (by norm_num : (1 / 2 : ℝ) < 1) heta 0
      have htr0_pos : 0 < far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta 0 := by
        refine lt_of_lt_of_le hpos ?_
        rw [far1TraceCov_apply]
        refine Summable.tsum_le_tsum (fun k ↦ ?_) heta hsumm0
        rw [pow_zero, one_mul, far1ModalVar_apply]
        have hden_pos : 0 < 1 - (lam₀ ^ (k + 1)) ^ 2 := by
          have := hnn k; have := hle k; nlinarith
        exact le_div_iff₀ hden_pos |>.2
          (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hnn k]))
      calc ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) *
              (far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta h /
                far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta 0)
          ≤ ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) * lam₀ := by
            refine Finset.sum_le_sum fun h hh ↦ ?_
            have hh1 : 1 ≤ h := (Finset.mem_Ico.1 hh).1
            have hnh : 0 ≤ (n : ℝ) - h :=
              sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_Ico.1 hh).2.le)
            refine mul_le_mul_of_nonneg_left ((div_le_iff₀ htr0_pos).2 ?_) hnh
            have hstep : far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta h ≤
                lam₀ ^ h * far1TraceCov (fun k ↦ lam₀ ^ (k + 1)) eta 0 := by
              rw [far1TraceCov_apply, far1TraceCov_apply, ← tsum_mul_left]
              refine Summable.tsum_le_tsum (fun k ↦ ?_)
                (summable_far1TraceCov hnn hle (by norm_num) heta h) (hsumm0.mul_left (lam₀ ^ h))
              rw [pow_zero, one_mul, ← pow_mul]
              refine mul_le_mul_of_nonneg_right ?_
                (far1ModalVar_nonneg (hnn k) ((hle k).trans (by norm_num)))
              exact pow_le_pow_of_le_one hlam₀.1.le (by linarith [hlam₀.2])
                (by nlinarith : h ≤ (k + 1) * h)
            exact hstep.trans (mul_le_mul_of_nonneg_right
              ((pow_le_pow_of_le_one hlam₀.1.le (by linarith [hlam₀.2]) hh1).trans_eq
                (pow_one lam₀))
              htr0_pos.le)
        _ = C * lam₀ := (Finset.sum_mul _ _ _).symm
  simpa using hinv_tendsto.inv₀ (inv_ne_zero (Nat.cast_ne_zero.2 hn.ne'))

/-- Antitonicity of the marginal scalar $\mathrm{AR}(1)$ effective sample size
$r \mapsto \mathrm{ESS}_k(r, n)$ on $[0, 1]$ for $n > 0$. -/
theorem marginalAR1ESS_antiOn {n : ℕ} (hn : 0 < n) :
    AntitoneOn (fun r : ℝ ↦ marginalAR1ESS r n) (Set.Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only
  rw [marginalAR1ESS_apply, marginalAR1ESS_apply, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS1_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, r₁ ^ Int.natAbs ((i : ℤ) - j) :=
    hn_pos.trans_le (card_le_sum_pow_natAbs_and_le_sq hr₁.1 hr₁.2 n).1
  refine div_le_div_of_nonneg_left (sq_nonneg _) hS1_pos ?_
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ hr₁.1 hle _

/-- Strict antitonicity of the marginal scalar $\mathrm{AR}(1)$ effective sample size
$r \mapsto \mathrm{ESS}_k(r, n)$ on $[0, 1]$ whenever $2 \le n$. -/
theorem marginalAR1ESS_strictAntiOn {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (fun r : ℝ ↦ marginalAR1ESS r n) (Set.Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [marginalAR1ESS_apply, marginalAR1ESS_apply, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hS1_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, r₁ ^ Int.natAbs ((i : ℤ) - j) :=
    hn_pos.trans_le (card_le_sum_pow_natAbs_and_le_sq hr₁.1 hr₁.2 n).1
  refine div_lt_div_of_pos_left (sq_pos_of_pos hn_pos) hS1_pos ?_
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ hr₁.1 hlt.le _) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  refine Finset.sum_lt_sum (fun j _ ↦ pow_le_pow_left₀ hr₁.1 hlt.le _)
    ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  simpa using hlt

private lemma tsum_mul_lt_tsum_mul_of_mlrp {p q g : ℕ → ℝ}
    (hp_nn : ∀ k, 0 ≤ p k) (hq_nn : ∀ k, 0 ≤ q k)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hp_one : (∑' k : ℕ, p k) = 1) (hq_one : (∑' k : ℕ, q k) = 1)
    {B : ℝ} (hg_nn : ∀ k, 0 ≤ g k) (hg_le : ∀ k, g k ≤ B)
    (hmlrp : ∀ k j : ℕ, k ≤ j → q k * p j ≤ p k * q j)
    (hg_mono : Monotone g)
    {k₀ j₀ : ℕ}
    (hstrict_mlrp : q k₀ * p j₀ < p k₀ * q j₀) (hstrict_g : g k₀ < g j₀) :
    (∑' k : ℕ, p k * g k) < ∑' k : ℕ, q k * g k := by
  have hB_nn : 0 ≤ B := (hg_nn 0).trans (hg_le 0)
  have hpg_sum : Summable fun k : ℕ ↦ p k * g k :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (hp_nn k) (hg_nn k))
      (fun k ↦ mul_le_mul_of_nonneg_left (hg_le k) (hp_nn k)) (hp_sum.mul_right B)
  have hqg_sum : Summable fun k : ℕ ↦ q k * g k :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (hq_nn k) (hg_nn k))
      (fun k ↦ mul_le_mul_of_nonneg_left (hg_le k) (hq_nn k)) (hq_sum.mul_right B)
  have hprod1 : Summable fun x : ℕ × ℕ ↦ (q x.1 * g x.1) * p x.2 :=
    Summable.mul_of_nonneg hqg_sum hp_sum (fun k ↦ mul_nonneg (hq_nn k) (hg_nn k)) hp_nn
  have hprod2 : Summable fun x : ℕ × ℕ ↦ (p x.1 * g x.1) * q x.2 :=
    Summable.mul_of_nonneg hpg_sum hq_sum (fun k ↦ mul_nonneg (hp_nn k) (hg_nn k)) hq_nn
  have hdiff1 : (∑' k : ℕ, q k * g k) - (∑' k : ℕ, p k * g k) =
      ∑' x : ℕ × ℕ, (q x.1 * p x.2 - p x.1 * q x.2) * g x.1 := by
    have h1 : (∑' k : ℕ, q k * g k) =
        (∑' k : ℕ, q k * g k) * ∑' j : ℕ, p j := by rw [hp_one, mul_one]
    have h2 : (∑' k : ℕ, p k * g k) =
        (∑' k : ℕ, p k * g k) * ∑' j : ℕ, q j := by rw [hq_one, mul_one]
    rw [h1, h2, hqg_sum.tsum_mul_tsum hp_sum hprod1, hpg_sum.tsum_mul_tsum hq_sum hprod2,
      ← hprod1.tsum_sub hprod2]
    refine tsum_congr fun x ↦ ?_
    ring
  have hdiff2 : (∑' k : ℕ, q k * g k) - (∑' k : ℕ, p k * g k) =
      ∑' x : ℕ × ℕ, -(q x.1 * p x.2 - p x.1 * q x.2) * g x.2 := by
    rw [hdiff1, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun x ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  have hsumm_d1 : Summable fun x : ℕ × ℕ ↦ (q x.1 * p x.2 - p x.1 * q x.2) * g x.1 :=
    (hprod1.sub hprod2).congr fun x ↦ by ring
  have hsumm_d2 : Summable fun x : ℕ × ℕ ↦ -(q x.1 * p x.2 - p x.1 * q x.2) * g x.2 := by
    have heq : (fun x : ℕ × ℕ ↦ -(q x.1 * p x.2 - p x.1 * q x.2) * g x.2) =
        (fun x : ℕ × ℕ ↦ (q x.2 * p x.1 - p x.2 * q x.1) * g x.2) := funext fun x ↦ by ring
    rw [heq]
    exact (Equiv.prodComm ℕ ℕ).summable_iff.1 hsumm_d1
  have htwice : 2 * ((∑' k : ℕ, q k * g k) - (∑' k : ℕ, p k * g k)) =
      ∑' x : ℕ × ℕ, (q x.1 * p x.2 - p x.1 * q x.2) * (g x.1 - g x.2) := by
    calc 2 * ((∑' k : ℕ, q k * g k) - (∑' k : ℕ, p k * g k))
        = ((∑' k : ℕ, q k * g k) - (∑' k : ℕ, p k * g k)) +
            ((∑' k : ℕ, q k * g k) - (∑' k : ℕ, p k * g k)) := two_mul _
      _ = (∑' x : ℕ × ℕ, (q x.1 * p x.2 - p x.1 * q x.2) * g x.1) +
            ∑' x : ℕ × ℕ, -(q x.1 * p x.2 - p x.1 * q x.2) * g x.2 := by
          nth_rw 1 [hdiff1]; rw [hdiff2]
      _ = ∑' x : ℕ × ℕ, (q x.1 * p x.2 - p x.1 * q x.2) * (g x.1 - g x.2) := by
          rw [← hsumm_d1.tsum_add hsumm_d2]
          refine tsum_congr fun x ↦ ?_
          ring
  have hsumm_pair : Summable fun x : ℕ × ℕ ↦
      (q x.1 * p x.2 - p x.1 * q x.2) * (g x.1 - g x.2) :=
    (hsumm_d1.add hsumm_d2).congr fun x ↦ by ring
  have hpos_pair : 0 < ∑' x : ℕ × ℕ, (q x.1 * p x.2 - p x.1 * q x.2) * (g x.1 - g x.2) := by
    refine hsumm_pair.tsum_pos (fun x ↦ ?_) (k₀, j₀)
      (mul_pos_of_neg_of_neg (sub_neg.2 hstrict_mlrp) (sub_neg.2 hstrict_g))
    rcases le_total x.1 x.2 with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hmlrp x.1 x.2 hle))
        (sub_nonpos.2 (hg_mono hle))
    · have hswap : (q x.1 * p x.2 - p x.1 * q x.2) * (g x.1 - g x.2) =
          (q x.2 * p x.1 - p x.2 * q x.1) * (g x.2 - g x.1) := by ring
      rw [hswap]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hmlrp x.2 x.1 hge))
        (sub_nonpos.2 (hg_mono hge))
  linarith

private lemma tsum_mul_lt_tsum_mul_of_mlrp_anti {p q g : ℕ → ℝ}
    (hp_nn : ∀ k, 0 ≤ p k) (hq_nn : ∀ k, 0 ≤ q k)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hp_one : (∑' k : ℕ, p k) = 1) (hq_one : (∑' k : ℕ, q k) = 1)
    {B : ℝ} (hg_nn : ∀ k, 0 ≤ g k) (hg_le : ∀ k, g k ≤ B)
    (hmlrp : ∀ k j : ℕ, k ≤ j → q k * p j ≤ p k * q j)
    (hg_anti : Antitone g)
    {k₀ j₀ : ℕ}
    (hstrict_mlrp : q k₀ * p j₀ < p k₀ * q j₀) (hstrict_g : g j₀ < g k₀) :
    (∑' k : ℕ, q k * g k) < ∑' k : ℕ, p k * g k := by
  have hB_nn : 0 ≤ B := (hg_nn 0).trans (hg_le 0)
  have hpg_sum : Summable fun k : ℕ ↦ p k * g k :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (hp_nn k) (hg_nn k))
      (fun k ↦ mul_le_mul_of_nonneg_left (hg_le k) (hp_nn k)) (hp_sum.mul_right B)
  have hqg_sum : Summable fun k : ℕ ↦ q k * g k :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (hq_nn k) (hg_nn k))
      (fun k ↦ mul_le_mul_of_nonneg_left (hg_le k) (hq_nn k)) (hq_sum.mul_right B)
  have hp_sub : Summable fun k : ℕ ↦ p k * (B - g k) :=
    ((hp_sum.mul_right B).sub hpg_sum).congr fun k ↦ by ring
  have hq_sub : Summable fun k : ℕ ↦ q k * (B - g k) :=
    ((hq_sum.mul_right B).sub hqg_sum).congr fun k ↦ by ring
  have hlt := tsum_mul_lt_tsum_mul_of_mlrp hp_nn hq_nn hp_sum hq_sum hp_one hq_one
    (B := B) (fun k ↦ sub_nonneg.2 (hg_le k)) (fun k ↦ sub_le_self B (hg_nn k))
    hmlrp (fun _ _ hle ↦ sub_le_sub_left (hg_anti hle) B)
    (k₀ := k₀) (j₀ := j₀) hstrict_mlrp (sub_lt_sub_left hstrict_g B)
  have hp_eq : (∑' k : ℕ, p k * (B - g k)) = B - ∑' k : ℕ, p k * g k := by
    have h1 : (∑' k : ℕ, p k * (B - g k)) =
        (∑' k : ℕ, p k * B) - ∑' k : ℕ, p k * g k := by
      rw [← (hp_sum.mul_right B).tsum_sub hpg_sum]
      refine tsum_congr fun k ↦ ?_; ring
    rw [h1, tsum_mul_right, hp_one, one_mul]
  have hq_eq : (∑' k : ℕ, q k * (B - g k)) = B - ∑' k : ℕ, q k * g k := by
    have h1 : (∑' k : ℕ, q k * (B - g k)) =
        (∑' k : ℕ, q k * B) - ∑' k : ℕ, q k * g k := by
      rw [← (hq_sum.mul_right B).tsum_sub hqg_sum]
      refine tsum_congr fun k ↦ ?_; ring
    rw [h1, tsum_mul_right, hq_one, one_mul]
  linarith

private lemma one_sub_pow_cross_le {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (m d : ℕ) :
    (1 - v ^ m) * (1 - u ^ (m + d)) ≤ (1 - v ^ (m + d)) * (1 - u ^ m) := by
  have hu1 : u ≤ 1 := huv.trans hv1
  have hgu : 1 - u ^ m = (∑ i ∈ Finset.range m, u ^ i) * (1 - u) := by
    have h := geom_sum_mul u m; linarith
  have hgv : 1 - v ^ m = (∑ i ∈ Finset.range m, v ^ i) * (1 - v) := by
    have h := geom_sum_mul v m; linarith
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep1 : 1 - u ^ (m + (d + 1)) = (1 - u ^ (m + d)) + u ^ (m + d) * (1 - u) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    have hstep2 : 1 - v ^ (m + (d + 1)) = (1 - v ^ (m + d)) + v ^ (m + d) * (1 - v) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    rw [hstep1, hstep2, mul_add, add_mul]
    refine add_le_add ih ?_
    have hsum_le : (∑ i ∈ Finset.range m, v ^ i * u ^ (m + d)) ≤
        ∑ i ∈ Finset.range m, u ^ i * v ^ (m + d) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m + d := (Finset.mem_range.1 hi).le.trans (Nat.le_add_right m d)
      have hsplit : m + d = i + (m + d - i) := (Nat.add_sub_of_le him).symm
      rw [hsplit, pow_add, pow_add]
      calc v ^ i * (u ^ i * u ^ (m + d - i))
          = (u ^ i * v ^ i) * u ^ (m + d - i) := by ring
        _ ≤ (u ^ i * v ^ i) * v ^ (m + d - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huv _)
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg (hu0.trans huv) _))
        _ = u ^ i * (v ^ i * v ^ (m + d - i)) := by ring
    calc (1 - v ^ m) * (u ^ (m + d) * (1 - u))
        = (∑ i ∈ Finset.range m, v ^ i * u ^ (m + d)) * ((1 - v) * (1 - u)) := by
            rw [hgv, ← Finset.sum_mul]; ring
      _ ≤ (∑ i ∈ Finset.range m, u ^ i * v ^ (m + d)) * ((1 - v) * (1 - u)) :=
            mul_le_mul_of_nonneg_right hsum_le
              (mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hu1))
      _ = v ^ (m + d) * (1 - v) * (1 - u ^ m) := by
            rw [hgu, ← Finset.sum_mul]; ring

/-- Strict monotonicity of $\mathrm{ESS}_{\mathcal{F}}$ with respect to the innovation decay
parameter $\eta_0 \in (0, 1)$ when $\eta_k = \eta_0^{k+1}$ and $\lambda_k = (1/2)^{k+1}$
for $2 \le n$: slower innovation decay shifts weight toward higher-order eigenmodes with
weaker autocorrelation, strictly increasing $\mathrm{ESS}_{\mathcal{F}}$. -/
theorem far1TemporalESS_strictMono_geometric_eta {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn
      (fun eta₀ : ℝ ↦ far1TemporalESS (fun k ↦ (1 / 2 : ℝ) ^ (k + 1))
        (fun k ↦ eta₀ ^ (k + 1)) n)
      (Set.Ioo 0 1) := by
  intro a ha b hb hab
  let lam : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  let etaA : ℕ → ℝ := fun k ↦ a ^ (k + 1)
  let etaB : ℕ → ℝ := fun k ↦ b ^ (k + 1)
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ by positivity
  have hlam_le : ∀ k, lam k ≤ (1 / 2 : ℝ) := fun k ↦
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 k)).trans_eq (pow_one _)
  have hetaA_sum : Summable fun k : ℕ ↦ etaA k ^ 2 := by
    have heq : (fun k : ℕ ↦ etaA k ^ 2) = fun k ↦ a ^ 2 * (a ^ 2) ^ k := funext fun k ↦ by
      dsimp only [etaA]; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith [ha.1, ha.2])).mul_left _
  have hetaB_sum : Summable fun k : ℕ ↦ etaB k ^ 2 := by
    have heq : (fun k : ℕ ↦ etaB k ^ 2) = fun k ↦ b ^ 2 * (b ^ 2) ^ k := funext fun k ↦ by
      dsimp only [etaB]; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (sq_nonneg b) (by nlinarith [hb.1, hb.2])).mul_left _
  have htrA_pos : 0 < far1TraceCov lam etaA 0 := by
    rw [far1TraceCov_apply]
    have h0 : 0 < lam 0 ^ 0 * far1ModalVar lam etaA 0 := by
      rw [pow_zero, one_mul, far1ModalVar_apply]
      have hden : 0 < 1 - lam 0 ^ 2 := by dsimp [lam]; norm_num
      exact div_pos (sq_pos_of_pos (pow_pos ha.1 1)) hden
    exact h0.trans_le (Summable.le_tsum
      (summable_far1TraceCov hlam_nn hlam_le (by norm_num) hetaA_sum 0) 0 fun k _ ↦
        mul_nonneg (pow_nonneg (hlam_nn k) 0)
          (far1ModalVar_nonneg (hlam_nn k) ((hlam_le k).trans (by norm_num))))
  have htrB_pos : 0 < far1TraceCov lam etaB 0 := by
    rw [far1TraceCov_apply]
    have h0 : 0 < lam 0 ^ 0 * far1ModalVar lam etaB 0 := by
      rw [pow_zero, one_mul, far1ModalVar_apply]
      have hden : 0 < 1 - lam 0 ^ 2 := by dsimp [lam]; norm_num
      exact div_pos (sq_pos_of_pos (pow_pos hb.1 1)) hden
    exact h0.trans_le (Summable.le_tsum
      (summable_far1TraceCov hlam_nn hlam_le (by norm_num) hetaB_sum 0) 0 fun k _ ↦
        mul_nonneg (pow_nonneg (hlam_nn k) 0)
          (far1ModalVar_nonneg (hlam_nn k) ((hlam_le k).trans (by norm_num))))
  have hn_pos : 0 < n := by omega
  change far1TemporalESS lam etaA n < far1TemporalESS lam etaB n
  rw [far1TemporalESS_eq_harmonicMean hlam_nn hlam_le (by norm_num) hetaA_sum htrA_pos hn_pos,
    far1TemporalESS_eq_harmonicMean hlam_nn hlam_le (by norm_num) hetaB_sum htrB_pos hn_pos]
  let p : ℕ → ℝ := far1Weight lam etaA
  let q : ℕ → ℝ := far1Weight lam etaB
  let g : ℕ → ℝ := fun k ↦ (marginalAR1ESS (lam k) n)⁻¹
  have hp_sum : Summable p :=
    (summable_far1TraceCov hlam_nn hlam_le (by norm_num) hetaA_sum 0).mul_right
      (far1TraceCov lam etaA 0)⁻¹ |>.congr fun k ↦ by simp [p, far1Weight_apply]
  have hq_sum : Summable q :=
    (summable_far1TraceCov hlam_nn hlam_le (by norm_num) hetaB_sum 0).mul_right
      (far1TraceCov lam etaB 0)⁻¹ |>.congr fun k ↦ by simp [q, far1Weight_apply]
  have hg_anti : Antitone g := by
    intro k j hkj
    dsimp only [g]
    have hlam_kj : lam j ≤ lam k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hkj 1)
    have hbd := marginalAR1ESS_bounds (hlam_nn k) ((hlam_le k).trans (by norm_num)) hn_pos
    have hanti := marginalAR1ESS_antiOn hn_pos ⟨hlam_nn j, (hlam_le j).trans (by norm_num)⟩
      ⟨hlam_nn k, (hlam_le k).trans (by norm_num)⟩ hlam_kj
    dsimp only at hanti
    exact inv_anti₀ (zero_lt_one.trans_le hbd.1) hanti
  have hmlrp_step : ∀ k j : ℕ, k ≤ j →
      (etaB k ^ 2) * (etaA j ^ 2) ≤ (etaA k ^ 2) * (etaB j ^ 2) := fun k j hkj ↦ by
    dsimp only [etaA, etaB]
    have hpow : (b ^ (j - k)) ^ 2 ≥ (a ^ (j - k)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg ha.1.le _) (pow_le_pow_left₀ ha.1.le hab.le _) 2
    have hsplitA : a ^ (j + 1) = a ^ (k + 1) * a ^ (j - k) := by
      rw [← pow_add]; congr 1; omega
    have hsplitB : b ^ (j + 1) = b ^ (k + 1) * b ^ (j - k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplitA, hsplitB, mul_pow, mul_pow]
    calc (b ^ (k + 1)) ^ 2 * ((a ^ (k + 1)) ^ 2 * (a ^ (j - k)) ^ 2)
        = ((a ^ (k + 1)) ^ 2 * (b ^ (k + 1)) ^ 2) * (a ^ (j - k)) ^ 2 := by ring
      _ ≤ ((a ^ (k + 1)) ^ 2 * (b ^ (k + 1)) ^ 2) * (b ^ (j - k)) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (a ^ (k + 1)) ^ 2 * ((b ^ (k + 1)) ^ 2 * (b ^ (j - k)) ^ 2) := by ring
  have hlt_sum : (∑' k : ℕ, q k * g k) < ∑' k : ℕ, p k * g k := by
    refine tsum_mul_lt_tsum_mul_of_mlrp_anti
      (far1Weight_nonneg hlam_nn fun k ↦ (hlam_le k).trans (by norm_num))
      (far1Weight_nonneg hlam_nn fun k ↦ (hlam_le k).trans (by norm_num))
      hp_sum hq_sum (tsum_far1Weight_eq_one htrA_pos) (tsum_far1Weight_eq_one htrB_pos)
      (B := 1)
      (fun k ↦ inv_nonneg.2 (zero_le_one.trans
        (marginalAR1ESS_bounds (hlam_nn k) ((hlam_le k).trans (by norm_num)) hn_pos).1))
      (fun k ↦ inv_le_one_of_one_le₀
        (marginalAR1ESS_bounds (hlam_nn k) ((hlam_le k).trans (by norm_num)) hn_pos).1)
      (fun k j hkj ↦ by
        simp only [p, q, far1Weight_apply, far1ModalVar_apply]
        have hden_k : 0 < 1 - lam k ^ 2 := by have := hlam_nn k; have := hlam_le k; nlinarith
        have hden_j : 0 < 1 - lam j ^ 2 := by have := hlam_nn j; have := hlam_le j; nlinarith
        have hbase := hmlrp_step k j hkj
        have hfrac : etaB k ^ 2 / (1 - lam k ^ 2) * (etaA j ^ 2 / (1 - lam j ^ 2)) ≤
            etaA k ^ 2 / (1 - lam k ^ 2) * (etaB j ^ 2 / (1 - lam j ^ 2)) := by
          rw [div_mul_div_comm, div_mul_div_comm]
          exact div_le_div_of_nonneg_right hbase (mul_pos hden_k hden_j).le
        have hinv_nn : 0 ≤ (far1TraceCov lam etaA 0)⁻¹ * (far1TraceCov lam etaB 0)⁻¹ :=
          mul_nonneg (inv_nonneg.2 htrA_pos.le) (inv_nonneg.2 htrB_pos.le)
        calc etaB k ^ 2 / (1 - lam k ^ 2) * (far1TraceCov lam etaB 0)⁻¹ *
              (etaA j ^ 2 / (1 - lam j ^ 2) * (far1TraceCov lam etaA 0)⁻¹)
            = (etaB k ^ 2 / (1 - lam k ^ 2) * (etaA j ^ 2 / (1 - lam j ^ 2))) *
                ((far1TraceCov lam etaA 0)⁻¹ * (far1TraceCov lam etaB 0)⁻¹) := by ring
          _ ≤ (etaA k ^ 2 / (1 - lam k ^ 2) * (etaB j ^ 2 / (1 - lam j ^ 2))) *
                ((far1TraceCov lam etaA 0)⁻¹ * (far1TraceCov lam etaB 0)⁻¹) :=
              mul_le_mul_of_nonneg_right hfrac hinv_nn
          _ = etaA k ^ 2 / (1 - lam k ^ 2) * (far1TraceCov lam etaA 0)⁻¹ *
                (etaB j ^ 2 / (1 - lam j ^ 2) * (far1TraceCov lam etaB 0)⁻¹) := by ring)
      hg_anti (k₀ := 0) (j₀ := 1)
      (by
        simp only [p, q, far1Weight_apply, far1ModalVar_apply, etaA, etaB, lam]
        have hden0 : (0 : ℝ) < 1 - ((1 / 2 : ℝ) ^ 1) ^ 2 := by norm_num
        have hden1 : (0 : ℝ) < 1 - ((1 / 2 : ℝ) ^ 2) ^ 2 := by norm_num
        have hstrict_base : (b ^ 1) ^ 2 * (a ^ 2) ^ 2 < (a ^ 1) ^ 2 * (b ^ 2) ^ 2 := by
          have hab2 : a ^ 2 < b ^ 2 := sq_lt_sq.2 (by
            rw [abs_of_pos ha.1, abs_of_pos hb.1]; exact hab)
          have hpos2 : 0 < a ^ 2 * b ^ 2 := mul_pos (sq_pos_of_pos ha.1) (sq_pos_of_pos hb.1)
          calc (b ^ 1) ^ 2 * (a ^ 2) ^ 2 = (a ^ 2 * b ^ 2) * a ^ 2 := by ring
            _ < (a ^ 2 * b ^ 2) * b ^ 2 := mul_lt_mul_of_pos_left hab2 hpos2
            _ = (a ^ 1) ^ 2 * (b ^ 2) ^ 2 := by ring
        have hinv_pos : 0 < (far1TraceCov lam etaA 0)⁻¹ * (far1TraceCov lam etaB 0)⁻¹ :=
          mul_pos (inv_pos.2 htrA_pos) (inv_pos.2 htrB_pos)
        calc (b ^ 1) ^ 2 / (1 - ((1 / 2 : ℝ) ^ 1) ^ 2) * (far1TraceCov lam etaB 0)⁻¹ *
              ((a ^ 2) ^ 2 / (1 - ((1 / 2 : ℝ) ^ 2) ^ 2) * (far1TraceCov lam etaA 0)⁻¹)
            = ((b ^ 1) ^ 2 * (a ^ 2) ^ 2) /
                ((1 - ((1 / 2 : ℝ) ^ 1) ^ 2) * (1 - ((1 / 2 : ℝ) ^ 2) ^ 2)) *
                ((far1TraceCov lam etaA 0)⁻¹ * (far1TraceCov lam etaB 0)⁻¹) := by ring
          _ < ((a ^ 1) ^ 2 * (b ^ 2) ^ 2) /
                ((1 - ((1 / 2 : ℝ) ^ 1) ^ 2) * (1 - ((1 / 2 : ℝ) ^ 2) ^ 2)) *
                ((far1TraceCov lam etaA 0)⁻¹ * (far1TraceCov lam etaB 0)⁻¹) :=
              mul_lt_mul_of_pos_right
                (div_lt_div_of_pos_right hstrict_base (mul_pos hden0 hden1)) hinv_pos
          _ = (a ^ 1) ^ 2 / (1 - ((1 / 2 : ℝ) ^ 1) ^ 2) * (far1TraceCov lam etaA 0)⁻¹ *
                ((b ^ 2) ^ 2 / (1 - ((1 / 2 : ℝ) ^ 2) ^ 2) * (far1TraceCov lam etaB 0)⁻¹) := by
              ring)
      (by
        dsimp only [g, lam]
        have hbd0 := marginalAR1ESS_bounds (by positivity)
          (by norm_num : (1 / 2 : ℝ) ^ 1 ≤ 1) hn_pos
        have hstrict := marginalAR1ESS_strictAntiOn hn ⟨by positivity, by norm_num⟩
          ⟨by positivity, by norm_num⟩ (by norm_num : (1 / 2 : ℝ) ^ 2 < (1 / 2 : ℝ) ^ 1)
        dsimp only at hstrict
        exact inv_strictAnti₀ (zero_lt_one.trans_le hbd0.1) hstrict)
  have hsumB_pos : 0 < ∑' k : ℕ, q k * g k := by
    have hq_g_sum : Summable fun k : ℕ ↦ q k * g k :=
      .of_nonneg_of_le (fun k ↦ mul_nonneg (far1Weight_nonneg hlam_nn
          (fun r ↦ (hlam_le r).trans (by norm_num)) k)
        (inv_nonneg.2 (zero_le_one.trans
          (marginalAR1ESS_bounds (hlam_nn k) ((hlam_le k).trans (by norm_num)) hn_pos).1)))
        (fun k ↦ mul_le_of_le_one_right (far1Weight_nonneg hlam_nn
          (fun r ↦ (hlam_le r).trans (by norm_num)) k)
          (inv_le_one_of_one_le₀
            (marginalAR1ESS_bounds (hlam_nn k) ((hlam_le k).trans (by norm_num)) hn_pos).1)) hq_sum
    refine hq_g_sum.tsum_pos (fun k ↦ mul_nonneg (far1Weight_nonneg hlam_nn
        (fun r ↦ (hlam_le r).trans (by norm_num)) k)
      (inv_nonneg.2 (zero_le_one.trans
        (marginalAR1ESS_bounds (hlam_nn k) ((hlam_le k).trans (by norm_num)) hn_pos).1))) 0 ?_
    refine mul_pos ?_ (inv_pos.2 (zero_lt_one.trans_le
      (marginalAR1ESS_bounds (hlam_nn 0) ((hlam_le 0).trans (by norm_num)) hn_pos).1))
    simp only [q, far1Weight_apply, far1ModalVar_apply, lam, etaB]
    exact mul_pos (div_pos (sq_pos_of_pos (pow_pos hb.1 1)) (by norm_num)) (inv_pos.2 htrB_pos)
  simpa [p, q, g, div_eq_mul_inv] using inv_strictAnti₀ hsumB_pos hlt_sum

/-- Strict antitonicity of $\mathrm{ESS}_{\mathcal{F}}$ with respect to the autocorrelation decay
parameter $\lambda_0 \in (0, 1)$ when $\lambda_k = \lambda_0^{k+1}$ and $\eta_k = (1/2)^{k+1}$
for $2 \le n$: stronger autocorrelation across eigenmodes strictly reduces
$\mathrm{ESS}_{\mathcal{F}}$. -/
theorem far1TemporalESS_strictAnti_geometric_lam {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn
      (fun lam₀ : ℝ ↦ far1TemporalESS (fun k ↦ lam₀ ^ (k + 1))
        (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) n)
      (Set.Ioo 0 1) := by
  intro a ha b hb hab
  let lamA : ℕ → ℝ := fun k ↦ a ^ (k + 1)
  let lamB : ℕ → ℝ := fun k ↦ b ^ (k + 1)
  let eta : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hlamA_nn : ∀ k, 0 ≤ lamA k := fun k ↦ pow_nonneg ha.1.le _
  have hlamB_nn : ∀ k, 0 ≤ lamB k := fun k ↦ pow_nonneg hb.1.le _
  have hlamA_le : ∀ k, lamA k ≤ a := fun k ↦
    (pow_le_pow_of_le_one ha.1.le ha.2.le (Nat.le_add_left 1 k)).trans_eq (pow_one a)
  have hlamB_le : ∀ k, lamB k ≤ b := fun k ↦
    (pow_le_pow_of_le_one hb.1.le hb.2.le (Nat.le_add_left 1 k)).trans_eq (pow_one b)
  have heta_sum : Summable fun k : ℕ ↦ eta k ^ 2 := by
    have heq : (fun k : ℕ ↦ eta k ^ 2) = fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := funext fun k ↦ by
      dsimp only [eta]; rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ']; norm_num
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htrA_pos : 0 < far1TraceCov lamA eta 0 := by
    rw [far1TraceCov_apply]
    have h0 : 0 < lamA 0 ^ 0 * far1ModalVar lamA eta 0 := by
      rw [pow_zero, one_mul, far1ModalVar_apply]
      have hden : 0 < 1 - lamA 0 ^ 2 := by have := hlamA_nn 0; have := hlamA_le 0; nlinarith [ha.2]
      exact div_pos (by dsimp [eta]; positivity) hden
    exact h0.trans_le (Summable.le_tsum (summable_far1TraceCov hlamA_nn hlamA_le ha.2 heta_sum 0) 0
      fun k _ ↦ mul_nonneg (pow_nonneg (hlamA_nn k) 0)
        (far1ModalVar_nonneg (hlamA_nn k) ((hlamA_le k).trans ha.2.le)))
  have htrB_pos : 0 < far1TraceCov lamB eta 0 := by
    rw [far1TraceCov_apply]
    have h0 : 0 < lamB 0 ^ 0 * far1ModalVar lamB eta 0 := by
      rw [pow_zero, one_mul, far1ModalVar_apply]
      have hden : 0 < 1 - lamB 0 ^ 2 := by have := hlamB_nn 0; have := hlamB_le 0; nlinarith [hb.2]
      exact div_pos (by dsimp [eta]; positivity) hden
    exact h0.trans_le (Summable.le_tsum (summable_far1TraceCov hlamB_nn hlamB_le hb.2 heta_sum 0) 0
      fun k _ ↦ mul_nonneg (pow_nonneg (hlamB_nn k) 0)
        (far1ModalVar_nonneg (hlamB_nn k) ((hlamB_le k).trans hb.2.le)))
  have hn_pos : 0 < n := by omega
  change far1TemporalESS lamB eta n < far1TemporalESS lamA eta n
  rw [far1TemporalESS_eq_harmonicMean hlamA_nn hlamA_le ha.2 heta_sum htrA_pos hn_pos,
    far1TemporalESS_eq_harmonicMean hlamB_nn hlamB_le hb.2 heta_sum htrB_pos hn_pos]
  let p : ℕ → ℝ := far1Weight lamA eta
  let q : ℕ → ℝ := far1Weight lamB eta
  let gA : ℕ → ℝ := fun k ↦ (marginalAR1ESS (lamA k) n)⁻¹
  let gB : ℕ → ℝ := fun k ↦ (marginalAR1ESS (lamB k) n)⁻¹
  have hp_sum : Summable p :=
    (summable_far1TraceCov hlamA_nn hlamA_le ha.2 heta_sum 0).mul_right
      (far1TraceCov lamA eta 0)⁻¹ |>.congr fun k ↦ by simp [p, far1Weight_apply]
  have hq_sum : Summable q :=
    (summable_far1TraceCov hlamB_nn hlamB_le hb.2 heta_sum 0).mul_right
      (far1TraceCov lamB eta 0)⁻¹ |>.congr fun k ↦ by simp [q, far1Weight_apply]
  have hgA_anti : Antitone gA := by
    intro k j hkj
    dsimp only [gA]
    have hlam_kj : lamA j ≤ lamA k :=
      pow_le_pow_of_le_one ha.1.le ha.2.le (Nat.add_le_add_right hkj 1)
    have hbd := marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos
    have hanti := marginalAR1ESS_antiOn hn_pos ⟨hlamA_nn j, (hlamA_le j).trans ha.2.le⟩
      ⟨hlamA_nn k, (hlamA_le k).trans ha.2.le⟩ hlam_kj
    dsimp only at hanti
    exact inv_anti₀ (zero_lt_one.trans_le hbd.1) hanti
  have hmlrp_step : ∀ k j : ℕ, k ≤ j →
      (1 - lamB k ^ 2) * (1 - lamA j ^ 2) ≤ (1 - lamB j ^ 2) * (1 - lamA k ^ 2) := by
    intro k j hkj
    dsimp only [lamA, lamB]
    have hj_eq : j + 1 = (k + 1) + (j - k) := by omega
    rw [hj_eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm (k + 1) 2, mul_comm ((k + 1) + (j - k)) 2, pow_mul, pow_mul, pow_mul, pow_mul]
    exact one_sub_pow_cross_le (sq_nonneg a)
      (pow_le_pow_left₀ ha.1.le hab.le 2) (by nlinarith [hb.1, hb.2]) (k + 1) (j - k)
  have hlt1 : (∑' k : ℕ, p k * gA k) < ∑' k : ℕ, q k * gA k := by
    refine tsum_mul_lt_tsum_mul_of_mlrp_anti
      (far1Weight_nonneg hlamB_nn fun k ↦ (hlamB_le k).trans hb.2.le)
      (far1Weight_nonneg hlamA_nn fun k ↦ (hlamA_le k).trans ha.2.le)
      hq_sum hp_sum (tsum_far1Weight_eq_one htrB_pos) (tsum_far1Weight_eq_one htrA_pos)
      (B := 1)
      (fun k ↦ inv_nonneg.2 (zero_le_one.trans
        (marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos).1))
      (fun k ↦ inv_le_one_of_one_le₀
        (marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos).1)
      (fun k j hkj ↦ by
        simp only [p, q, far1Weight_apply, far1ModalVar_apply]
        have hdenA_k : 0 < 1 - lamA k ^ 2 := by
          have := hlamA_nn k; have := hlamA_le k; nlinarith [ha.2]
        have hdenA_j : 0 < 1 - lamA j ^ 2 := by
          have := hlamA_nn j; have := hlamA_le j; nlinarith [ha.2]
        have hdenB_k : 0 < 1 - lamB k ^ 2 := by
          have := hlamB_nn k; have := hlamB_le k; nlinarith [hb.2]
        have hdenB_j : 0 < 1 - lamB j ^ 2 := by
          have := hlamB_nn j; have := hlamB_le j; nlinarith [hb.2]
        have hbase := hmlrp_step k j hkj
        have hfrac : eta k ^ 2 / (1 - lamA k ^ 2) * (eta j ^ 2 / (1 - lamB j ^ 2)) ≤
            eta k ^ 2 / (1 - lamB k ^ 2) * (eta j ^ 2 / (1 - lamA j ^ 2)) := by
          rw [div_mul_div_comm, div_mul_div_comm]
          refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_pos hdenB_k hdenA_j) ?_
          linarith
        have hinv_nn : 0 ≤ (far1TraceCov lamA eta 0)⁻¹ * (far1TraceCov lamB eta 0)⁻¹ :=
          mul_nonneg (inv_nonneg.2 htrA_pos.le) (inv_nonneg.2 htrB_pos.le)
        calc eta k ^ 2 / (1 - lamA k ^ 2) * (far1TraceCov lamA eta 0)⁻¹ *
              (eta j ^ 2 / (1 - lamB j ^ 2) * (far1TraceCov lamB eta 0)⁻¹)
            = (eta k ^ 2 / (1 - lamA k ^ 2) * (eta j ^ 2 / (1 - lamB j ^ 2))) *
                ((far1TraceCov lamA eta 0)⁻¹ * (far1TraceCov lamB eta 0)⁻¹) := by ring
          _ ≤ (eta k ^ 2 / (1 - lamB k ^ 2) * (eta j ^ 2 / (1 - lamA j ^ 2))) *
                ((far1TraceCov lamA eta 0)⁻¹ * (far1TraceCov lamB eta 0)⁻¹) :=
              mul_le_mul_of_nonneg_right hfrac hinv_nn
          _ = eta k ^ 2 / (1 - lamB k ^ 2) * (far1TraceCov lamB eta 0)⁻¹ *
                (eta j ^ 2 / (1 - lamA j ^ 2) * (far1TraceCov lamA eta 0)⁻¹) := by ring)
      hgA_anti (k₀ := 0) (j₀ := 1)
      (by
        simp only [p, q, far1Weight_apply, far1ModalVar_apply]
        have hdenA0 : 0 < 1 - lamA 0 ^ 2 := by
          have := hlamA_nn 0; have := hlamA_le 0; nlinarith [ha.2]
        have hdenA1 : 0 < 1 - lamA 1 ^ 2 := by
          have := hlamA_nn 1; have := hlamA_le 1; nlinarith [ha.2]
        have hdenB0 : 0 < 1 - lamB 0 ^ 2 := by
          have := hlamB_nn 0; have := hlamB_le 0; nlinarith [hb.2]
        have hdenB1 : 0 < 1 - lamB 1 ^ 2 := by
          have := hlamB_nn 1; have := hlamB_le 1; nlinarith [hb.2]
        have hstrict_base : (1 - lamB 0 ^ 2) * (1 - lamA 1 ^ 2) <
            (1 - lamA 0 ^ 2) * (1 - lamB 1 ^ 2) := by
          dsimp only [lamA, lamB]
          have ha2_lt_b2 : a ^ 2 < b ^ 2 := sq_lt_sq.2 (by
            rw [abs_of_pos ha.1, abs_of_pos hb.1]; exact hab)
          have hpos_ab : 0 < b ^ 2 - a ^ 2 := sub_pos.2 ha2_lt_b2
          have h1a : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
          have h1b : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
          have hdiff : ((1 - (a ^ (0 + 1)) ^ 2) * (1 - (b ^ (1 + 1)) ^ 2)) -
              ((1 - (b ^ (0 + 1)) ^ 2) * (1 - (a ^ (1 + 1)) ^ 2)) =
              (b ^ 2 - a ^ 2) * (1 - a ^ 2) * (1 - b ^ 2) := by ring
          linarith [mul_pos (mul_pos hpos_ab h1a) h1b]
        have heta01_pos : 0 < eta 0 ^ 2 * eta 1 ^ 2 := by dsimp [eta]; positivity
        have hinv_pos : 0 < (far1TraceCov lamA eta 0)⁻¹ * (far1TraceCov lamB eta 0)⁻¹ :=
          mul_pos (inv_pos.2 htrA_pos) (inv_pos.2 htrB_pos)
        have hfrac_lt : eta 0 ^ 2 / (1 - lamA 0 ^ 2) * (eta 1 ^ 2 / (1 - lamB 1 ^ 2)) <
            eta 0 ^ 2 / (1 - lamB 0 ^ 2) * (eta 1 ^ 2 / (1 - lamA 1 ^ 2)) := by
          rw [div_mul_div_comm, div_mul_div_comm]
          exact div_lt_div_of_pos_left heta01_pos (mul_pos hdenB0 hdenA1) hstrict_base
        calc eta 0 ^ 2 / (1 - lamA 0 ^ 2) * (far1TraceCov lamA eta 0)⁻¹ *
              (eta 1 ^ 2 / (1 - lamB 1 ^ 2) * (far1TraceCov lamB eta 0)⁻¹)
            = (eta 0 ^ 2 / (1 - lamA 0 ^ 2) * (eta 1 ^ 2 / (1 - lamB 1 ^ 2))) *
                ((far1TraceCov lamA eta 0)⁻¹ * (far1TraceCov lamB eta 0)⁻¹) := by ring
          _ < (eta 0 ^ 2 / (1 - lamB 0 ^ 2) * (eta 1 ^ 2 / (1 - lamA 1 ^ 2))) *
                ((far1TraceCov lamA eta 0)⁻¹ * (far1TraceCov lamB eta 0)⁻¹) :=
              mul_lt_mul_of_pos_right hfrac_lt hinv_pos
          _ = eta 0 ^ 2 / (1 - lamB 0 ^ 2) * (far1TraceCov lamB eta 0)⁻¹ *
                (eta 1 ^ 2 / (1 - lamA 1 ^ 2) * (far1TraceCov lamA eta 0)⁻¹) := by ring)
      (by
        dsimp only [gA, lamA]
        have hbd0 := marginalAR1ESS_bounds (pow_nonneg ha.1.le 1)
          (pow_le_one₀ ha.1.le ha.2.le) hn_pos
        have hstrict := marginalAR1ESS_strictAntiOn hn
          ⟨pow_nonneg ha.1.le 2, pow_le_one₀ ha.1.le ha.2.le⟩
          ⟨pow_nonneg ha.1.le 1, pow_le_one₀ ha.1.le ha.2.le⟩
          (pow_lt_pow_right_of_lt_one₀ ha.1 ha.2 one_lt_two)
        dsimp only at hstrict
        exact inv_strictAnti₀ (zero_lt_one.trans_le hbd0.1) hstrict)
  have hle2 : (∑' k : ℕ, q k * gA k) ≤ ∑' k : ℕ, q k * gB k := by
    have hqA_sum : Summable fun k : ℕ ↦ q k * gA k :=
      .of_nonneg_of_le (fun k ↦ mul_nonneg (far1Weight_nonneg hlamB_nn
          (fun r ↦ (hlamB_le r).trans hb.2.le) k)
        (inv_nonneg.2 (zero_le_one.trans
          (marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos).1)))
        (fun k ↦ mul_le_of_le_one_right (far1Weight_nonneg hlamB_nn
          (fun r ↦ (hlamB_le r).trans hb.2.le) k)
          (inv_le_one_of_one_le₀
            (marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos).1)) hq_sum
    have hqB_sum : Summable fun k : ℕ ↦ q k * gB k :=
      .of_nonneg_of_le (fun k ↦ mul_nonneg (far1Weight_nonneg hlamB_nn
          (fun r ↦ (hlamB_le r).trans hb.2.le) k)
        (inv_nonneg.2 (zero_le_one.trans
          (marginalAR1ESS_bounds (hlamB_nn k) ((hlamB_le k).trans hb.2.le) hn_pos).1)))
        (fun k ↦ mul_le_of_le_one_right (far1Weight_nonneg hlamB_nn
          (fun r ↦ (hlamB_le r).trans hb.2.le) k)
          (inv_le_one_of_one_le₀
            (marginalAR1ESS_bounds (hlamB_nn k) ((hlamB_le k).trans hb.2.le) hn_pos).1)) hq_sum
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hqA_sum hqB_sum
    refine mul_le_mul_of_nonneg_left ?_
      (far1Weight_nonneg hlamB_nn (fun r ↦ (hlamB_le r).trans hb.2.le) k)
    dsimp only [gA, gB]
    have hbdB := marginalAR1ESS_bounds (hlamB_nn k) ((hlamB_le k).trans hb.2.le) hn_pos
    have hanti := marginalAR1ESS_antiOn hn_pos ⟨hlamA_nn k, (hlamA_le k).trans ha.2.le⟩
      ⟨hlamB_nn k, (hlamB_le k).trans hb.2.le⟩
      (pow_le_pow_left₀ ha.1.le hab.le (k + 1))
    dsimp only at hanti
    exact inv_anti₀ (zero_lt_one.trans_le hbdB.1) hanti
  have hsumA_pos : 0 < ∑' k : ℕ, p k * gA k := by
    have hpA_sum : Summable fun k : ℕ ↦ p k * gA k :=
      .of_nonneg_of_le (fun k ↦ mul_nonneg (far1Weight_nonneg hlamA_nn
          (fun r ↦ (hlamA_le r).trans ha.2.le) k)
        (inv_nonneg.2 (zero_le_one.trans
          (marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos).1)))
        (fun k ↦ mul_le_of_le_one_right (far1Weight_nonneg hlamA_nn
          (fun r ↦ (hlamA_le r).trans ha.2.le) k)
          (inv_le_one_of_one_le₀
            (marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos).1)) hp_sum
    refine hpA_sum.tsum_pos (fun k ↦ mul_nonneg (far1Weight_nonneg hlamA_nn
        (fun r ↦ (hlamA_le r).trans ha.2.le) k)
      (inv_nonneg.2 (zero_le_one.trans
        (marginalAR1ESS_bounds (hlamA_nn k) ((hlamA_le k).trans ha.2.le) hn_pos).1))) 0 ?_
    refine mul_pos ?_ (inv_pos.2 (zero_lt_one.trans_le
      (marginalAR1ESS_bounds (hlamA_nn 0) ((hlamA_le 0).trans ha.2.le) hn_pos).1))
    simp only [p, far1Weight_apply, far1ModalVar_apply, lamA, eta]
    have hden : 0 < 1 - (a ^ 1) ^ 2 := by nlinarith [ha.1, ha.2]
    exact mul_pos (div_pos (by positivity) hden) (inv_pos.2 htrA_pos)
  simpa [p, q, gA, gB, div_eq_mul_inv] using inv_strictAnti₀ hsumA_pos (hlt1.trans_le hle2)

end FAR1ParameterSensitivity

end Papers.arxiv_2601_20812
