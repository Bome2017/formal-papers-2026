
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

public import Papers.arxiv_2604_21065.Defs
/-!
# Equilibrium Points of the Network SIRS Epidemic Model (`arXiv:2604.21065v1`, Section III)
Formalizes Section III and Appendices `\label{app:proof_equivalence}`
and `\label{app:lem_H}` of Giulia Gatti and Giacomo Como (`arXiv:2604.21065v1`): Lemma 2 (`lem_H`),
Lemma 3 (`equivalence_equilibrium_fixed`), Theorem 1 (`theorem_fixed_point`), Corollary 1
(`corollario_sirs_equilibrium`), Remark 1 (`remark_monotone_envelope_iterations`), and Example 1
(`basicReproductionNumber_of_outRegular`, `out_regular_endemic_equilibrium`).
-/
public section
namespace Papers.arxiv_2604_21065
open Filter Function Matrix Metric Real Set Topology
open scoped Matrix NNReal Topology
noncomputable section
variable {V : Type*}
/-! ### 1. Properties of $\Psi$ and $\Phi$ (Lemma 2) -/
theorem sirsYBar_pos {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (i : V) : 0 < sirsYBar α i := by
  rw [sirsYBar_apply]; exact inv_pos.mpr (by linarith [hα i])
theorem sirsYBar_le_one {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (i : V) : sirsYBar α i ≤ 1 := by
  rw [sirsYBar_apply]; exact inv_le_one_of_one_le₀ (by linarith [hα i])
theorem zero_mem_sirsBox {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) : (0 : V → ℝ) ∈ sirsBox α :=
  mem_sirsBox_iff.mpr fun i ↦ ⟨le_rfl, inv_nonneg.mpr (by linarith [hα i])⟩
theorem sirsYBar_mem_sirsBox {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) : sirsYBar α ∈ sirsBox α :=
  mem_sirsBox_iff.mpr fun i ↦ ⟨(sirsYBar_pos hα i).le, (sirsYBar_apply α i).le⟩
theorem sirsYBar_antitone {α₁ α₂ : V → ℝ} (hα₁ : ∀ i, 0 ≤ α₁ i) (h12 : α₁ ≤ α₂) :
    sirsYBar α₂ ≤ sirsYBar α₁ := fun i ↦ by
  rw [sirsYBar_apply, sirsYBar_apply]
  exact inv_anti₀ (by linarith [hα₁ i]) (by linarith [h12 i])
theorem isClosed_sirsBox (α : V → ℝ) : IsClosed (sirsBox α) := by
  have h_eq : sirsBox α = ⋂ i : V, {y : V → ℝ | 0 ≤ y i} ∩ {y : V → ℝ | y i ≤ sirsYBar α i} := by
    ext y; simp [mem_sirsBox_iff]
  rw [h_eq]; exact isClosed_iInter fun i ↦ (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)
@[simp] theorem sirsPsi_zero (α : V → ℝ) : sirsPsi (0 : V → ℝ) α = 0 := by
  ext i; simp [sirsPsi_apply]
@[simp] theorem sirsPhi_zero [Fintype V] (M : Matrix V V ℝ) (α : V → ℝ) :
    sirsPhi (0 : V → ℝ) M α = 0 := by ext i; simp [sirsPhi_apply]
private theorem denom_pos {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) : 0 < 1 + (1 + a) * u :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) hu)
theorem sirsPsi_nonneg {y α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) (i : V) :
    0 ≤ sirsPsi y α i := by
  rw [sirsPsi_apply]; exact div_nonneg (hy i) (denom_pos (hα i) (hy i)).le
theorem sirsPsi_pos_iff {y α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) (i : V) :
    0 < sirsPsi y α i ↔ 0 < y i := by
  rw [sirsPsi_apply]; exact div_pos_iff_of_pos_right (denom_pos (hα i) (hy i))
theorem sirsPsi_lt_sirsYBar {y α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) (i : V) :
    sirsPsi y α i < sirsYBar α i := by
  rw [sirsPsi_apply, sirsYBar_apply, ← one_div,
    div_lt_div_iff₀ (denom_pos (hα i) (hy i)) (by linarith [hα i])]; linarith
theorem sirsPsi_mem_sirsBox {y α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) :
    sirsPsi y α ∈ sirsBox α :=
  mem_sirsBox_iff.mpr fun i ↦
    ⟨sirsPsi_nonneg hα hy i, sirsYBar_apply α i ▸ (sirsPsi_lt_sirsYBar hα hy i).le⟩
theorem sirsPhi_nonneg [Fintype V] {y : V → ℝ} {M : Matrix V V ℝ} {α : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) (i : V) :
    0 ≤ sirsPhi y M α i := by
  rw [sirsPhi_def]; exact sirsPsi_nonneg hα (Matrix.mulVec_nonneg hM hy) i
theorem sirsPhi_lt_sirsYBar [Fintype V] {y : V → ℝ} {M : Matrix V V ℝ} {α : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) (i : V) :
    sirsPhi y M α i < sirsYBar α i := by
  rw [sirsPhi_def]; exact sirsPsi_lt_sirsYBar hα (Matrix.mulVec_nonneg hM hy) i
theorem sirsPhi_mem_sirsBox [Fintype V] {y : V → ℝ} {M : Matrix V V ℝ} {α : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) :
    sirsPhi y M α ∈ sirsBox α := by
  rw [sirsPhi_def]; exact sirsPsi_mem_sirsBox hα (Matrix.mulVec_nonneg hM hy)
theorem sirsPsi_lt_self_of_pos {y α : V → ℝ} {i : V} (hα : 0 ≤ α i) (hy : 0 < y i) :
    sirsPsi y α i < y i := by
  rw [sirsPsi_apply, div_lt_iff₀ (denom_pos hα hy.le)]
  have h1 : 0 < (1 + α i) * (y i * y i) := mul_pos (by linarith) (mul_pos hy hy); linarith
private theorem exists_pos_of_sum_pos [Fintype V] {f : V → ℝ} (h : 0 < ∑ j, f j) :
    ∃ j, 0 < f j := by
  by_contra hno; push Not at hno; exact h.not_ge (Finset.sum_nonpos fun j _ ↦ hno j)
private theorem mulVec_pos_of_isIrreducible [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) {y : V → ℝ} (hy : ∀ i, 0 < y i) (i : V) : 0 < (M *ᵥ y) i := by
  classical
  obtain ⟨k, hk_pos, hMk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).mp hM i i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  rw [pow_succ', Matrix.mul_apply] at hMk; obtain ⟨j, hj⟩ := exists_pos_of_sum_pos hMk
  have hMij : 0 < M i j := pos_of_mul_pos_left hj (Matrix.pow_apply_nonneg hM.nonneg m j i)
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hM.nonneg i l) (hy l).le)
    ⟨j, Finset.mem_univ j, mul_pos hMij (hy j)⟩
/-- Lemma 2(ii): For $y > \mathbf{0}$ and irreducible $M$, $\Phi < M y$. -/
theorem sirsPhi_lt_mulVec_of_pos [Fintype V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {y : V → ℝ} (hy : ∀ i, 0 < y i) (i : V) :
    sirsPhi y M α i < (M *ᵥ y) i := by
  rw [sirsPhi_def]; exact sirsPsi_lt_self_of_pos (hα i) (mulVec_pos_of_isIrreducible hM hy i)
/-- Strict monotonicity of $\Psi_i(\cdot, \alpha)$ on $[0, \infty)$. -/
theorem sirsPsi_strictMono_apply {y₁ y₂ α : V → ℝ} {i : V} (hα : 0 ≤ α i) (hy₁ : 0 ≤ y₁ i)
    (hlt : y₁ i < y₂ i) : sirsPsi y₁ α i < sirsPsi y₂ α i := by
  rw [sirsPsi_apply, sirsPsi_apply,
    div_lt_div_iff₀ (denom_pos hα hy₁) (denom_pos hα (hy₁.trans hlt.le))]; nlinarith
/-- Componentwise monotonicity of $\Psi(\cdot, \alpha)$ on $\mathbb{R}_+^V$. -/
theorem sirsPsi_mono {y₁ y₂ α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hy₁ : ∀ i, 0 ≤ y₁ i)
    (h12 : y₁ ≤ y₂) : sirsPsi y₁ α ≤ sirsPsi y₂ α := fun i ↦ by
  rcases eq_or_lt_of_le (h12 i) with heq | hlt
  · simp [sirsPsi_apply, heq]
  · exact (sirsPsi_strictMono_apply (hα i) (hy₁ i) hlt).le
/-- Componentwise monotonicity of $\Phi(\cdot, M, \alpha)$ in $y \in \mathbb{R}_+^V$. -/
theorem sirsPhi_mono [Fintype V] {y₁ y₂ : V → ℝ} {M : Matrix V V ℝ} {α : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hα : ∀ i, 0 ≤ α i) (hy₁ : ∀ i, 0 ≤ y₁ i) (h12 : y₁ ≤ y₂) :
    sirsPhi y₁ M α ≤ sirsPhi y₂ M α := by
  rw [sirsPhi_def, sirsPhi_def]
  exact sirsPsi_mono hα (Matrix.mulVec_nonneg hM hy₁) fun i ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h12 j) (hM i j)
/-- Monotonicity of $\Phi(y, \cdot, \alpha)$ in $M \in \mathbb{R}_+^{V \times V}$. -/
theorem sirsPhi_mono_matrix [Fintype V] {y : V → ℝ} {M₁ M₂ : Matrix V V ℝ} {α : V → ℝ}
    (hM₁ : ∀ i j, 0 ≤ M₁ i j) (hM12 : ∀ i j, M₁ i j ≤ M₂ i j)
    (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i) : sirsPhi y M₁ α ≤ sirsPhi y M₂ α := by
  rw [sirsPhi_def, sirsPhi_def]
  exact sirsPsi_mono hα (Matrix.mulVec_nonneg hM₁ hy) fun i ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hM12 i j) (hy j)
/-- Antitonicity of $\Phi(y, M, \cdot)$ in $\alpha \in \mathbb{R}_+^V$. -/
theorem sirsPhi_antitone_alpha [Fintype V] {y : V → ℝ} {M : Matrix V V ℝ} {α₁ α₂ : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hα₁ : ∀ i, 0 ≤ α₁ i) (hα12 : α₁ ≤ α₂) (hy : ∀ i, 0 ≤ y i) :
    sirsPhi y M α₂ ≤ sirsPhi y M α₁ := fun i ↦ by
  have hu : 0 ≤ (M *ᵥ y) i := Matrix.mulVec_nonneg hM hy i; rw [sirsPhi_apply, sirsPhi_apply,
    div_le_div_iff₀ (denom_pos ((hα₁ i).trans (hα12 i)) hu) (denom_pos (hα₁ i) hu)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hα12 i, hu]) hu
/-- Componentwise concavity of $\Psi(\cdot, \alpha)$ on $\mathbb{R}_+^V$. -/
theorem sirsPsi_concave {y₁ y₂ α : V → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hy₁ : ∀ i, 0 ≤ y₁ i) (hy₂ : ∀ i, 0 ≤ y₂ i) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    μ • sirsPsi y₁ α + (1 - μ) • sirsPsi y₂ α ≤ sirsPsi (μ • y₁ + (1 - μ) • y₂) α := fun i ↦ by
  set a : ℝ := 1 + α i; set u : ℝ := y₁ i; set v : ℝ := y₂ i; set w : ℝ := μ * u + (1 - μ) * v
  have ha : 0 < a := by dsimp [a]; linarith [hα i]
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hμ.1 (hy₁ i)) (mul_nonneg (sub_nonneg.mpr hμ.2) (hy₂ i))
  have hdu := denom_pos (hα i) (hy₁ i); have hdv := denom_pos (hα i) (hy₂ i)
  have hdw := denom_pos (hα i) hw
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sirsPsi_apply]
  rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hdu.ne' hdv.ne',
    div_le_div_iff₀ (mul_pos hdu hdv) hdw]
  have h_ident : w * (1 + a * u) * (1 + a * v) -
      (μ * u * (1 + a * v) + (1 - μ) * v * (1 + a * u)) * (1 + a * w) =
      μ * (1 - μ) * a * (u - v) ^ 2 := by dsimp [w]; ring
  have h_nonneg : 0 ≤ μ * (1 - μ) * a * (u - v) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hμ.1 (sub_nonneg.mpr hμ.2)) ha.le) (sq_nonneg (u - v))
  linarith
/-- Componentwise concavity of $\Phi(\cdot, M, \alpha)$ on $\mathbb{R}_+^V$ for $M \ge 0$. -/
theorem sirsPhi_concave [Fintype V] {y₁ y₂ : V → ℝ} {M : Matrix V V ℝ} {α : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hα : ∀ i, 0 ≤ α i)
    (hy₁ : ∀ i, 0 ≤ y₁ i) (hy₂ : ∀ i, 0 ≤ y₂ i) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    μ • sirsPhi y₁ M α + (1 - μ) • sirsPhi y₂ M α ≤ sirsPhi (μ • y₁ + (1 - μ) • y₂) M α := by
  rw [sirsPhi_def, sirsPhi_def, sirsPhi_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  exact sirsPsi_concave hα (Matrix.mulVec_nonneg hM hy₁) (Matrix.mulVec_nonneg hM hy₂) hμ
/-- Subhomogeneity of $\Psi$: for $\mu \in [0, 1]$ and $y \ge 0$, $\mu \Psi(y) \le \Psi(\mu y)$. -/
theorem smul_sirsPsi_le {y α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) : μ • sirsPsi y α ≤ sirsPsi (μ • y) α := by
  simpa [sirsPsi_zero] using sirsPsi_concave (y₂ := 0) hα hy (fun _ ↦ le_rfl) hμ
/-- Strict subhomogeneity of $\Psi$ for $\mu \in (0, 1)$ and $y_i > 0$. -/
theorem smul_sirsPsi_lt_of_pos {y α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {i : V} (hy : 0 < y i)
    {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) : μ * sirsPsi y α i < sirsPsi (μ • y) α i := by
  have hd₁ := denom_pos (hα i) hy.le; have hd₂ := denom_pos (hα i) (mul_pos hμ.1 hy).le
  simp only [Pi.smul_apply, smul_eq_mul, sirsPsi_apply]
  rw [← mul_div_assoc, div_lt_div_iff₀ hd₁ hd₂]
  have h_diff : μ * y i * (1 + (1 + α i) * y i) - μ * y i * (1 + (1 + α i) * (μ * y i)) =
      μ * (1 - μ) * (1 + α i) * y i ^ 2 := by ring
  have h_pos : 0 < μ * (1 - μ) * (1 + α i) * y i ^ 2 :=
    mul_pos (mul_pos (mul_pos hμ.1 (sub_pos.mpr hμ.2)) (by linarith [hα i])) (sq_pos_of_pos hy)
  linarith
/-- Subhomogeneity of $\Phi$ for $M, \alpha, y \ge 0$ and $\mu \in [0, 1]$. -/
theorem smul_sirsPhi_le [Fintype V] {y : V → ℝ} {M : Matrix V V ℝ} {α : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hα : ∀ i, 0 ≤ α i) (hy : ∀ i, 0 ≤ y i)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) : μ • sirsPhi y M α ≤ sirsPhi (μ • y) M α := by
  rw [sirsPhi_def, sirsPhi_def, Matrix.mulVec_smul]
  exact smul_sirsPsi_le hα (Matrix.mulVec_nonneg hM hy) hμ
/-- Strict subhomogeneity of $\Phi$ for $\mu \in (0, 1)$ and $(M y)_i > 0$. -/
theorem smul_sirsPhi_lt_of_pos [Fintype V] {y : V → ℝ} {M : Matrix V V ℝ} {α : V → ℝ}
    (hα : ∀ i, 0 ≤ α i) {i : V} (hMy : 0 < (M *ᵥ y) i) {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    μ * sirsPhi y M α i < sirsPhi (μ • y) M α i := by
  rw [sirsPhi_def, sirsPhi_def, Matrix.mulVec_smul]; exact smul_sirsPsi_lt_of_pos hα hMy hμ
/-- **Lemma 2**: Properties of $\Phi(y, M, \alpha) = \Psi(M y, \alpha)$,
including (i) $\Phi(\mathbf{0}, M, \alpha) = \mathbf{0}$, (ii) $\Phi(y, M, \alpha) < M y$ for
$y > \mathbf{0}$ and irreducible $M$, and (iii) monotonicity in $y$ and $M$, antitonicity in
$\alpha$, subhomogeneity, and concavity. -/
theorem lem_H [Fintype V] {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) : sirsPhi (0 : V → ℝ) M α = 0 ∧
    (M.IsIrreducible → ∀ y : V → ℝ, (∀ i, 0 < y i) → ∀ i, sirsPhi y M α i < (M *ᵥ y) i) ∧
    (∀ y : V → ℝ, (∀ i, 0 ≤ y i) → sirsPhi y M α ∈ sirsBox α) ∧
    (∀ y₁ y₂ : V → ℝ, (∀ i, 0 ≤ y₁ i) → y₁ ≤ y₂ → sirsPhi y₁ M α ≤ sirsPhi y₂ M α) ∧
    (∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∀ M₂ : Matrix V V ℝ, (∀ i j, M i j ≤ M₂ i j) →
      sirsPhi y M α ≤ sirsPhi y M₂ α) ∧
    (∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∀ α₂ : V → ℝ, α ≤ α₂ →
      sirsPhi y M α₂ ≤ sirsPhi y M α) ∧
    (∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∀ μ ∈ Ioo (0 : ℝ) 1, μ • sirsPhi y M α ≤ sirsPhi (μ • y) M α ∧
        ∀ i, 0 < (M *ᵥ y) i → μ * sirsPhi y M α i < sirsPhi (μ • y) M α i) ∧
    (∀ y₁ y₂ : V → ℝ, (∀ i, 0 ≤ y₁ i) → (∀ i, 0 ≤ y₂ i) → ∀ μ ∈ Icc (0 : ℝ) 1,
      μ • sirsPhi y₁ M α + (1 - μ) • sirsPhi y₂ M α ≤ sirsPhi (μ • y₁ + (1 - μ) • y₂) M α) :=
  ⟨sirsPhi_zero M α, fun hMirr _ hy i ↦ sirsPhi_lt_mulVec_of_pos hMirr hα hy i,
   fun _ hy ↦ sirsPhi_mem_sirsBox hM hα hy, fun _ _ hy₁ h12 ↦ sirsPhi_mono hM hα hy₁ h12,
   fun _ hy _ hM12 ↦ sirsPhi_mono_matrix hM hM12 hα hy,
   fun _ hy _ hα12 ↦ sirsPhi_antitone_alpha hM hα hα12 hy,
   fun _ hy _ hμ ↦ ⟨smul_sirsPhi_le hM hα hy ⟨hμ.1.le, hμ.2.le⟩,
     fun _ hMy ↦ smul_sirsPhi_lt_of_pos hα hMy hμ⟩,
   fun _ _ hy₁ hy₂ _ hμ ↦ sirsPhi_concave hM hα hy₁ hy₂ hμ⟩
/-! ### 2. Equivalence of SIRS Equilibria and Fixed Points of $\Phi$ (Lemma 3) -/
/-- Reconstructs $(x^*, y^*, z^*)$ from $y^*$ via $z^*_i = (\gamma_i / \delta_i) y^*_i$. -/
def sirsEquilibriumOfFixedPoint (γ δ y : V → ℝ) : SIRSState V :=
  (fun i ↦ 1 - (1 + γ i / δ i) * y i, y, fun i ↦ (γ i / δ i) * y i)
@[simp] theorem sirsEquilibriumOfFixedPoint_fst (γ δ y : V → ℝ) (i : V) :
    (sirsEquilibriumOfFixedPoint γ δ y).1 i = 1 - (1 + γ i / δ i) * y i := by rfl
@[simp] theorem sirsEquilibriumOfFixedPoint_snd_fst (γ δ y : V → ℝ) :
    (sirsEquilibriumOfFixedPoint γ δ y).2.1 = y := by rfl
@[simp] theorem sirsEquilibriumOfFixedPoint_snd_snd (γ δ y : V → ℝ) (i : V) :
    (sirsEquilibriumOfFixedPoint γ δ y).2.2 i = (γ i / δ i) * y i := by rfl
theorem sirsEquilibriumOfFixedPoint_mem_sirsStateSpace {γ δ y : V → ℝ}
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (hy : y ∈ sirsBox (rateRatio γ δ)) :
    sirsEquilibriumOfFixedPoint γ δ y ∈ sirsStateSpace V := by
  rw [mem_sirsStateSpace_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ by dsimp [sirsEquilibriumOfFixedPoint]; ring⟩
  obtain ⟨hy0, hy_le⟩ := mem_sirsBox_iff.mp hy i
  rw [rateRatio_apply] at hy_le
  have hα : 0 ≤ γ i / δ i := div_nonneg (hγ i).le (hδ i).le
  have h1α : 0 < 1 + γ i / δ i := add_pos_of_pos_of_nonneg zero_lt_one hα
  have hprod : (1 + γ i / δ i) * y i ≤ 1 :=
    (mul_le_mul_of_nonneg_left hy_le h1α.le).trans_eq (mul_inv_cancel₀ h1α.ne')
  exact ⟨by dsimp [sirsEquilibriumOfFixedPoint]; linarith, hy0, mul_nonneg hα hy0⟩
private theorem scaledInteractionMatrix_nonneg [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {γ : V → ℝ} (hγ : ∀ i, 0 < γ i) (i j : V) :
    0 ≤ scaledInteractionMatrix W γ i j := by
  rw [scaledInteractionMatrix_apply]; exact mul_nonneg (inv_nonneg.mpr (hγ i).le) (hW i j)
private theorem rateRatio_nonneg {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (i : V) :
    0 ≤ rateRatio γ δ i := by
  rw [rateRatio_apply]; exact div_nonneg (hγ i).le (hδ i).le
private theorem scaledInteractionMatrix_mulVec_apply [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (γ y : V → ℝ) (i : V) :
    (scaledInteractionMatrix W γ *ᵥ y) i = (γ i)⁻¹ * (W *ᵥ y) i := by
  simp only [mulVec, dotProduct, scaledInteractionMatrix_apply, mul_assoc, ← Finset.mul_sum]
private theorem equilibrium_snd_eq_zero_iff_sirsPhi [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (i : V) :
    (W *ᵥ y) i * (1 - (1 + γ i / δ i) * y i) - γ i * y i = 0 ↔
      y i = sirsPhi y (scaledInteractionMatrix W γ) (rateRatio γ δ) i := by
  set m : ℝ := (scaledInteractionMatrix W γ *ᵥ y) i
  have hm_eq : (W *ᵥ y) i = γ i * m := by
    dsimp [m]; rw [scaledInteractionMatrix_mulVec_apply, mul_inv_cancel_left₀ (hγ i).ne']
  have hm_nonneg : 0 ≤ m := by
    dsimp [m]; rw [scaledInteractionMatrix_mulVec_apply]
    exact mul_nonneg (inv_nonneg.mpr (hγ i).le) (Matrix.mulVec_nonneg hW hy i)
  have hd_pos : 0 < 1 + (1 + γ i / δ i) * m := denom_pos (div_nonneg (hγ i).le (hδ i).le) hm_nonneg
  have h_poly : (W *ᵥ y) i * (1 - (1 + γ i / δ i) * y i) - γ i * y i =
      γ i * (m - y i * (1 + (1 + γ i / δ i) * m)) := by rw [hm_eq]; ring
  rw [h_poly, mul_eq_zero, or_iff_right (hγ i).ne', sub_eq_zero, sirsPhi_apply, rateRatio_apply,
    eq_comm, eq_div_iff hd_pos.ne']
theorem isSIRSEquilibrium_sirsEquilibriumOfFixedPoint [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {y : V → ℝ} (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_fix : y = sirsPhi y (scaledInteractionMatrix W γ) (rateRatio γ δ)) :
    IsSIRSEquilibrium W γ δ (sirsEquilibriumOfFixedPoint γ δ y) := by
  rw [isSIRSEquilibrium_iff]
  have hy_box : y ∈ sirsBox (rateRatio γ δ) := hy_fix ▸ sirsPhi_mem_sirsBox
    (scaledInteractionMatrix_nonneg hW hγ) (rateRatio_nonneg hγ hδ) hy_nonneg
  refine ⟨sirsEquilibriumOfFixedPoint_mem_sirsStateSpace hγ hδ hy_box, ?_⟩
  have hy_eq : ∀ i, (W *ᵥ y) i * (1 - (1 + γ i / δ i) * y i) - γ i * y i = 0 := fun i ↦
    (equilibrium_snd_eq_zero_iff_sirsPhi hW hγ hδ hy_nonneg i).mpr (congrFun hy_fix i)
  have hz_eq : ∀ i, γ i * y i - δ i * ((γ i / δ i) * y i) = 0 := fun i ↦ by
    calc γ i * y i - δ i * ((γ i / δ i) * y i) = (γ i - δ i * (γ i / δ i)) * y i := by ring
      _ = 0 := by rw [mul_div_cancel₀ _ (hδ i).ne', sub_self, zero_mul]
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · simp only [sirsVectorField_fst, sirsEquilibriumOfFixedPoint_fst,
      sirsEquilibriumOfFixedPoint_snd_fst, sirsEquilibriumOfFixedPoint_snd_snd,
      Prod.fst_zero, Pi.zero_apply]
    linarith [hy_eq i, hz_eq i]
  · simp only [sirsVectorField_snd_fst, sirsEquilibriumOfFixedPoint_fst,
      sirsEquilibriumOfFixedPoint_snd_fst, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]
    exact hy_eq i
  · simp only [sirsVectorField_snd_snd, sirsEquilibriumOfFixedPoint_snd_fst,
      sirsEquilibriumOfFixedPoint_snd_snd, Prod.snd_zero, Pi.zero_apply]
    exact hz_eq i
/-- **Lemma 3**: SIRS equilibria and fixed points. -/
theorem equivalence_equilibrium_fixed [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (x y z : V → ℝ) :
    IsSIRSEquilibrium W γ δ (x, y, z) ↔ y ∈ sirsBox (rateRatio γ δ) ∧
      y = sirsPhi y (scaledInteractionMatrix W γ) (rateRatio γ δ) ∧
      (∀ i, z i = (γ i / δ i) * y i) ∧ (∀ i, x i = 1 - (1 + γ i / δ i) * y i) := by
  rw [isSIRSEquilibrium_iff]
  constructor
  · rintro ⟨hmem, hvf⟩
    have hmem' := mem_sirsStateSpace_iff.mp hmem
    have hz : ∀ i, z i = (γ i / δ i) * y i := fun i ↦ by
      have h3 : γ i * y i - δ i * z i = 0 := by
        simpa [sirsVectorField_snd_snd] using congrFun (congrArg (fun p ↦ p.2.2) hvf) i
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (hδ i).ne']; linarith
    have hx : ∀ i, x i = 1 - (1 + γ i / δ i) * y i := fun i ↦ by
      have hsum := hmem'.2 i; dsimp at hsum; linarith [hz i]
    have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ (hmem'.1 i).2.1
    have hy_fix : y = sirsPhi y (scaledInteractionMatrix W γ) (rateRatio γ δ) := funext fun i ↦ by
      have h2 : (W *ᵥ y) i * x i - γ i * y i = 0 := by
        simpa [sirsVectorField_snd_fst] using congrFun (congrArg (fun p ↦ p.2.1) hvf) i
      rw [hx i] at h2; exact (equilibrium_snd_eq_zero_iff_sirsPhi hW hγ hδ hy_nonneg i).mp h2
    exact ⟨hy_fix ▸ sirsPhi_mem_sirsBox (scaledInteractionMatrix_nonneg hW hγ)
      (rateRatio_nonneg hγ hδ) hy_nonneg, hy_fix, hz, hx⟩
  · rintro ⟨hy_box, hy_fix, hz, hx⟩
    rw [show (x, y, z) = sirsEquilibriumOfFixedPoint γ δ y from
      Prod.ext (funext hx) (Prod.ext rfl (funext hz))]
    exact isSIRSEquilibrium_iff.mp (isSIRSEquilibrium_sirsEquilibriumOfFixedPoint hW hγ hδ
      (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1) hy_fix)
/-! ### 3. Fixed-Point Analysis and Convergence of $\Phi$ (Theorem 1) -/
variable [Fintype V]
/-- Any nonzero fixed point $y^* \ge 0$ of $\Phi$ with irreducible $M$ has $0 < y^* < \bar{y}$. -/
theorem pos_of_sirsPhi_fixedPoint_ne_zero {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {y : V → ℝ} (hy_nonneg : ∀ i, 0 ≤ y i) (hy_ne : y ≠ 0)
    (hy_fix : sirsPhi y M α = y) : (∀ i, 0 < y i) ∧ ∀ i, y i < sirsYBar α i := by
  classical
  have h_step : ∀ i j, 0 < M i j → 0 < y j → 0 < y i := fun i j hMij hyj ↦ by
    rw [← hy_fix, sirsPhi_def]
    exact (sirsPsi_pos_iff hα (Matrix.mulVec_nonneg hM.nonneg hy_nonneg) i).mpr
      (Finset.sum_pos' (fun l _ ↦ mul_nonneg (hM.nonneg i l) (hy_nonneg l))
        ⟨j, Finset.mem_univ j, mul_pos hMij hyj⟩)
  have h_pow : ∀ (k : ℕ) (i j : V), 0 < (M ^ k) i j → 0 < y j → 0 < y i := by
    intro k; induction k with
    | zero =>
      intro i j h0 hyj; by_cases hij : i = j
      · rwa [hij]
      · simp [hij] at h0
    | succ k ih =>
      intro i j hsucc hyj; rw [pow_succ', Matrix.mul_apply] at hsucc
      obtain ⟨l, hl⟩ := exists_pos_of_sum_pos hsucc
      exact h_step i l (pos_of_mul_pos_left hl (Matrix.pow_apply_nonneg hM.nonneg k l j))
        (ih l j (pos_of_mul_pos_right hl (hM.nonneg i l)) hyj)
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < y j := by
    by_contra hno; push Not at hno; exact hy_ne (funext fun j ↦ le_antisymm (hno j) (hy_nonneg j))
  refine ⟨fun i ↦ ?_, fun i ↦ by rw [← hy_fix]; exact sirsPhi_lt_sirsYBar hM.nonneg hα hy_nonneg i⟩
  obtain ⟨k, _, hMk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).mp hM i j₀
  exact h_pow k i j₀ hMk hj₀
/-- Lower Collatz–Wielandt bound for irreducible $M$: $c y \le M y \implies c \le \lambda_M$. -/
theorem le_perronRoot_of_smul_le_mulVec [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {y : V → ℝ} (hy : ∀ i, 0 < y i) {c : ℝ} (hcy : ∀ i, c * y i ≤ (M *ᵥ y) i) :
    c ≤ M.perronRoot := by
  obtain ⟨r, _, hr_eq, _, w, _, hw, _, hMw, _⟩ := hM.exists_normalized_perron_eigenvectors
  have hwM : w ᵥ* M = r • w := by rwa [← mulVec_transpose]
  have hwy_pos : 0 < w ⬝ᵥ y := Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hy i)) Finset.univ_nonempty
  have h_le : c * (w ⬝ᵥ y) ≤ r * (w ⬝ᵥ y) := by
    calc c * (w ⬝ᵥ y) = ∑ i, w i * (c * y i) := by
          simp only [dotProduct, Finset.mul_sum]; congr 1; ext i; ring
      _ ≤ ∑ i, w i * (M *ᵥ y) i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcy i) (hw i).le
      _ = (w ᵥ* M) ⬝ᵥ y := dotProduct_mulVec w M y
      _ = r * (w ⬝ᵥ y) := by rw [hwM, smul_dotProduct, smul_eq_mul]
  rw [← hr_eq]; exact le_of_mul_le_mul_right h_le hwy_pos
/-- If $y > \mathbf{0}$ satisfies $y < M y$ componentwise for irreducible $M$, $\lambda_M > 1$. -/
theorem one_lt_perronRoot_of_lt_mulVec [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {y : V → ℝ} (hy : ∀ i, 0 < y i) (hMy : ∀ i, y i < (M *ᵥ y) i) : 1 < M.perronRoot := by
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (M *ᵥ y) i / y i)
  have hc_gt : 1 < c := by rw [Finset.lt_inf'_iff]; intro i _; exact (one_lt_div (hy i)).mpr (hMy i)
  exact hc_gt.trans_le (le_perronRoot_of_smul_le_mulVec hM hy fun i ↦
    (le_div_iff₀ (hy i)).mp (Finset.inf'_le _ (Finset.mem_univ i)))
private theorem continuousAt_sirsPhi {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ContinuousAt (fun z ↦ sirsPhi z M α) y := by
  rw [continuousAt_pi]; intro i
  simp only [sirsPhi_apply]
  have h_lin : Continuous (fun z : V → ℝ ↦ (M *ᵥ z) i) := by
    change Continuous (fun z : V → ℝ ↦ ∑ j, M i j * z j); fun_prop
  exact h_lin.continuousAt.div (continuous_const.add (continuous_const.mul h_lin)).continuousAt
    (denom_pos (hα i) (Matrix.mulVec_nonneg hM hy i)).ne'
theorem sirsIter_shift (M : Matrix V V ℝ) (α : V → ℝ) (ξ₀ : V → ℝ) :
    ∀ k : ℕ, sirsIter M α ξ₀ (k + 1) = sirsIter M α (sirsPhi ξ₀ M α) k
  | 0 => by simp [sirsIter_succ, sirsIter_zero]
  | k + 1 => by rw [sirsIter_succ (k := k + 1), sirsIter_shift M α ξ₀ k, ← sirsIter_succ]
private theorem sirsIter_eq_of_fixedPoint {M : Matrix V V ℝ} {α y : V → ℝ}
    (h : sirsPhi y M α = y) : ∀ k : ℕ, sirsIter M α y k = y
  | 0 => sirsIter_zero M α y
  | k + 1 => by simp [sirsIter_succ, sirsIter_eq_of_fixedPoint h k, h]
theorem sirsIter_nonneg {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {ξ₀ : V → ℝ} (hξ₀ : ∀ i, 0 ≤ ξ₀ i) :
    ∀ (k : ℕ) (i : V), 0 ≤ sirsIter M α ξ₀ k i
  | 0, i => by rw [sirsIter_zero]; exact hξ₀ i
  | k + 1, i => by
    rw [sirsIter_succ]; exact sirsPhi_nonneg hM hα (sirsIter_nonneg hM hα hξ₀ k) i
theorem sirsIter_mem_sirsBox {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {ξ₀ : V → ℝ} (hξ₀ : ξ₀ ∈ sirsBox α) :
    ∀ k : ℕ, sirsIter M α ξ₀ k ∈ sirsBox α
  | 0 => by rw [sirsIter_zero]; exact hξ₀
  | k + 1 => by
    rw [sirsIter_succ]
    exact sirsPhi_mem_sirsBox hM hα fun i ↦
      (mem_sirsBox_iff.mp (sirsIter_mem_sirsBox hM hα hξ₀ k) i).1
theorem sirsIter_mono_init {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {ξ₁ ξ₂ : V → ℝ}
    (hξ₁ : ∀ i, 0 ≤ ξ₁ i) (h12 : ξ₁ ≤ ξ₂) : ∀ k : ℕ, sirsIter M α ξ₁ k ≤ sirsIter M α ξ₂ k
  | 0 => by rw [sirsIter_zero, sirsIter_zero]; exact h12
  | k + 1 => by
    rw [sirsIter_succ, sirsIter_succ]
    exact sirsPhi_mono hM hα (sirsIter_nonneg hM hα hξ₁ k) (sirsIter_mono_init hM hα hξ₁ h12 k)
theorem antitone_sirsIter_sirsYBar {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) : Antitone (sirsIter M α (sirsYBar α)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [sirsIter_shift]
  have h1 := mem_sirsBox_iff.mp (sirsPhi_mem_sirsBox hM hα (fun j ↦ (sirsYBar_pos hα j).le))
  exact sirsIter_mono_init hM hα (fun i ↦ (h1 i).1)
    (fun i ↦ (sirsYBar_apply α i).symm ▸ (h1 i).2) k
theorem monotone_sirsIter_of_le_sirsPhi {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {ξ₀ : V → ℝ} (hξ₀ : ∀ i, 0 ≤ ξ₀ i)
    (hle : ξ₀ ≤ sirsPhi ξ₀ M α) : Monotone (sirsIter M α ξ₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [sirsIter_shift]; exact sirsIter_mono_init hM hα hξ₀ hle k
theorem exists_tendsto_sirsIter_sirsYBar {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) :
    ∃ y_bar_star ∈ sirsBox α, sirsPhi y_bar_star M α = y_bar_star ∧
      Tendsto (sirsIter M α (sirsYBar α)) atTop (𝓝 y_bar_star) ∧
      ∀ y ∈ sirsBox α, sirsPhi y M α = y → y ≤ y_bar_star := by
  let y_bar_star : V → ℝ := fun i ↦ ⨅ k : ℕ, sirsIter M α (sirsYBar α) k i
  have h_anti := antitone_sirsIter_sirsYBar hM hα
  have h_mem : ∀ k, sirsIter M α (sirsYBar α) k ∈ sirsBox α :=
    sirsIter_mem_sirsBox hM hα (sirsYBar_mem_sirsBox hα)
  have h_tend : Tendsto (sirsIter M α (sirsYBar α)) atTop (𝓝 y_bar_star) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf (fun a b hab ↦ h_anti hab i)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact (mem_sirsBox_iff.mp (h_mem k) i).1⟩
  have hy_box : y_bar_star ∈ sirsBox α :=
    (isClosed_sirsBox α).mem_of_tendsto h_tend (Eventually.of_forall h_mem)
  have hy_fix : sirsPhi y_bar_star M α = y_bar_star := tendsto_nhds_unique
      (((continuousAt_sirsPhi hM hα (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1)).tendsto).comp h_tend)
      (by simpa only [Function.comp_def, ← sirsIter_succ] using
        (tendsto_add_atTop_iff_nat 1).mpr h_tend)
  refine ⟨y_bar_star, hy_box, hy_fix, h_tend, fun y hy hy_eq ↦ ?_⟩
  have h_le_k : ∀ k, y ≤ sirsIter M α (sirsYBar α) k := fun k ↦ sirsIter_eq_of_fixedPoint hy_eq k ▸
      sirsIter_mono_init hM hα (fun i ↦ (mem_sirsBox_iff.mp hy i).1)
        (fun i ↦ (sirsYBar_apply α i).symm ▸ (mem_sirsBox_iff.mp hy i).2) k
  exact fun i ↦ le_of_tendsto_of_tendsto tendsto_const_nhds
    ((continuous_apply i).tendsto _ |>.comp h_tend) (Eventually.of_forall fun k ↦ h_le_k k i)
/-- **Theorem 1(i)**: For $\lambda_M \le 1$, $\xi_k \to 0$. -/
theorem theorem_fixed_point_le_one [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hρ : M.perronRoot ≤ 1) :
    (∀ y ∈ sirsBox α, sirsPhi y M α = y ↔ y = 0) ∧
    ∀ ξ₀ ∈ sirsBox α, Tendsto (sirsIter M α ξ₀) atTop (𝓝 0) := by
  have h_uniq : ∀ y ∈ sirsBox α, sirsPhi y M α = y ↔ y = 0 := fun y hy ↦ by
    refine ⟨fun hfix ↦ ?_, fun h0 ↦ by rw [h0, sirsPhi_zero]⟩
    by_contra hne
    have hy_pos :=
      (pos_of_sirsPhi_fixedPoint_ne_zero hM hα (fun i ↦ (mem_sirsBox_iff.mp hy i).1) hne hfix).1
    have h_lt : ∀ i, y i < (M *ᵥ y) i := fun i ↦ by
      simpa only [hfix] using sirsPhi_lt_mulVec_of_pos hM hα hy_pos i
    exact (one_lt_perronRoot_of_lt_mulVec hM hy_pos h_lt).not_ge hρ
  refine ⟨h_uniq, fun ξ₀ hξ₀ ↦ ?_⟩
  obtain ⟨y_bar_star, hy_box, hy_fix, h_tend, _⟩ := exists_tendsto_sirsIter_sirsYBar hM.nonneg hα
  rw [(h_uniq y_bar_star hy_box).mp hy_fix] at h_tend; rw [tendsto_pi_nhds] at h_tend ⊢
  exact fun i ↦ squeeze_zero
    (fun k ↦ (mem_sirsBox_iff.mp (sirsIter_mem_sirsBox hM.nonneg hα hξ₀ k) i).1)
    (fun k ↦ sirsIter_mono_init hM.nonneg hα (fun j ↦ (mem_sirsBox_iff.mp hξ₀ j).1)
      (fun j ↦ (sirsYBar_apply α j).symm ▸ (mem_sirsBox_iff.mp hξ₀ j).2) k i) (h_tend i)
theorem tendsto_sirsIter_zero_of_perronRoot_le_one [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hρ : M.perronRoot ≤ 1)
    {ξ₀ : V → ℝ} (hξ₀ : ξ₀ ∈ sirsBox α) : Tendsto (sirsIter M α ξ₀) atTop (𝓝 0) :=
  (theorem_fixed_point_le_one hM hα hρ).2 ξ₀ hξ₀
/-- Uniqueness of the positive fixed point of $\Phi$ via strict subhomogeneity and monotonicity. -/
theorem eq_of_sirsPhi_fixedPoint_pos [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {y₁ y₂ : V → ℝ} (hy₁ : ∀ i, 0 < y₁ i) (hy₂ : ∀ i, 0 < y₂ i)
    (hfix₁ : sirsPhi y₁ M α = y₁) (hfix₂ : sirsPhi y₂ M α = y₂) : y₁ = y₂ := by
  have h_le : ∀ u v : V → ℝ, (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      sirsPhi u M α = u → sirsPhi v M α = v → v ≤ u := by
    intro u v hu hv hfu hfv
    obtain ⟨j, _, hj_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ u i / v i)
    set μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i / v i)
    have hμ_pos : 0 < μ := by rw [Finset.lt_inf'_iff]; intro i _; exact div_pos (hu i) (hv i)
    have hμ_le : ∀ i, μ * v i ≤ u i := fun i ↦
      (le_div_iff₀ (hv i)).mp (Finset.inf'_le _ (Finset.mem_univ i))
    have hμ_eq : u j = μ * v j := ((eq_div_iff (hv j).ne').mp hj_min).symm
    have h1_le_μ : 1 ≤ μ := by
      by_contra hlt; push Not at hlt
      have h_strict : μ * sirsPhi v M α j < sirsPhi (μ • v) M α j :=
        smul_sirsPhi_lt_of_pos hα (mulVec_pos_of_isIrreducible hM hv j) ⟨hμ_pos, hlt⟩
      have h_mono : sirsPhi (μ • v) M α j ≤ sirsPhi u M α j :=
        sirsPhi_mono hM.nonneg hα (fun i ↦ (mul_pos hμ_pos (hv i)).le) hμ_le j
      rw [hfv, ← hμ_eq] at h_strict; rw [hfu] at h_mono
      exact lt_irrefl (u j) (h_strict.trans_le h_mono)
    exact fun i ↦ (one_mul (v i)).symm.trans_le
      ((mul_le_mul_of_nonneg_right h1_le_μ (hv i).le).trans (hμ_le i))
  exact le_antisymm (h_le y₂ y₁ hy₂ hy₁ hfix₂ hfix₁) (h_le y₁ y₂ hy₁ hy₂ hfix₁ hfix₂)
private theorem exists_subsolution_perronEigenvector [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hρ : 1 < M.perronRoot)
    {ξ₀ : V → ℝ} (hξ₀ : ∀ i, 0 < ξ₀ i) : ∃ (v : V → ℝ) (ε : ℝ),
      (∀ i, 0 < v i) ∧ M *ᵥ v = M.perronRoot • v ∧ 0 < ε ∧
      ε • v ∈ sirsBox α ∧ ε • v ≤ ξ₀ ∧ ε • v ≤ sirsPhi (ε • v) M α ∧ ∃ y_under_star ∈ sirsBox α,
        (∀ i, 0 < y_under_star i) ∧ sirsPhi y_under_star M α = y_under_star ∧
        Tendsto (sirsIter M α (ε • v)) atTop (𝓝 y_under_star) := by
  obtain ⟨r, hr_pos, hr_eq, v, _, hv, _, hMv, _, _⟩ := hM.exists_normalized_perron_eigenvectors
  rw [← hr_eq] at hρ ⊢; let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ min ((r - 1) / ((1 + α i) * r * v i)) (ξ₀ i / v i))
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro i _
    exact lt_min (div_pos (sub_pos.mpr hρ) (mul_pos (mul_pos (by linarith [hα i]) hr_pos) (hv i)))
      (div_pos (hξ₀ i) (hv i))
  have hε_bound : ∀ i, (1 + α i) * r * v i * ε ≤ r - 1 := fun i ↦ by
    have h1 : ε ≤ (r - 1) / ((1 + α i) * r * v i) :=
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _)
    have hpos : 0 < (1 + α i) * r * v i := mul_pos (mul_pos (by linarith [hα i]) hr_pos) (hv i)
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hpos).mp h1)
  have hε_le_ξ₀ : ε • v ≤ ξ₀ := fun i ↦
    (le_div_iff₀ (hv i)).mp ((Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _))
  have hε_box : ε • v ∈ sirsBox α := mem_sirsBox_iff.mpr fun i ↦ ⟨(mul_pos hε_pos (hv i)).le, by
    rw [Pi.smul_apply, smul_eq_mul, ← one_div, le_div_iff₀ (by linarith [hα i])]
    nlinarith [hε_bound i, hr_pos]⟩
  have hε_sub : ε • v ≤ sirsPhi (ε • v) M α := fun i ↦ by
    have hMε : (M *ᵥ (ε • v)) i = ε * r * v i := by
      rw [Matrix.mulVec_smul, hMv]; simp [mul_assoc, mul_comm, mul_left_comm]
    have h_prod_nn : 0 ≤ ε * r * v i := mul_nonneg (mul_nonneg hε_pos.le hr_pos.le) (hv i).le
    rw [sirsPhi_apply, hMε, Pi.smul_apply, smul_eq_mul, le_div_iff₀ (denom_pos (hα i) h_prod_nn)]
    nlinarith [hε_bound i, mul_pos hε_pos (hv i)]
  have h_mono := monotone_sirsIter_of_le_sirsPhi hM.nonneg hα
    (fun i ↦ (mem_sirsBox_iff.mp hε_box i).1) hε_sub
  have h_mem : ∀ k, sirsIter M α (ε • v) k ∈ sirsBox α := sirsIter_mem_sirsBox hM.nonneg hα hε_box
  let y_under_star : V → ℝ := fun i ↦ ⨆ k : ℕ, sirsIter M α (ε • v) k i
  have h_tend : Tendsto (sirsIter M α (ε • v)) atTop (𝓝 y_under_star) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (fun a b hab ↦ h_mono hab i)
      ⟨sirsYBar α i, by
        rintro _ ⟨k, rfl⟩; exact (sirsYBar_apply α i).symm ▸ (mem_sirsBox_iff.mp (h_mem k) i).2⟩
  have hy_box : y_under_star ∈ sirsBox α :=
    (isClosed_sirsBox α).mem_of_tendsto h_tend (Eventually.of_forall h_mem)
  have hy_fix : sirsPhi y_under_star M α = y_under_star := tendsto_nhds_unique
      (((continuousAt_sirsPhi hM.nonneg hα
        (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1)).tendsto).comp h_tend)
      (by simpa only [Function.comp_def, ← sirsIter_succ] using
        (tendsto_add_atTop_iff_nat 1).mpr h_tend)
  have hy_pos : ∀ i, 0 < y_under_star i := fun i ↦
    (mul_pos hε_pos (hv i)).trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds
      ((continuous_apply i).tendsto _ |>.comp h_tend)
      (Eventually.of_forall fun k ↦ by
        simpa only [Function.comp_apply, sirsIter_zero, Pi.smul_apply, smul_eq_mul] using
          h_mono (Nat.zero_le k) i))
  exact ⟨v, ε, hv, hMv, hε_pos, hε_box, hε_le_ξ₀, hε_sub,
    y_under_star, hy_box, hy_pos, hy_fix, h_tend⟩
/-- **Theorem 1(ii)**: Unique nonzero fixed point for $\lambda_M > 1$. -/
theorem existsUnique_pos_fixedPoint_of_one_lt_perronRoot [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hρ : 1 < M.perronRoot) :
    ∃! y : V → ℝ, y ∈ sirsBox α ∧ y ≠ 0 ∧ sirsPhi y M α = y := by
  obtain ⟨_, _, _, _, _, _, _, _, y_star, hy_box, hy_pos, hy_fix, _⟩ :=
    exists_subsolution_perronEigenvector hM hα hρ (sirsYBar_pos hα)
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine ⟨y_star, ⟨hy_box, fun h0 ↦ (hy_pos i₀).ne' (congrFun h0 i₀), hy_fix⟩, ?_⟩
  rintro y ⟨hy_b, hy_ne, hy_f⟩
  exact eq_of_sirsPhi_fixedPoint_pos hM hα
    (pos_of_sirsPhi_fixedPoint_ne_zero hM hα (fun i ↦ (mem_sirsBox_iff.mp hy_b i).1)
      hy_ne hy_f).1 hy_pos hy_f hy_fix
theorem tendsto_sirsIter_of_one_lt_perronRoot [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hρ : 1 < M.perronRoot)
    {y_star : V → ℝ} (hy_box : y_star ∈ sirsBox α) (hy_ne : y_star ≠ 0)
    (hy_fix : sirsPhi y_star M α = y_star)
    {ξ₀ : V → ℝ} (hξ₀ : ∀ i, 0 < ξ₀ i) : Tendsto (sirsIter M α ξ₀) atTop (𝓝 y_star) := by
  obtain ⟨y_bar_star, hy_bar_box, hy_bar_fix, h_tend_bar, h_max⟩ :=
    exists_tendsto_sirsIter_sirsYBar hM.nonneg hα
  obtain ⟨v, ε, _, _, _, hε_box, hε_le_ξ₀, _, y_under_star, _, hy_under_pos, hy_under_fix,
    h_tend_under⟩ := exists_subsolution_perronEigenvector hM hα hρ hξ₀
  have hy_pos :=
    (pos_of_sirsPhi_fixedPoint_ne_zero hM hα (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1)
      hy_ne hy_fix).1
  have hy_bar_pos : ∀ i, 0 < y_bar_star i := fun i ↦
    (hy_pos i).trans_le (h_max y_star hy_box hy_fix i)
  rw [eq_of_sirsPhi_fixedPoint_pos hM hα hy_under_pos hy_pos hy_under_fix hy_fix] at h_tend_under
  rw [eq_of_sirsPhi_fixedPoint_pos hM hα hy_bar_pos hy_pos hy_bar_fix hy_fix] at h_tend_bar
  have h_succ_tend : Tendsto (fun k ↦ sirsIter M α ξ₀ (k + 1)) atTop (𝓝 y_star) := by
    rw [tendsto_pi_nhds] at h_tend_under h_tend_bar ⊢; intro i
    have h_low : ∀ k, sirsIter M α (ε • v) (k + 1) i ≤ sirsIter M α ξ₀ (k + 1) i := fun k ↦
      sirsIter_mono_init hM.nonneg hα (fun j ↦ (mem_sirsBox_iff.mp hε_box j).1) hε_le_ξ₀ (k + 1) i
    have h_high : ∀ k, sirsIter M α ξ₀ (k + 1) i ≤ sirsIter M α (sirsYBar α) k i := fun k ↦ by
      rw [sirsIter_shift]
      have h1 := mem_sirsBox_iff.mp (sirsPhi_mem_sirsBox hM.nonneg hα (fun j ↦ (hξ₀ j).le))
      exact sirsIter_mono_init hM.nonneg hα (fun j ↦ (h1 j).1)
        (fun j ↦ (sirsYBar_apply α j).symm ▸ (h1 j).2) k i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_add_atTop_iff_nat 1).mpr (h_tend_under i)) (h_tend_bar i) h_low h_high
  exact (tendsto_add_atTop_iff_nat 1).mp h_succ_tend
theorem theorem_fixed_point_gt_one [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hρ : 1 < M.perronRoot) :
    ∃! y_star : V → ℝ, y_star ∈ sirsBox α ∧ y_star ≠ 0 ∧ sirsPhi y_star M α = y_star ∧
      (∀ i, 0 < y_star i ∧ y_star i < sirsYBar α i) ∧
      (∀ y ∈ sirsBox α, sirsPhi y M α = y ↔ y = 0 ∨ y = y_star) ∧
      ∀ ξ₀ : V → ℝ, (∀ i, 0 < ξ₀ i) → Tendsto (sirsIter M α ξ₀) atTop (𝓝 y_star) := by
  obtain ⟨y_star, ⟨hy_box, hy_ne, hy_fix⟩, hy_uniq⟩ :=
    existsUnique_pos_fixedPoint_of_one_lt_perronRoot hM hα hρ
  have hy_pos_lt :=
    pos_of_sirsPhi_fixedPoint_ne_zero hM hα (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1) hy_ne hy_fix
  refine ⟨y_star, ⟨hy_box, hy_ne, hy_fix, fun i ↦ ⟨hy_pos_lt.1 i, hy_pos_lt.2 i⟩,
    fun y hy ↦ ⟨fun hfy ↦ (em (y = 0)).imp_right fun hy0 ↦ hy_uniq y ⟨hy, hy0, hfy⟩, ?_⟩,
    fun ξ₀ hξ₀ ↦ tendsto_sirsIter_of_one_lt_perronRoot hM hα hρ hy_box hy_ne hy_fix hξ₀⟩,
    fun y hy ↦ hy_uniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩⟩
  rintro (rfl | rfl) <;> simp [hy_fix]
/-- **Theorem 1**: Fixed-point dichotomy for $\Phi$. -/
theorem theorem_fixed_point [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) : (M.perronRoot ≤ 1 →
      (∀ y ∈ sirsBox α, sirsPhi y M α = y ↔ y = 0) ∧
      ∀ ξ₀ ∈ sirsBox α, Tendsto (sirsIter M α ξ₀) atTop (𝓝 0)) ∧ (1 < M.perronRoot →
      ∃! y_star : V → ℝ, y_star ∈ sirsBox α ∧ y_star ≠ 0 ∧ sirsPhi y_star M α = y_star ∧
        (∀ i, 0 < y_star i ∧ y_star i < sirsYBar α i) ∧
        (∀ y ∈ sirsBox α, sirsPhi y M α = y ↔ y = 0 ∨ y = y_star) ∧
        ∀ ξ₀ : V → ℝ, (∀ i, 0 < ξ₀ i) → Tendsto (sirsIter M α ξ₀) atTop (𝓝 y_star)) :=
  ⟨theorem_fixed_point_le_one hM hα, theorem_fixed_point_gt_one hM hα⟩
/-- Monotonicity of fixed points of $\Phi$ in $(M, \alpha)$ (Corollary 1(iii)). -/
theorem fixedPoint_le_of_matrix_le_of_alpha_le [Nonempty V]
    {M₁ M₂ : Matrix V V ℝ} (hM₁ : ∀ i j, 0 ≤ M₁ i j) (hM₂ : M₂.IsIrreducible)
    (hM12 : ∀ i j, M₁ i j ≤ M₂ i j) {α₁ α₂ : V → ℝ} (hα₂ : ∀ i, 0 ≤ α₂ i) (hα21 : α₂ ≤ α₁)
    {y₁ y₂ : V → ℝ} (hy₁_box : y₁ ∈ sirsBox α₁) (hy₁_fix : sirsPhi y₁ M₁ α₁ = y₁)
    (hy₂_box : y₂ ∈ sirsBox α₂) (hy₂_ne : y₂ ≠ 0) (hy₂_fix : sirsPhi y₂ M₂ α₂ = y₂) : y₁ ≤ y₂ := by
  obtain ⟨y_bar₂, _, hy_bar₂_fix, h_tend₂, h_max₂⟩ :=
    exists_tendsto_sirsIter_sirsYBar hM₂.nonneg hα₂
  have hy₂_pos :=
    (pos_of_sirsPhi_fixedPoint_ne_zero hM₂ hα₂
      (fun i ↦ (mem_sirsBox_iff.mp hy₂_box i).1) hy₂_ne hy₂_fix).1
  have hy_bar₂_pos : ∀ i, 0 < y_bar₂ i := fun i ↦ (hy₂_pos i).trans_le (h_max₂ y₂ hy₂_box hy₂_fix i)
  rw [eq_of_sirsPhi_fixedPoint_pos hM₂ hα₂ hy_bar₂_pos hy₂_pos hy_bar₂_fix hy₂_fix] at h_tend₂
  have h_le_k : ∀ k, y₁ ≤ sirsIter M₂ α₂ (sirsYBar α₂) k := by
    intro k; induction k with
    | zero =>
      rw [sirsIter_zero]
      exact fun i ↦ ((mem_sirsBox_iff.mp hy₁_box i).2.trans_eq (sirsYBar_apply α₁ i).symm).trans
        (sirsYBar_antitone hα₂ hα21 i)
    | succ k ih =>
      rw [sirsIter_succ]
      have hy₁_nn : ∀ i, 0 ≤ y₁ i := fun i ↦ (mem_sirsBox_iff.mp hy₁_box i).1
      calc y₁ = sirsPhi y₁ M₁ α₁ := hy₁_fix.symm
        _ ≤ sirsPhi y₁ M₂ α₁ := sirsPhi_mono_matrix hM₁ hM12
            (fun i ↦ (hα₂ i).trans (hα21 i)) hy₁_nn
        _ ≤ sirsPhi y₁ M₂ α₂ := sirsPhi_antitone_alpha hM₂.nonneg hα₂ hα21 hy₁_nn
        _ ≤ sirsPhi (sirsIter M₂ α₂ (sirsYBar α₂) k) M₂ α₂ :=
            sirsPhi_mono hM₂.nonneg hα₂ hy₁_nn ih
  exact fun i ↦ le_of_tendsto_of_tendsto tendsto_const_nhds
    ((continuous_apply i).tendsto _ |>.comp h_tend₂) (Eventually.of_forall fun k ↦ h_le_k k i)
/-- **Corollary 1(iii)**: Monotonicity of the endemic infected
equilibrium $y^*$ in $[\gamma]^{-1} W$ (nondecreasing) and $[\delta]^{-1} \gamma$
(nonincreasing). -/
theorem corollario_sirs_equilibrium_mono [DecidableEq V] [Nonempty V]
    {W₁ W₂ : Matrix V V ℝ} (hW₁ : ∀ i j, 0 ≤ W₁ i j) (hW₂ : W₂.IsIrreducible)
    {γ₁ γ₂ δ₁ δ₂ : V → ℝ} (hγ₁ : ∀ i, 0 < γ₁ i) (hγ₂ : ∀ i, 0 < γ₂ i)
    (hδ₁ : ∀ i, 0 < δ₁ i) (hδ₂ : ∀ i, 0 < δ₂ i)
    (hM12 : ∀ i j, scaledInteractionMatrix W₁ γ₁ i j ≤ scaledInteractionMatrix W₂ γ₂ i j)
    (hα21 : rateRatio γ₂ δ₂ ≤ rateRatio γ₁ δ₁)
    {p₁ p₂ : SIRSState V} (hp₁ : IsSIRSEquilibrium W₁ γ₁ δ₁ p₁)
    (hp₂ : IsEndemicEquilibrium W₂ γ₂ δ₂ p₂) : p₁.2.1 ≤ p₂.2.1 := by
  rcases p₁ with ⟨x₁, y₁, z₁⟩; rcases p₂ with ⟨x₂, y₂, z₂⟩
  obtain ⟨hp₂_eq, hp₂_ne⟩ := isEndemicEquilibrium_iff.mp hp₂
  obtain ⟨hy₁_box, hy₁_fix, _, _⟩ := (equivalence_equilibrium_fixed hW₁ hγ₁ hδ₁ x₁ y₁ z₁).mp hp₁
  obtain ⟨hy₂_box, hy₂_fix, _, _⟩ :=
    (equivalence_equilibrium_fixed hW₂.nonneg hγ₂ hδ₂ x₂ y₂ z₂).mp hp₂_eq
  exact fixedPoint_le_of_matrix_le_of_alpha_le (scaledInteractionMatrix_nonneg hW₁ hγ₁)
    (isIrreducible_scaledInteractionMatrix hW₂ hγ₂) hM12 (rateRatio_nonneg hγ₂ hδ₂) hα21
    hy₁_box hy₁_fix.symm hy₂_box hp₂_ne hy₂_fix.symm
/-! ### 4. Corollary 1, Remark 1, and Example 1 (Section III) -/
/-- **Corollary 1(i)**: Unique equilibrium when $R_0 \le 1$. -/
theorem corollario_sirs_equilibrium_le_one [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR₀ : basicReproductionNumber W γ ≤ 1) (p : SIRSState V) :
    IsSIRSEquilibrium W γ δ p ↔ p = diseaseFreeEquilibrium V := by
  rw [basicReproductionNumber_def] at hR₀
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ isSIRSEquilibrium_diseaseFreeEquilibrium W γ δ⟩
  rcases p with ⟨x, y, z⟩
  obtain ⟨hy_box, hy_fix, hz, hx⟩ := (equivalence_equilibrium_fixed hW.nonneg hγ hδ x y z).mp hp
  have hM := isIrreducible_scaledInteractionMatrix hW hγ; have hy0 : y = 0 :=
    ((theorem_fixed_point_le_one hM (rateRatio_nonneg hγ hδ) hR₀).1 y hy_box).mp hy_fix.symm
  subst hy0; exact Prod.ext (funext fun i ↦ by simp [hx i, diseaseFreeEquilibrium_fst])
    (Prod.ext (by simp [diseaseFreeEquilibrium_snd_fst])
      (funext fun i ↦ by simp [hz i, diseaseFreeEquilibrium_snd_snd]))
/-- **Corollary 1(ii)**: Unique endemic equilibrium when $R_0 > 1$. -/
theorem corollario_sirs_equilibrium_gt_one [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR₀ : 1 < basicReproductionNumber W γ) :
    ∃! p_star : SIRSState V, IsEndemicEquilibrium W γ δ p_star ∧
      (∀ i, 0 < p_star.1 i ∧ 0 < p_star.2.1 i ∧ 0 < p_star.2.2 i) ∧
      p_star.2.1 ∈ sirsBox (rateRatio γ δ) ∧
      p_star.2.1 = sirsPhi p_star.2.1 (scaledInteractionMatrix W γ) (rateRatio γ δ) ∧
      p_star = sirsEquilibriumOfFixedPoint γ δ p_star.2.1 ∧
      ∀ p : SIRSState V, IsSIRSEquilibrium W γ δ p ↔ p = diseaseFreeEquilibrium V ∨ p = p_star := by
  rw [basicReproductionNumber_def] at hR₀
  have hM := isIrreducible_scaledInteractionMatrix hW hγ
  obtain ⟨y_star, ⟨hy_box, hy_ne, hy_fix, hy_pos_lt, hy_iff, _⟩, _⟩ :=
    theorem_fixed_point_gt_one hM (rateRatio_nonneg hγ hδ) hR₀
  let p_star : SIRSState V := sirsEquilibriumOfFixedPoint γ δ y_star
  have hp_eq : IsSIRSEquilibrium W γ δ p_star :=
    isSIRSEquilibrium_sirsEquilibriumOfFixedPoint hW.nonneg hγ hδ
      (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1) hy_fix.symm
  have hp_end : IsEndemicEquilibrium W γ δ p_star := isEndemicEquilibrium_iff.mpr ⟨hp_eq, hy_ne⟩
  have hp_pos : ∀ i, 0 < p_star.1 i ∧ 0 < p_star.2.1 i ∧ 0 < p_star.2.2 i := fun i ↦ by
    obtain ⟨hy_i_pos, hy_i_lt⟩ := hy_pos_lt i
    rw [sirsYBar_apply, rateRatio_apply] at hy_i_lt
    have h1α : 0 < 1 + γ i / δ i := by linarith [div_pos (hγ i) (hδ i)]
    have hprod_lt : (1 + γ i / δ i) * y_star i < 1 :=
      (mul_lt_mul_of_pos_left hy_i_lt h1α).trans_eq (mul_inv_cancel₀ h1α.ne')
    exact ⟨by dsimp [p_star, sirsEquilibriumOfFixedPoint]; linarith,
      hy_i_pos, mul_pos (div_pos (hγ i) (hδ i)) hy_i_pos⟩
  have h_all_eq : ∀ p : SIRSState V,
      IsSIRSEquilibrium W γ δ p ↔ p = diseaseFreeEquilibrium V ∨ p = p_star := by
    rintro ⟨x, y, z⟩; rw [equivalence_equilibrium_fixed hW.nonneg hγ hδ x y z]
    constructor
    · rintro ⟨hy_b, hy_f, hz, hx⟩; rcases (hy_iff y hy_b).mp hy_f.symm with rfl | rfl
      · exact Or.inl (Prod.ext (funext fun i ↦ by simp [hx i, diseaseFreeEquilibrium_fst])
          (Prod.ext (by simp [diseaseFreeEquilibrium_snd_fst])
            (funext fun i ↦ by simp [hz i, diseaseFreeEquilibrium_snd_snd])))
      · exact Or.inr (Prod.ext (funext hx) (Prod.ext rfl (funext hz)))
    · rintro (h_dfe | h_end)
      · exact (equivalence_equilibrium_fixed hW.nonneg hγ hδ x y z).mp
          (h_dfe ▸ isSIRSEquilibrium_diseaseFreeEquilibrium W γ δ)
      · exact (equivalence_equilibrium_fixed hW.nonneg hγ hδ x y z).mp (h_end ▸ hp_eq)
  refine ⟨p_star, ⟨hp_end, hp_pos, hy_box, hy_fix.symm, rfl, h_all_eq⟩, ?_⟩
  rintro ⟨x, y, z⟩ ⟨h_end_xyz, _⟩
  obtain ⟨h_eq, hy_ne'⟩ := isEndemicEquilibrium_iff.mp h_end_xyz
  rcases (h_all_eq (x, y, z)).mp h_eq with h_dfe | h_end
  · exact False.elim (hy_ne' (by
      simpa [diseaseFreeEquilibrium_snd_fst] using congrArg (fun p : SIRSState V ↦ p.2.1) h_dfe))
  · exact h_end
/-- **Corollary 1**: Equilibrium dichotomy via $R_0$ and
monotonicity of the endemic equilibrium $y^*$ in $[\gamma]^{-1} W$ and $[\delta]^{-1} \gamma$. -/
theorem corollario_sirs_equilibrium [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) : (basicReproductionNumber W γ ≤ 1 →
      ∀ p : SIRSState V, IsSIRSEquilibrium W γ δ p ↔ p = diseaseFreeEquilibrium V) ∧
    (1 < basicReproductionNumber W γ → ∃! p_star : SIRSState V, IsEndemicEquilibrium W γ δ p_star ∧
        (∀ i, 0 < p_star.1 i ∧ 0 < p_star.2.1 i ∧ 0 < p_star.2.2 i) ∧
        p_star.2.1 ∈ sirsBox (rateRatio γ δ) ∧
        p_star.2.1 = sirsPhi p_star.2.1 (scaledInteractionMatrix W γ) (rateRatio γ δ) ∧
        p_star = sirsEquilibriumOfFixedPoint γ δ p_star.2.1 ∧
        ∀ p : SIRSState V, IsSIRSEquilibrium W γ δ p ↔ p = diseaseFreeEquilibrium V ∨ p = p_star) ∧
    (∀ {W₂ : Matrix V V ℝ} {γ₂ δ₂ : V → ℝ} {p₁ p₂ : SIRSState V}, W₂.IsIrreducible →
      (∀ i, 0 < γ₂ i) → (∀ i, 0 < δ₂ i) →
      (∀ i j, scaledInteractionMatrix W γ i j ≤ scaledInteractionMatrix W₂ γ₂ i j) →
      rateRatio γ₂ δ₂ ≤ rateRatio γ δ →
      IsSIRSEquilibrium W γ δ p₁ → IsEndemicEquilibrium W₂ γ₂ δ₂ p₂ → p₁.2.1 ≤ p₂.2.1) :=
  ⟨corollario_sirs_equilibrium_le_one hW hγ hδ, corollario_sirs_equilibrium_gt_one hW hγ hδ,
   fun hW₂ hγ₂ hδ₂ hM hα hp₁ hp₂ ↦
     corollario_sirs_equilibrium_mono hW.nonneg hW₂ hγ hγ₂ hδ hδ₂ hM hα hp₁ hp₂⟩
/-- **Remark 1**: Monotone envelope iterations converging to $y^*$. -/
theorem remark_monotone_envelope_iterations [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (hρ : 1 < M.perronRoot)
    {y_star : V → ℝ} (hy_box : y_star ∈ sirsBox α) (hy_ne : y_star ≠ 0)
    (hy_fix : sirsPhi y_star M α = y_star) :
    Antitone (sirsIter M α (sirsYBar α)) ∧ (∀ k, y_star ≤ sirsIter M α (sirsYBar α) k) ∧
    Tendsto (sirsIter M α (sirsYBar α)) atTop (𝓝 y_star) ∧
    ∃ (v : V → ℝ) (ε : ℝ), (∀ i, 0 < v i) ∧ M *ᵥ v = M.perronRoot • v ∧ 0 < ε ∧
      Monotone (sirsIter M α (ε • v)) ∧ (∀ k, sirsIter M α (ε • v) k ≤ y_star) ∧
      Tendsto (sirsIter M α (ε • v)) atTop (𝓝 y_star) := by
  have hy_pos :=
    (pos_of_sirsPhi_fixedPoint_ne_zero hM hα (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1)
      hy_ne hy_fix).1
  have h_upper_le : ∀ k, y_star ≤ sirsIter M α (sirsYBar α) k := fun k ↦
    sirsIter_eq_of_fixedPoint hy_fix k ▸
      sirsIter_mono_init hM.nonneg hα (fun i ↦ (mem_sirsBox_iff.mp hy_box i).1)
        (fun i ↦ (sirsYBar_apply α i).symm ▸ (mem_sirsBox_iff.mp hy_box i).2) k
  obtain ⟨v, ε, hv, hMv, hε_pos, hε_box, hε_le_y, hε_sub, _⟩ :=
    exists_subsolution_perronEigenvector hM hα hρ hy_pos
  have h_lower_le : ∀ k, sirsIter M α (ε • v) k ≤ y_star := fun k ↦
    sirsIter_eq_of_fixedPoint hy_fix k ▸
      sirsIter_mono_init hM.nonneg hα (fun i ↦ (mem_sirsBox_iff.mp hε_box i).1) hε_le_y k
  refine ⟨antitone_sirsIter_sirsYBar hM.nonneg hα, h_upper_le,
    tendsto_sirsIter_of_one_lt_perronRoot hM hα hρ hy_box hy_ne hy_fix (sirsYBar_pos hα),
    v, ε, hv, hMv, hε_pos,
    monotone_sirsIter_of_le_sirsPhi hM.nonneg hα (fun i ↦ (mem_sirsBox_iff.mp hε_box i).1) hε_sub,
    h_lower_le,
    tendsto_sirsIter_of_one_lt_perronRoot hM hα hρ hy_box hy_ne hy_fix
      (fun i ↦ mul_pos hε_pos (hv i))⟩

/-- **Remark 1 (`\label{algo}`, Equation (10))**: When $R_0 > 1$, the distributed iteration
$\xi_{k+1} = \Phi(\xi_k, [\gamma]^{-1} W, [\delta]^{-1} \gamma)$ converges to the infected
component $y^*$ of the endemic equilibrium from any strictly positive initial vector
$\xi_0 > \mathbf{0}$. -/
theorem remark_algo_convergence [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR₀ : 1 < basicReproductionNumber W γ) {p_star : SIRSState V}
    (hp_star : IsEndemicEquilibrium W γ δ p_star) {ξ₀ : V → ℝ} (hξ₀ : ∀ i, 0 < ξ₀ i) :
    Tendsto (sirsIter (scaledInteractionMatrix W γ) (rateRatio γ δ) ξ₀) atTop (𝓝 p_star.2.1) := by
  rw [basicReproductionNumber_def] at hR₀
  rcases p_star with ⟨x_star, y_star, z_star⟩
  obtain ⟨hp_eq, hy_ne⟩ := isEndemicEquilibrium_iff.mp hp_star
  obtain ⟨hy_box, hy_fix, _, _⟩ :=
    (equivalence_equilibrium_fixed hW.nonneg hγ hδ x_star y_star z_star).mp hp_eq
  exact tendsto_sirsIter_of_one_lt_perronRoot (isIrreducible_scaledInteractionMatrix hW hγ)
    (rateRatio_nonneg hγ hδ) hR₀ hy_box hy_ne hy_fix.symm hξ₀
/-- **Example 1**: Out-regular $R_0 = d / \bar{\gamma}$. -/
theorem basicReproductionNumber_of_outRegular [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsIrreducible) {d γ_bar : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ_bar)
    (hrow : ∀ i, ∑ j, W i j = d) : basicReproductionNumber W (fun _ ↦ γ_bar) = d / γ_bar := by
  rw [basicReproductionNumber_def]
  have hM := isIrreducible_scaledInteractionMatrix hW (fun _ : V ↦ hγ)
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hM (div_nonneg hd hγ.le)
    (u := fun _ : V ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext i; simp only [mulVec, dotProduct, scaledInteractionMatrix_apply, mul_one, ← Finset.mul_sum,
    hrow i, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
/-- **Example 1**: Explicit out-regular endemic equilibrium. -/
theorem out_regular_endemic_equilibrium [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsIrreducible) {d γ_bar δ_bar : ℝ}
    (hγ : 0 < γ_bar) (hδ : 0 < δ_bar) (hd : γ_bar < d) (hrow : ∀ i, ∑ j, W i j = d) :
    let y_val : ℝ := (d - γ_bar) / (d * (1 + γ_bar / δ_bar))
    let p_star : SIRSState V := (fun _ ↦ γ_bar / d, fun _ ↦ y_val, fun _ ↦ (γ_bar / δ_bar) * y_val)
    IsEndemicEquilibrium W (fun _ ↦ γ_bar) (fun _ ↦ δ_bar) p_star ∧
    ∀ p : SIRSState V,
      IsEndemicEquilibrium W (fun _ ↦ γ_bar) (fun _ ↦ δ_bar) p ↔ p = p_star := by
  classical
  intro y_val p_star; have hd_pos : 0 < d := hγ.trans hd
  have h1α_pos : 0 < 1 + γ_bar / δ_bar := by linarith [div_pos hγ hδ]
  have hy_pos : 0 < y_val := div_pos (sub_pos.mpr hd) (mul_pos hd_pos h1α_pos)
  have hd_ne : d ≠ 0 := hd_pos.ne'; have hγ_ne : γ_bar ≠ 0 := hγ.ne'; have h1α_ne := h1α_pos.ne'
  have h_pstar_eq : p_star =
      sirsEquilibriumOfFixedPoint (fun _ ↦ γ_bar) (fun _ ↦ δ_bar) (fun _ ↦ y_val) := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext rfl rfl)
    dsimp [p_star, y_val, sirsEquilibriumOfFixedPoint]; field_simp; ring
  have hy_fix : (fun _ : V ↦ y_val) = sirsPhi (fun _ : V ↦ y_val)
      (scaledInteractionMatrix W (fun _ ↦ γ_bar)) (rateRatio (fun _ ↦ γ_bar) (fun _ ↦ δ_bar)) := by
    ext i; have hMy : (scaledInteractionMatrix W (fun _ ↦ γ_bar) *ᵥ (fun _ : V ↦ y_val)) i =
        (d / γ_bar) * y_val := by
      simp only [mulVec, dotProduct, scaledInteractionMatrix_apply, ← Finset.sum_mul,
        ← Finset.mul_sum, hrow i, div_eq_inv_mul]
    rw [sirsPhi_apply, hMy, rateRatio_apply]; dsimp [y_val]; field_simp; ring
  have hp_eq : IsSIRSEquilibrium W (fun _ ↦ γ_bar) (fun _ ↦ δ_bar) p_star :=
    h_pstar_eq ▸ isSIRSEquilibrium_sirsEquilibriumOfFixedPoint hW.nonneg
      (fun _ ↦ hγ) (fun _ ↦ hδ) (fun _ ↦ hy_pos.le) hy_fix
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hp_end : IsEndemicEquilibrium W (fun _ ↦ γ_bar) (fun _ ↦ δ_bar) p_star :=
    isEndemicEquilibrium_iff.mpr ⟨hp_eq, fun h0 ↦ hy_pos.ne' (congrFun h0 i₀)⟩
  have hR₀ : 1 < basicReproductionNumber W (fun _ ↦ γ_bar) := by
    rw [basicReproductionNumber_of_outRegular hW hd_pos.le hγ hrow]; exact (one_lt_div hγ).mpr hd
  obtain ⟨q_star, hq_spec, _⟩ := corollario_sirs_equilibrium_gt_one hW (fun _ ↦ hγ) (fun _ ↦ hδ) hR₀
  refine ⟨hp_end, fun p ↦ ⟨fun hp ↦ ?_, fun h ↦ h ▸ hp_end⟩⟩
  obtain ⟨hp_eq', hp_ne'⟩ := isEndemicEquilibrium_iff.mp hp
  obtain ⟨hpend_eq, hpend_ne⟩ := isEndemicEquilibrium_iff.mp hp_end
  rcases (hq_spec.2.2.2.2.2 p).mp hp_eq' with h_dfe | h_q
  · exact False.elim (by simp [h_dfe, diseaseFreeEquilibrium_snd_fst] at hp_ne')
  · rcases (hq_spec.2.2.2.2.2 p_star).mp hpend_eq with h_dfe' | h_q'
    · exact False.elim (by simp [h_dfe', diseaseFreeEquilibrium_snd_fst] at hpend_ne)
    · exact h_q.trans h_q'.symm
end
end Papers.arxiv_2604_21065
