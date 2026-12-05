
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

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2604_21065.Defs
public import Papers.arxiv_2604_21065.DiseaseFreeStability
public import Papers.arxiv_2604_21065.Equilibria

/-!
# Local Asymptotic Stability of the Endemic Equilibrium (`arXiv:2604.21065v1`, Section IV-B)

This module formalizes Section IV-B (Lemma 5 `\label{lemma:S_invertible}` and Theorem 3(ii)
`\label{theo:stability-END}`) and Appendix F of Giulia Gatti and
Giacomo Como, *"On the dynamic behavior of the network SIRS epidemic model"*
(`arXiv:2604.21065v1`):

1. **Endemic equilibrium positivity and spectral margin $\eta$** (Equation (13)):
   strict positivity $x^*, y^*, z^*, W y^* > \mathbf{0}$ and $\eta > 0$ (`endemicEta`,
   `endemicEta_pos`).
2. **Schur complement $S(\lambda)$ and Lemma 5** (`\label{lemma:S_invertible}`, Appendix F):
   $S(\lambda)$ (`endemicSchurMatrix`), $H(\lambda) = S(\lambda)[y^*]$
   (`endemicScaledSchurMatrix`), Gershgorin localization in $\{\mathrm{Re}(\mu) < 0\}$, and
   invertibility of $S(\lambda)$ for $\mathrm{Re}(\lambda) > -\eta$ (`lemma_S_invertible`).
3. **Endemic Jacobian $\nabla f(y^*, z^*)$, Hurwitz stability, and Theorem 3(ii)**:
   Schur determinant identity (`det_endemicJacobianMatrix_sub_smul_eq`), Hurwitz stability
   (`isHurwitzStable_endemicJacobianMatrix`), Fréchet derivative
   (`hasFDerivAt_sirsReducedVectorField`), and local exponential / asymptotic stability
   (`theo_stability_END_ii_reduced`, `theo_stability_END_ii`).
-/

public section

namespace Papers.arxiv_2604_21065

open Filter Function Matrix Metric Polynomial Real Set Topology
open scoped Matrix NNReal Topology

noncomputable section

variable {V : Type*} [Fintype V]

/-! ### 1. Endemic Equilibrium Positivity and Spectral Margin $\eta$ (Equation (13)) -/

/-- Componentwise characterization of an equilibrium $(x^*, y^*, z^*) \in \mathcal{X}$. -/
theorem isSIRSEquilibrium_iff_componentwise {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : SIRSState V} :
    IsSIRSEquilibrium W γ δ p ↔
      p ∈ sirsStateSpace V ∧ (∀ i, (W *ᵥ p.2.1) i * p.1 i = γ i * p.2.1 i) ∧
        (∀ i, γ i * p.2.1 i = δ i * p.2.2 i) := by
  rw [isSIRSEquilibrium_iff]
  refine ⟨fun ⟨hp, h0⟩ ↦ ⟨hp, fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hp, hy, hz⟩ ↦ ⟨hp, ?_⟩⟩
  · have h2 := congrFun (congrArg (fun q : SIRSState V ↦ q.2.1) h0) i
    rw [sirsVectorField_snd_fst] at h2
    simp only [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply] at h2; linarith
  · have h3 := congrFun (congrArg (fun q : SIRSState V ↦ q.2.2) h0) i
    rw [sirsVectorField_snd_snd] at h3
    simp only [Prod.snd_zero, Pi.zero_apply] at h3; linarith
  · refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · rw [sirsVectorField_fst]; simp only [Prod.fst_zero, Pi.zero_apply]; linarith [hy i, hz i]
    · rw [sirsVectorField_snd_fst]; simp only [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]
      linarith [hy i]
    · rw [sirsVectorField_snd_snd]; simp only [Prod.snd_zero, Pi.zero_apply]; linarith [hz i]

theorem IsSIRSEquilibrium.mem_sirsStateSpace {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : SIRSState V}
    (hp : IsSIRSEquilibrium W γ δ p) : p ∈ sirsStateSpace V := (isSIRSEquilibrium_iff.mp hp).1

theorem IsSIRSEquilibrium.mulVec_mul_x_eq {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : SIRSState V}
    (hp : IsSIRSEquilibrium W γ δ p) (i : V) :
    (W *ᵥ p.2.1) i * p.1 i = γ i * p.2.1 i := (isSIRSEquilibrium_iff_componentwise.mp hp).2.1 i

theorem IsSIRSEquilibrium.gamma_mul_y_eq {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : SIRSState V}
    (hp : IsSIRSEquilibrium W γ δ p) (i : V) :
    γ i * p.2.1 i = δ i * p.2.2 i := (isSIRSEquilibrium_iff_componentwise.mp hp).2.2 i

theorem IsSIRSEquilibrium.sirsReducedVectorField_eq_zero {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : SIRSState V} (hp : IsSIRSEquilibrium W γ δ p) :
    sirsReducedVectorField W γ δ (sirsToReduced p) = 0 := by
  obtain ⟨hp_mem, hp_vf⟩ := isSIRSEquilibrium_iff.mp hp
  rw [← sirsToReduced_sirsVectorField hp_mem, hp_vf, sirsToReduced_def]; rfl

private theorem y_pos_of_adj_of_isSIRSEquilibrium {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hδ : ∀ i, 0 < δ i) {p : SIRSState V} (hp : IsSIRSEquilibrium W γ δ p)
    {i j : V} (hij : 0 < W i j) (hyj : 0 < p.2.1 j) : 0 < p.2.1 i := by
  obtain ⟨hnonneg, hsum⟩ := mem_sirsStateSpace_iff.mp hp.mem_sirsStateSpace
  obtain ⟨hx_nonneg, hy_nonneg, hz_nonneg⟩ := hnonneg i
  by_contra hyi_le
  have hyi0 : p.2.1 i = 0 := le_antisymm (not_lt.mp hyi_le) hy_nonneg
  have hzi0 : p.2.2 i = 0 := by
    have h1 := hp.gamma_mul_y_eq i; rw [hyi0, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (hδ i).ne'
  have hxi1 : p.1 i = 1 := by linarith [hsum i]
  have hWy_pos : 0 < (W *ᵥ p.2.1) i :=
    lt_of_lt_of_le (mul_pos hij hyj)
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hW i k) (hnonneg k).2.1) (Finset.mem_univ j))
  have h2 := hp.mulVec_mul_x_eq i
  rw [hxi1, mul_one, hyi0, mul_zero] at h2
  exact hWy_pos.ne' h2

private theorem y_pos_of_pow_pos_of_isSIRSEquilibrium [DecidableEq V] {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {γ δ : V → ℝ} (hδ : ∀ i, 0 < δ i) {p : SIRSState V}
    (hp : IsSIRSEquilibrium W γ δ p) :
    ∀ {k : ℕ}, 0 < k → ∀ {i j : V}, 0 < (W ^ k) i j → 0 < p.2.1 j → 0 < p.2.1 i
  | 1, _, i, j, hij, hyj => by
    rw [pow_one] at hij; exact y_pos_of_adj_of_isSIRSEquilibrium hW hδ hp hij hyj
  | k + 1 + 1, _, i, j, hij, hyj => by
    rw [pow_succ', Matrix.mul_apply] at hij
    obtain ⟨l, _, hne_l⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij.ne'
    have hWil : 0 < W i l := lt_of_le_of_ne (hW i l) (Ne.symm (left_ne_zero_of_mul hne_l))
    have hWklj : 0 < (W ^ (k + 1)) l j :=
      lt_of_le_of_ne (Matrix.pow_apply_nonneg hW (k + 1) l j) (Ne.symm (right_ne_zero_of_mul hne_l))
    exact y_pos_of_adj_of_isSIRSEquilibrium hW hδ hp hWil
      (y_pos_of_pow_pos_of_isSIRSEquilibrium hW hδ hp (Nat.succ_pos k) hWklj hyj)

/-- At any endemic equilibrium $(x^*, y^*, z^*)$ with irreducible $W$ and $\delta > \mathbf{0}$,
$y^*_i > 0$ for all $i \in \mathcal{V}$. -/
theorem IsEndemicEquilibrium.y_pos {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hδ : ∀ i, 0 < δ i) {p : SIRSState V}
    (hp : IsEndemicEquilibrium W γ δ p) (i : V) : 0 < p.2.1 i := by
  classical
  obtain ⟨hp_eq, hy_ne⟩ := isEndemicEquilibrium_iff.mp hp
  obtain ⟨hnonneg, _⟩ := mem_sirsStateSpace_iff.mp hp_eq.mem_sirsStateSpace
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy_ne
  have hyj : 0 < p.2.1 j := lt_of_le_of_ne (hnonneg j).2.1 (Ne.symm hj)
  obtain ⟨k, hk_pos, hWk_pos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hW.nonneg).mp hW i j
  exact y_pos_of_pow_pos_of_isSIRSEquilibrium hW.nonneg hδ hp_eq hk_pos hWk_pos hyj

/-- At any endemic equilibrium $(x^*, y^*, z^*)$ with irreducible $W$ and $\gamma, \delta > 0$,
$z^*_i > 0$ for all $i \in \mathcal{V}$. -/
theorem IsEndemicEquilibrium.z_pos {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : SIRSState V}
    (hp : IsEndemicEquilibrium W γ δ p) (i : V) : 0 < p.2.2 i := by
  have h1 : 0 < δ i * p.2.2 i := by
    rw [← (isEndemicEquilibrium_iff.mp hp).1.gamma_mul_y_eq i]
    exact mul_pos (hγ i) (hp.y_pos hW hδ i)
  exact pos_of_mul_pos_right h1 (hδ i).le

/-- At any endemic equilibrium $(x^*, y^*, z^*)$ with irreducible $W$ and $\gamma, \delta > 0$,
$x^*_i > 0$ for all $i \in \mathcal{V}$. -/
theorem IsEndemicEquilibrium.x_pos {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : SIRSState V}
    (hp : IsEndemicEquilibrium W γ δ p) (i : V) : 0 < p.1 i := by
  obtain ⟨hp_eq, _⟩ := isEndemicEquilibrium_iff.mp hp
  obtain ⟨hnonneg, _⟩ := mem_sirsStateSpace_iff.mp hp_eq.mem_sirsStateSpace
  have hWy_nonneg : 0 ≤ (W *ᵥ p.2.1) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.nonneg i j) (hnonneg j).2.1
  have h1 : 0 < (W *ᵥ p.2.1) i * p.1 i := by
    rw [hp_eq.mulVec_mul_x_eq i]; exact mul_pos (hγ i) (hp.y_pos hW hδ i)
  exact pos_of_mul_pos_right h1 hWy_nonneg

/-- At any endemic equilibrium $(x^*, y^*, z^*)$ with irreducible $W$ and $\gamma, \delta > 0$,
$(W y^*)_i > 0$ for all $i \in \mathcal{V}$. -/
theorem IsEndemicEquilibrium.mulVec_y_pos {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : SIRSState V}
    (hp : IsEndemicEquilibrium W γ δ p) (i : V) : 0 < (W *ᵥ p.2.1) i := by
  obtain ⟨hp_eq, _⟩ := isEndemicEquilibrium_iff.mp hp
  obtain ⟨hnonneg, _⟩ := mem_sirsStateSpace_iff.mp hp_eq.mem_sirsStateSpace
  have h1 : 0 < (W *ᵥ p.2.1) i * p.1 i := by
    rw [hp_eq.mulVec_mul_x_eq i]; exact mul_pos (hγ i) (hp.y_pos hW hδ i)
  exact pos_of_mul_pos_left h1 (hnonneg i).1

/-- For any positive vector $y > \mathbf{0}$ and irreducible matrix $W$, $(W y)_i > 0$. -/
theorem mulVec_pos_of_isIrreducible {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {y : V → ℝ} (hy : ∀ i, 0 < y i) (i : V) : 0 < (W *ᵥ y) i := by
  classical
  obtain ⟨k, hk_pos, hWk_pos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hW.nonneg).mp hW i i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  rw [pow_succ', Matrix.mul_apply] at hWk_pos
  obtain ⟨j, _, hne_j⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWk_pos.ne'
  have hWij : 0 < W i j := lt_of_le_of_ne (hW.nonneg i j) (Ne.symm (left_ne_zero_of_mul hne_j))
  exact lt_of_lt_of_le (mul_pos hWij (hy j))
    (Finset.single_le_sum (fun l _ ↦ mul_nonneg (hW.nonneg i l) (hy l).le) (Finset.mem_univ j))

/-- Endemic spectral margin $\eta = \min_{i \in \mathcal{V}} \min\{(W y^*)_i, \delta_i\}$
(Equation (13)). -/
def endemicEta [Nonempty V] (W : Matrix V V ℝ) (δ yStar : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min ((W *ᵥ yStar) i) (δ i))

theorem endemicEta_def [Nonempty V] (W : Matrix V V ℝ) (δ yStar : V → ℝ) :
    endemicEta W δ yStar =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min ((W *ᵥ yStar) i) (δ i)) := by rfl

theorem endemicEta_le_min [Nonempty V] (W : Matrix V V ℝ) (δ yStar : V → ℝ) (i : V) :
    endemicEta W δ yStar ≤ min ((W *ᵥ yStar) i) (δ i) := Finset.inf'_le _ (Finset.mem_univ i)

theorem endemicEta_le_mulVec [Nonempty V] (W : Matrix V V ℝ) (δ yStar : V → ℝ) (i : V) :
    endemicEta W δ yStar ≤ (W *ᵥ yStar) i :=
  (endemicEta_le_min W δ yStar i).trans (min_le_left _ _)

theorem endemicEta_le_delta [Nonempty V] (W : Matrix V V ℝ) (δ yStar : V → ℝ) (i : V) :
    endemicEta W δ yStar ≤ δ i :=
  (endemicEta_le_min W δ yStar i).trans (min_le_right _ _)

theorem lt_endemicEta_iff [Nonempty V] {W : Matrix V V ℝ} {δ yStar : V → ℝ} {c : ℝ} :
    c < endemicEta W δ yStar ↔ ∀ i : V, c < (W *ᵥ yStar) i ∧ c < δ i := by
  simp [endemicEta, Finset.lt_inf'_iff]

/-- For irreducible $W$, $\delta > \mathbf{0}$, and $y^* > \mathbf{0}$, $\eta > 0$. -/
theorem endemicEta_pos [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {δ yStar : V → ℝ} (hδ : ∀ i, 0 < δ i) (hy : ∀ i, 0 < yStar i) :
    0 < endemicEta W δ yStar :=
  lt_endemicEta_iff.mpr fun i ↦ ⟨mulVec_pos_of_isIrreducible hW hy i, hδ i⟩

/-- At any endemic equilibrium $p^* = (x^*, y^*, z^*)$, $\eta > 0$. -/
theorem IsEndemicEquilibrium.endemicEta_pos [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hδ : ∀ i, 0 < δ i) {p : SIRSState V}
    (hp : IsEndemicEquilibrium W γ δ p) : 0 < endemicEta W δ p.2.1 :=
  Papers.arxiv_2604_21065.endemicEta_pos hW hδ (hp.y_pos hW hδ)

/-! ### 2. Schur Complement Matrix $S(\lambda)$ and Lemma 5 -/

/-- The parameterized Schur complement matrix $S(\lambda)$ (Lemma 5 and Equation (14)):
$S(\lambda) = [x^*] W - [W y^*] - [\gamma] - \lambda I -
  [\gamma]([\delta] + \lambda I)^{-1}[W y^*]$. -/
def endemicSchurMatrix [DecidableEq V] (W : Matrix V V ℝ) (γ δ xStar yStar : V → ℝ) (s : ℂ) :
    Matrix V V ℂ :=
  Matrix.diagonal (fun i ↦ (xStar i : ℂ)) * W.map (algebraMap ℝ ℂ) -
    Matrix.diagonal (fun i ↦ ((W *ᵥ yStar) i : ℂ)) -
    Matrix.diagonal (fun i ↦ (γ i : ℂ)) - s • (1 : Matrix V V ℂ) -
    Matrix.diagonal (fun i ↦ (γ i : ℂ) * ((δ i : ℂ) + s)⁻¹ * ((W *ᵥ yStar) i : ℂ))

@[simp]
theorem endemicSchurMatrix_apply_diag [DecidableEq V] (W : Matrix V V ℝ) (γ δ xStar yStar : V → ℝ)
    (s : ℂ) (k : V) :
    endemicSchurMatrix W γ δ xStar yStar s k k =
      (xStar k : ℂ) * (W k k : ℂ) - ((W *ᵥ yStar) k : ℂ) - (γ k : ℂ) - s -
        (γ k : ℂ) * ((δ k : ℂ) + s)⁻¹ * ((W *ᵥ yStar) k : ℂ) := by
  simp [endemicSchurMatrix, Matrix.diagonal_mul]

theorem endemicSchurMatrix_apply_offDiag [DecidableEq V] (W : Matrix V V ℝ)
    (γ δ xStar yStar : V → ℝ) (s : ℂ) {k j : V} (hkj : k ≠ j) :
    endemicSchurMatrix W γ δ xStar yStar s k j = (xStar k : ℂ) * (W k j : ℂ) := by
  simp [endemicSchurMatrix, Matrix.diagonal_mul, hkj, Matrix.one_apply_ne hkj]

/-- Column-scaled Schur complement matrix $H(\lambda) = S(\lambda)[y^*]$ (Appendix F, p. 7). -/
def endemicScaledSchurMatrix [DecidableEq V] (W : Matrix V V ℝ) (γ δ xStar yStar : V → ℝ) (s : ℂ) :
    Matrix V V ℂ :=
  endemicSchurMatrix W γ δ xStar yStar s * Matrix.diagonal (fun i ↦ (yStar i : ℂ))

/-- Positive node weight $m_k = (W y^*)_k y^*_k$ in Appendix F. -/
def endemicM (W : Matrix V V ℝ) (yStar : V → ℝ) (k : V) : ℝ := (W *ᵥ yStar) k * yStar k

theorem endemicM_pos {W : Matrix V V ℝ} (hW : W.IsIrreducible) {yStar : V → ℝ}
    (hy : ∀ i, 0 < yStar i) (k : V) : 0 < endemicM W yStar k :=
  mul_pos (mulVec_pos_of_isIrreducible hW hy k) (hy k)

/-- Complex scalar function $g_k(\lambda) = \lambda y^*_k + \frac{\gamma_k m_k}{\delta_k + \lambda}$
in Appendix F. -/
def endemicG (W : Matrix V V ℝ) (γ δ yStar : V → ℝ) (s : ℂ) (k : V) : ℂ :=
  s * (yStar k : ℂ) + (γ k : ℂ) * (endemicM W yStar k : ℂ) / ((δ k : ℂ) + s)

/-- Diagonal entry formula
$H_{kk}(\lambda) = x^*_k W_{kk} y^*_k - \gamma_k y^*_k - m_k - g_k(\lambda)$ (Appendix F, p. 7). -/
theorem endemicScaledSchurMatrix_apply_diag [DecidableEq V] (W : Matrix V V ℝ)
    (γ δ xStar yStar : V → ℝ) (s : ℂ) (k : V) :
    endemicScaledSchurMatrix W γ δ xStar yStar s k k =
      (xStar k : ℂ) * (W k k : ℂ) * (yStar k : ℂ) - (γ k : ℂ) * (yStar k : ℂ) -
        (endemicM W yStar k : ℂ) - endemicG W γ δ yStar s k := by
  simp only [endemicScaledSchurMatrix, Matrix.mul_diagonal, endemicSchurMatrix_apply_diag,
    endemicM, endemicG, Complex.ofReal_mul, div_eq_mul_inv]; ring

/-- Off-diagonal entry formula $H_{kj}(\lambda) = x^*_k W_{kj} y^*_j$ for $j \ne k$
(Appendix F, p. 7). -/
theorem endemicScaledSchurMatrix_apply_offDiag [DecidableEq V] (W : Matrix V V ℝ)
    (γ δ xStar yStar : V → ℝ) (s : ℂ) {k j : V} (hkj : k ≠ j) :
    endemicScaledSchurMatrix W γ δ xStar yStar s k j =
      (xStar k : ℂ) * (W k j : ℂ) * (yStar j : ℂ) := by
  simp [endemicScaledSchurMatrix, Matrix.mul_diagonal,
    endemicSchurMatrix_apply_offDiag W γ δ xStar yStar s hkj]

/-- The deleted absolute row sum $R_k = \sum_{j \ne k} |H_{kj}(\lambda)|$ of $H(\lambda)$
equals $x^*_k (W y^*)_k - x^*_k W_{kk} y^*_k$ (Appendix F, p. 7). -/
theorem offDiagRowSum_endemicScaledSchurMatrix [DecidableEq V] {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (γ δ : V → ℝ) {xStar yStar : V → ℝ} (hx : ∀ i, 0 ≤ xStar i)
    (hy : ∀ i, 0 ≤ yStar i) (s : ℂ) (k : V) :
    (endemicScaledSchurMatrix W γ δ xStar yStar s).offDiagRowSum k =
      xStar k * (W *ᵥ yStar) k - xStar k * W k k * yStar k := by
  rw [Matrix.offDiagRowSum_def]
  have hsum : ∑ j ∈ Finset.univ.erase k, ‖endemicScaledSchurMatrix W γ δ xStar yStar s k j‖ =
      ∑ j ∈ Finset.univ.erase k, xStar k * W k j * yStar j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [endemicScaledSchurMatrix_apply_offDiag W γ δ xStar yStar s hkj,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (hx k) (hW k j)) (hy j))]
  rw [hsum, Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  have hfull : (∑ j : V, xStar k * W k j * yStar j) = xStar k * (W *ᵥ yStar) k := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hfull]

/-- At an equilibrium $p^* = (x^*, y^*, z^*)$, $H_{kk}(\lambda) = -R_k - m_k - g_k(\lambda)$
(Appendix F, lines 939–943). -/
theorem endemicScaledSchurMatrix_apply_diag_of_isSIRSEquilibrium [DecidableEq V] {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {γ δ : V → ℝ} {p : SIRSState V} (hp : IsSIRSEquilibrium W γ δ p)
    (s : ℂ) (k : V) :
    endemicScaledSchurMatrix W γ δ p.1 p.2.1 s k k =
      -((endemicScaledSchurMatrix W γ δ p.1 p.2.1 s).offDiagRowSum k : ℂ) -
        (endemicM W p.2.1 k : ℂ) - endemicG W γ δ p.2.1 s k := by
  obtain ⟨hnonneg, _⟩ := mem_sirsStateSpace_iff.mp hp.mem_sirsStateSpace
  rw [endemicScaledSchurMatrix_apply_diag,
    offDiagRowSum_endemicScaledSchurMatrix hW γ δ (fun i ↦ (hnonneg i).1)
      (fun i ↦ (hnonneg i).2.1) s k]
  have heq : p.1 k * (W *ᵥ p.2.1) k = γ k * p.2.1 k := by linarith [hp.mulVec_mul_x_eq k]
  rw [heq]; push_cast; ring

/-- Exact real-part formula for $g_k(\lambda)$ (Appendix F, line 947). -/
theorem re_endemicG (W : Matrix V V ℝ) (γ δ yStar : V → ℝ) (s : ℂ) (k : V) :
    (endemicG W γ δ yStar s k).re =
      s.re * yStar k +
        γ k * endemicM W yStar k * (δ k + s.re) / ((δ k + s.re) ^ 2 + s.im ^ 2) := by
  unfold endemicG
  rw [← Complex.ofReal_mul (γ k) (endemicM W yStar k)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.div_re, Complex.add_im, zero_add, Complex.normSq_apply]; ring

/-- Key real-part inequality in Appendix F (lines 946–950):
if $\mathrm{Re}(\lambda) > -\eta$, then $\mathrm{Re}(g_k(\lambda)) > -m_k$. -/
theorem neg_endemicM_lt_re_endemicG [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ yStar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hy : ∀ i, 0 < yStar i) {s : ℂ}
    (hs : -endemicEta W δ yStar < s.re) (k : V) :
    -endemicM W yStar k < (endemicG W γ δ yStar s k).re := by
  rw [re_endemicG]
  have hη_Wy : endemicEta W δ yStar ≤ (W *ᵥ yStar) k := endemicEta_le_mulVec W δ yStar k
  have hη_δ : endemicEta W δ yStar ≤ δ k := endemicEta_le_delta W δ yStar k
  have hδ_pos : 0 < δ k + s.re := by linarith
  have hdenom_pos : 0 < (δ k + s.re) ^ 2 + s.im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ_pos) (sq_nonneg s.im)
  have hfrac_pos :
      0 < γ k * endemicM W yStar k * (δ k + s.re) / ((δ k + s.re) ^ 2 + s.im ^ 2) :=
    div_pos (mul_pos (mul_pos (hγ k) (endemicM_pos hW hy k)) hδ_pos) hdenom_pos
  have hfirst : -endemicM W yStar k < s.re * yStar k := by
    calc -endemicM W yStar k
        = -(W *ᵥ yStar) k * yStar k := by simp [endemicM]
      _ ≤ -endemicEta W δ yStar * yStar k :=
          mul_le_mul_of_nonneg_right (neg_le_neg hη_Wy) (hy k).le
      _ < s.re * yStar k := mul_lt_mul_of_pos_right hs (hy k)
  linarith

/-- For $\mathrm{Re}(\lambda) > -\eta$, $\mathrm{Re}(H_{kk}(\lambda)) < -R_k$
(Appendix F, line 952). -/
theorem re_endemicScaledSchurMatrix_diag_lt [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ}
    (hs : -endemicEta W δ p.2.1 < s.re) (k : V) :
    (endemicScaledSchurMatrix W γ δ p.1 p.2.1 s k k).re <
      -(endemicScaledSchurMatrix W γ δ p.1 p.2.1 s).offDiagRowSum k := by
  rw [endemicScaledSchurMatrix_apply_diag_of_isSIRSEquilibrium hW.nonneg
    (isEndemicEquilibrium_iff.mp hp).1 s k]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  linarith [neg_endemicM_lt_re_endemicG hW hγ (hp.y_pos hW hδ) hs k]

/-- Every Gershgorin row disc of $H(\lambda)$ for $\mathrm{Re}(\lambda) > -\eta$ lies in
$\{\mu \in \mathbb{C} : \mathrm{Re}(\mu) < 0\}$ (Appendix F, lines 953–956). -/
theorem re_neg_of_mem_gershgorinDisc_endemicScaledSchurMatrix [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i)
    (hδ : ∀ i, 0 < δ i) {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ}
    (hs : -endemicEta W δ p.2.1 < s.re) {k : V} {μ : ℂ}
    (hμ : μ ∈ (endemicScaledSchurMatrix W γ δ p.1 p.2.1 s).gershgorinDisc k) :
    μ.re < 0 := by
  rw [Matrix.mem_gershgorinDisc_iff] at hμ
  have hre_sub : μ.re - (endemicScaledSchurMatrix W γ δ p.1 p.2.1 s k k).re ≤
      ‖μ - endemicScaledSchurMatrix W γ δ p.1 p.2.1 s k k‖ := by
    rw [← Complex.sub_re]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith [re_endemicScaledSchurMatrix_diag_lt hW hγ hδ hp hs k]

/-- For $\mathrm{Re}(\lambda) > -\eta$, $H(\lambda) = S(\lambda)[y^*]$ is strictly row
diagonally dominant. -/
theorem isStrictlyRowDiagDominant_endemicScaledSchurMatrix [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i)
    (hδ : ∀ i, 0 < δ i) {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ}
    (hs : -endemicEta W δ p.2.1 < s.re) :
    (endemicScaledSchurMatrix W γ δ p.1 p.2.1 s).IsStrictlyRowDiagDominant := fun k ↦ by
  have hdiag := re_endemicScaledSchurMatrix_diag_lt hW hγ hδ hp hs k
  have hre_norm : -(endemicScaledSchurMatrix W γ δ p.1 p.2.1 s k k).re ≤
      ‖endemicScaledSchurMatrix W γ δ p.1 p.2.1 s k k‖ := by
    refine (le_abs_self _).trans ?_; rw [abs_neg]; exact Complex.abs_re_le_norm _
  linarith

/-- For $\mathrm{Re}(\lambda) > -\eta$, $\det(H(\lambda)) \ne 0$ (Appendix F, line 956). -/
theorem det_endemicScaledSchurMatrix_ne_zero [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ}
    (hs : -endemicEta W δ p.2.1 < s.re) :
    (endemicScaledSchurMatrix W γ δ p.1 p.2.1 s).det ≠ 0 :=
  (isStrictlyRowDiagDominant_endemicScaledSchurMatrix hW hγ hδ hp hs).det_ne_zero

/-- **Lemma 5 (`\label{lemma:S_invertible}`, determinant form)**:
for every $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > -\eta$,
$\det(S(\lambda)) \ne 0$. -/
theorem det_endemicSchurMatrix_ne_zero [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ}
    (hs : -endemicEta W δ p.2.1 < s.re) :
    (endemicSchurMatrix W γ δ p.1 p.2.1 s).det ≠ 0 := by
  have hH := det_endemicScaledSchurMatrix_ne_zero hW hγ hδ hp hs
  rw [endemicScaledSchurMatrix, Matrix.det_mul] at hH
  exact left_ne_zero_of_mul hH

/-- **Lemma 5 (`\label{lemma:S_invertible}`, `IsUnit` form)**:
for every $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > -\eta$, $S(\lambda)$ is
invertible. -/
theorem lemma_S_invertible [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : SIRSState V}
    (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ} (hs : -endemicEta W δ p.2.1 < s.re) :
    IsUnit (endemicSchurMatrix W γ δ p.1 p.2.1 s) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_endemicSchurMatrix_ne_zero hW hγ hδ hp hs))

/-! ### 3. Endemic Jacobian Matrix $\nabla f(y^*, z^*)$, Schur Complement Factorization, and
Hurwitz Stability -/

/-- The $2 \times 2$ block Jacobian matrix $\nabla f(y, z)$ of the reduced vector field. -/
def sirsReducedJacobianMatrix [DecidableEq V] (W : Matrix V V ℝ) (γ δ y z : V → ℝ) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal (fun i ↦ 1 - y i - z i) * W -
      Matrix.diagonal (W *ᵥ y) - Matrix.diagonal γ)
    (-Matrix.diagonal (W *ᵥ y)) (Matrix.diagonal γ) (-Matrix.diagonal δ)

/-- The $2 \times 2$ block Jacobian matrix $\nabla f(y^*, z^*)$ at an equilibrium
$p^* = (x^*, y^*, z^*) \in \mathcal{X}$ (Section IV-B, proof of Theorem 3(ii), p. 4). -/
def endemicJacobianMatrix [DecidableEq V] (W : Matrix V V ℝ) (γ δ xStar yStar : V → ℝ) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal xStar * W - Matrix.diagonal (W *ᵥ yStar) - Matrix.diagonal γ)
    (-Matrix.diagonal (W *ᵥ yStar)) (Matrix.diagonal γ) (-Matrix.diagonal δ)

theorem sirsReducedJacobianMatrix_eq_endemicJacobianMatrix [DecidableEq V] {W : Matrix V V ℝ}
    {γ δ : V → ℝ} {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    sirsReducedJacobianMatrix W γ δ p.2.1 p.2.2 = endemicJacobianMatrix W γ δ p.1 p.2.1 := by
  have hx : (fun i ↦ 1 - p.2.1 i - p.2.2 i) = p.1 :=
    funext fun i ↦ (sirsStateSpace_x_eq hp i).symm
  simp [sirsReducedJacobianMatrix, endemicJacobianMatrix, hx]

/-- **Schur complement determinant identity for $\nabla f(y^*, z^*) - \lambda I$**
(Section IV-B, proof of Theorem 3(ii), lines 607–609). -/
theorem det_endemicJacobianMatrix_sub_smul_eq [DecidableEq V] (W : Matrix V V ℝ)
    (γ δ xStar yStar : V → ℝ) {s : ℂ} (hs : ∀ i : V, (δ i : ℂ) + s ≠ 0) :
    ((endemicJacobianMatrix W γ δ xStar yStar).map (algebraMap ℝ ℂ) - s • 1).det =
      (-1 : ℂ) ^ Fintype.card V * (∏ i : V, ((δ i : ℂ) + s)) *
        (endemicSchurMatrix W γ δ xStar yStar s).det := by
  let A : Matrix V V ℂ :=
    Matrix.diagonal (fun i ↦ (xStar i : ℂ)) * W.map (algebraMap ℝ ℂ) -
      Matrix.diagonal (fun i ↦ ((W *ᵥ yStar) i : ℂ)) -
      Matrix.diagonal (fun i ↦ (γ i : ℂ)) - s • (1 : Matrix V V ℂ)
  let B : Matrix V V ℂ := -Matrix.diagonal (fun i ↦ ((W *ᵥ yStar) i : ℂ))
  let C : Matrix V V ℂ := Matrix.diagonal (fun i ↦ (γ i : ℂ))
  let D : Matrix V V ℂ := Matrix.diagonal (fun i ↦ -((δ i : ℂ) + s))
  let Dinv : Matrix V V ℂ := Matrix.diagonal (fun i ↦ -((δ i : ℂ) + s)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    dsimp [D, Dinv]; rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : V ↦ -((δ i : ℂ) + s) * -((δ i : ℂ) + s)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ by rw [neg_mul_neg, mul_inv_cancel₀ (hs i)]
    rw [h1, Matrix.diagonal_one]
  have hDinvD : Dinv * D = 1 := by
    dsimp [D, Dinv]; rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : V ↦ -((δ i : ℂ) + s)⁻¹ * -((δ i : ℂ) + s)) = fun _ ↦ 1 :=
      funext fun i ↦ by rw [neg_mul_neg, inv_mul_cancel₀ (hs i)]
    rw [h1, Matrix.diagonal_one]
  let : Invertible D := ⟨Dinv, hDinvD, hDDinv⟩
  have hblock :
      (endemicJacobianMatrix W γ δ xStar yStar).map (algebraMap ℝ ℂ) - s • 1 =
        Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j) <;>
      simp [endemicJacobianMatrix, A, B, C, D, Matrix.diagonal_apply, Matrix.one_apply] <;>
      split_ifs <;> simp; ring
  have hschur : A - B * ⅟D * C = endemicSchurMatrix W γ δ xStar yStar s := by
    change A - B * Dinv * C = endemicSchurMatrix W γ δ xStar yStar s
    dsimp [A, B, C, Dinv, endemicSchurMatrix]; congr 1; ext i j
    simp [Matrix.diagonal_apply]; split_ifs with hij
    · subst hij; ring
    · rfl
  have hdetD : D.det = (-1 : ℂ) ^ Fintype.card V * ∏ i : V, ((δ i : ℂ) + s) := by
    dsimp [D]; rw [Matrix.det_diagonal]
    have hneg : (∏ i : V, -((δ i : ℂ) + s)) = ∏ i : V, (-1 : ℂ) * ((δ i : ℂ) + s) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hblock, Matrix.det_fromBlocks₂₂, hschur, hdetD]

/-- The existence of an endemic equilibrium implies that $\mathcal{V}$ is nonempty. -/
theorem IsEndemicEquilibrium.nonempty {W : Matrix V V ℝ} {γ δ : V → ℝ} {p : SIRSState V}
    (hp : IsEndemicEquilibrium W γ δ p) : Nonempty V := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp (isEndemicEquilibrium_iff.mp hp).2; exact ⟨i⟩

/-- Every complex root $\lambda$ of the characteristic polynomial of $\nabla f(y^*, z^*)$ at an
endemic equilibrium satisfies $\mathrm{Re}(\lambda) \le -\eta < 0$ (line 612). -/
theorem re_le_neg_endemicEta_of_aeval_charpoly [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ}
    (hs : aeval s (endemicJacobianMatrix W γ δ p.1 p.2.1).charpoly = 0) :
    s.re ≤ -endemicEta W δ p.2.1 := by
  by_contra hlt; rw [not_le] at hlt
  have hδs : ∀ i : V, (δ i : ℂ) + s ≠ 0 := fun i h0 ↦ by
    have hre : ((δ i : ℂ) + s).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith [endemicEta_le_delta W δ p.2.1 i]
  have hdet0 : ((endemicJacobianMatrix W γ δ p.1 p.2.1).map (algebraMap ℝ ℂ) - s • 1).det = 0 := by
    have haeval : aeval s (endemicJacobianMatrix W γ δ p.1 p.2.1).charpoly =
        ((endemicJacobianMatrix W γ δ p.1 p.2.1).map (algebraMap ℝ ℂ)).charpoly.eval s := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly] at hs
    have hsub : (endemicJacobianMatrix W γ δ p.1 p.2.1).map (algebraMap ℝ ℂ) - s • 1 =
        -(Matrix.scalar (V ⊕ V) s -
          (endemicJacobianMatrix W γ δ p.1 p.2.1).map (algebraMap ℝ ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsub, Matrix.det_neg, hs, mul_zero]
  rw [det_endemicJacobianMatrix_sub_smul_eq W γ δ p.1 p.2.1 hδs] at hdet0
  have hprod_ne : ((-1 : ℂ) ^ Fintype.card V * ∏ i : V, ((δ i : ℂ) + s)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hδs i)
  exact det_endemicSchurMatrix_ne_zero hW hγ hδ hp hlt
    ((mul_eq_zero.mp hdet0).resolve_left hprod_ne)

/-- Every complex eigenvalue $\lambda$ of $\nabla f(y^*, z^*)$ at an endemic equilibrium satisfies
$\mathrm{Re}(\lambda) \le -\eta < 0$ (Section IV-B, proof of Theorem 3(ii), line 612). -/
theorem re_le_neg_endemicEta_of_mulVec_eq_smul [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) {s : ℂ} {v : V ⊕ V → ℂ} (hv : v ≠ 0)
    (hmv : ((endemicJacobianMatrix W γ δ p.1 p.2.1).map (algebraMap ℝ ℂ)) *ᵥ v = s • v) :
    s.re ≤ -endemicEta W δ p.2.1 := by
  refine re_le_neg_endemicEta_of_aeval_charpoly hW hγ hδ hp ?_
  have haeval : aeval s (endemicJacobianMatrix W γ δ p.1 p.2.1).charpoly =
      ((endemicJacobianMatrix W γ δ p.1 p.2.1).map (algebraMap ℝ ℂ)).charpoly.eval s := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, hmv, Matrix.scalar_apply]; ext i; simp

/-- The Jacobian matrix $\nabla f(y^*, z^*)$ at any endemic equilibrium $(x^*, y^*, z^*)$ is
Hurwitz stable (Section IV-B, proof of Theorem 3(ii), line 613). -/
theorem isHurwitzStable_endemicJacobianMatrix [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) :
    (endemicJacobianMatrix W γ δ p.1 p.2.1).IsHurwitzStable := by
  have : Nonempty V := hp.nonempty
  rw [Matrix.isHurwitzStable_iff]; intro s hs
  exact (re_le_neg_endemicEta_of_aeval_charpoly hW hγ hδ hp hs).trans_lt
    (neg_lt_zero.mpr (hp.endemicEta_pos hW hδ))

/-! ### 4. Fréchet Derivative of the Reduced System and Theorem 3(ii) -/

/-- Canonical linear equivalence between `SIRSReducedState V` and `V ⊕ V → ℝ`. -/
def sirsReducedLinearEquiv : SIRSReducedState V ≃ₗ[ℝ] (V ⊕ V → ℝ) where
  toFun q := Sum.elim q.1 q.2
  invFun u := (u ∘ Sum.inl, u ∘ Sum.inr)
  map_add' _ _ := by ext (i | i) <;> rfl
  map_smul' _ _ := by ext (i | i) <;> rfl
  left_inv _ := by ext i <;> rfl
  right_inv _ := by ext (i | i) <;> rfl

/-- Canonical continuous linear equivalence between `SIRSReducedState V` and `V ⊕ V → ℝ`. -/
def sirsReducedEquivSum : SIRSReducedState V ≃L[ℝ] (V ⊕ V → ℝ) :=
  sirsReducedLinearEquiv.toContinuousLinearEquiv

@[simp] theorem sirsReducedEquivSum_apply (q : SIRSReducedState V) :
    sirsReducedEquivSum q = Sum.elim q.1 q.2 := by rfl

@[simp] theorem sirsReducedEquivSum_symm_apply (u : V ⊕ V → ℝ) :
    sirsReducedEquivSum.symm u = (u ∘ Sum.inl, u ∘ Sum.inr) := by rfl

/-- Continuous linear map on `SIRSReducedState V` representing $\nabla f(y, z)$. -/
def sirsReducedJacobianCLM [DecidableEq V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q : SIRSReducedState V) : SIRSReducedState V →L[ℝ] SIRSReducedState V :=
  ((sirsReducedEquivSum (V := V)).symm : (V ⊕ V → ℝ) →L[ℝ] SIRSReducedState V).comp
    ((LinearMap.toContinuousLinearMap
      (sirsReducedJacobianMatrix W γ δ q.1 q.2).mulVecLin).comp
      ((sirsReducedEquivSum (V := V)) : SIRSReducedState V →L[ℝ] (V ⊕ V → ℝ)))

theorem sirsReducedJacobianCLM_apply [DecidableEq V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q dq : SIRSReducedState V) :
    sirsReducedJacobianCLM W γ δ q dq =
      (fun i ↦ (1 - q.1 i - q.2 i) * (W *ᵥ dq.1) i -
          ((W *ᵥ q.1) i + γ i) * dq.1 i - (W *ᵥ q.1) i * dq.2 i,
       fun i ↦ γ i * dq.1 i - δ i * dq.2 i) := by
  dsimp [sirsReducedJacobianCLM, sirsReducedJacobianMatrix]
  change sirsReducedEquivSum.symm
    (Matrix.fromBlocks
      (Matrix.diagonal (fun i ↦ 1 - q.1 i - q.2 i) * W -
        Matrix.diagonal (W *ᵥ q.1) - Matrix.diagonal γ)
      (-Matrix.diagonal (W *ᵥ q.1)) (Matrix.diagonal γ)
      (-Matrix.diagonal δ) *ᵥ Sum.elim dq.1 dq.2) = _
  rw [Matrix.fromBlocks_mulVec, sirsReducedEquivSum_symm_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change ((Matrix.diagonal (fun i ↦ 1 - q.1 i - q.2 i) * W -
        Matrix.diagonal (W *ᵥ q.1) - Matrix.diagonal γ) *ᵥ dq.1 +
        (-Matrix.diagonal (W *ᵥ q.1)) *ᵥ dq.2) i = _
    simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.neg_mulVec, Pi.sub_apply, Pi.neg_apply,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]; ring
  · change ((Matrix.diagonal γ) *ᵥ dq.1 + (-Matrix.diagonal δ) *ᵥ dq.2) i = _
    simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_diagonal]; ring

/-- The Fréchet derivative of `sirsReducedVectorField W γ δ` at `q` is
`sirsReducedJacobianCLM W γ δ q`. -/
theorem hasFDerivAt_sirsReducedVectorField [DecidableEq V] (W : Matrix V V ℝ) (γ δ : V → ℝ)
    (q : SIRSReducedState V) :
    HasFDerivAt (sirsReducedVectorField W γ δ) (sirsReducedJacobianCLM W γ δ q) q := by
  let πy : V → SIRSReducedState V →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (V → ℝ) (V → ℝ))
  let πz : V → SIRSReducedState V →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (V → ℝ) (V → ℝ))
  let Wy : V → SIRSReducedState V →L[ℝ] ℝ := fun i ↦ ∑ j : V, W i j • πy j
  have hWy_apply : ∀ (i : V) (r : SIRSReducedState V), Wy i r = (W *ᵥ r.1) i := fun i r ↦ by
    simp [Wy, πy, Matrix.mulVec, dotProduct]
  let L₁ : V → SIRSReducedState V →L[ℝ] ℝ := fun i ↦
    (1 - q.1 i - q.2 i) • Wy i - ((W *ᵥ q.1) i + γ i) • πy i - (W *ᵥ q.1) i • πz i
  let L₂ : V → SIRSReducedState V →L[ℝ] ℝ := fun i ↦ γ i • πy i - δ i • πz i
  have hf₁ : HasFDerivAt (fun r : SIRSReducedState V ↦ (sirsReducedVectorField W γ δ r).1)
      (ContinuousLinearMap.pi L₁) q := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    simp_rw [sirsReducedVectorField_fst]
    have h1 : HasFDerivAt (fun r : SIRSReducedState V ↦ (W *ᵥ r.1) i) (Wy i) q := by
      have h_eq : (fun r : SIRSReducedState V ↦ (W *ᵥ r.1) i) = ⇑(Wy i) :=
        funext fun r ↦ (hWy_apply i r).symm
      rw [h_eq]; exact (Wy i).hasFDerivAt
    have h2 : HasFDerivAt (fun r : SIRSReducedState V ↦ 1 - r.1 i - r.2 i)
        (0 - πy i - πz i) q :=
      ((hasFDerivAt_const (1 : ℝ) q).sub (πy i).hasFDerivAt).sub (πz i).hasFDerivAt
    have h3 : HasFDerivAt (fun r : SIRSReducedState V ↦ γ i * r.1 i) (γ i • πy i) q :=
      (γ i • πy i).hasFDerivAt
    refine ((h1.mul h2).sub h3).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    change (W *ᵥ q.1) i * (0 - dq.1 i - dq.2 i) + (1 - q.1 i - q.2 i) * Wy i dq -
        γ i * dq.1 i =
      (1 - q.1 i - q.2 i) * Wy i dq - ((W *ᵥ q.1) i + γ i) * dq.1 i -
        (W *ᵥ q.1) i * dq.2 i; ring
  have hf₂ : HasFDerivAt (fun r : SIRSReducedState V ↦ (sirsReducedVectorField W γ δ r).2)
      (ContinuousLinearMap.pi L₂) q := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    simp_rw [sirsReducedVectorField_snd]
    exact (γ i • πy i).hasFDerivAt.sub (δ i • πz i).hasFDerivAt
  refine (hf₁.prodMk hf₂).congr_fderiv
    (ContinuousLinearMap.ext fun dq ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · change L₁ i dq = (sirsReducedJacobianCLM W γ δ q dq).1 i
    rw [sirsReducedJacobianCLM_apply]
    change (1 - q.1 i - q.2 i) * Wy i dq - ((W *ᵥ q.1) i + γ i) * dq.1 i -
        (W *ᵥ q.1) i * dq.2 i = _; rw [hWy_apply]
  · change L₂ i dq = (sirsReducedJacobianCLM W γ δ q dq).2 i
    rw [sirsReducedJacobianCLM_apply]; rfl

/-- At any endemic equilibrium $p^*$, `sirsReducedJacobianCLM W γ δ (sirsToReduced p)` is
Hurwitz stable. -/
theorem isHurwitzStable_sirsReducedJacobianCLM [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) :
    (sirsReducedJacobianCLM W γ δ (sirsToReduced p)).IsHurwitzStable := by
  dsimp [sirsReducedJacobianCLM]; rw [sirsToReduced_def]
  rw [sirsReducedJacobianMatrix_eq_endemicJacobianMatrix
    (isEndemicEquilibrium_iff.mp hp).1.mem_sirsStateSpace]
  exact (ContinuousLinearMap.isHurwitzStable_conj_iff (sirsReducedEquivSum (V := V)).symm
    (LinearMap.toContinuousLinearMap (endemicJacobianMatrix W γ δ p.1 p.2.1).mulVecLin)).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr
      (isHurwitzStable_endemicJacobianMatrix hW hγ hδ hp))

/-- **Theorem 3(ii), reduced system form (`\label{theo:stability-END}`(ii))**:
At any endemic equilibrium $p^* = (x^*, y^*, z^*)$, the reduced equilibrium
$(y^*, z^*) = \Theta(p^*)$ is locally exponentially and asymptotically stable. -/
theorem theo_stability_END_ii_reduced {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium W γ δ pStar) {r : ℝ} (hr : 0 < r) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ q : ℝ → SIRSReducedState V, IsSIRSReducedSolution W γ δ q →
        ‖q 0 - sirsToReduced pStar‖ < δ₀ →
        (∀ t ≥ (0 : ℝ), ‖q t - sirsToReduced pStar‖ < r ∧
          ‖q t - sirsToReduced pStar‖ ≤ K * Real.exp (-α * t) * ‖q 0 - sirsToReduced pStar‖) ∧
        Tendsto q atTop (𝓝 (sirsToReduced pStar)) := by
  classical
  obtain ⟨δ₀, hδ₀, K, hK, α, hα, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
      (isEndemicEquilibrium_iff.mp hpStar).1.sirsReducedVectorField_eq_zero
      (hasFDerivAt_sirsReducedVectorField W γ δ (sirsToReduced pStar))
      (isHurwitzStable_sirsReducedJacobianCLM hW hγ hδ hpStar)
  refine ⟨δ₀, hδ₀, K, hK, α, hα, fun q hq hq0 ↦ ?_⟩
  rw [isSIRSReducedSolution_iff] at hq
  have hbounds := hdecay q (fun t ht ↦ (hq t ht).continuousWithinAt) hq hq0
  refine ⟨hbounds, ?_⟩; rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm'
    (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖q 0 - sirsToReduced pStar‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hbounds t ht).2
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    simpa [mul_zero, zero_mul] using
      ((Real.tendsto_exp_atBot.comp harg).const_mul K).mul_const ‖q 0 - sirsToReduced pStar‖

private theorem isSIRSReducedSolution_sirsToReduced_comp {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) :
    IsSIRSReducedSolution W γ δ (fun t ↦ sirsToReduced (p t)) := by
  rw [isSIRSReducedSolution_iff]; intro t ht
  have hpt : p t ∈ sirsStateSpace V := mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp t ht
  have hd : HasDerivWithinAt (fun s ↦ sirsToReduced (p s))
      (sirsToReduced (sirsVectorField W γ δ (p t))) (Ici 0) t := by
    simp_rw [sirsToReduced_def]
    exact (isSIRSSolution_iff.mp hp t ht).snd
  rwa [sirsToReduced_sirsVectorField hpt] at hd

private theorem norm_sub_le_two_mul_norm_sirsToReduced_sub {p₁ p₂ : SIRSState V}
    (hp₁ : p₁ ∈ sirsStateSpace V) (hp₂ : p₂ ∈ sirsStateSpace V) :
    ‖p₁ - p₂‖ ≤ 2 * ‖sirsToReduced p₁ - sirsToReduced p₂‖ := by
  rw [sirsToReduced_def, sirsToReduced_def]
  obtain ⟨_, hsum₁⟩ := mem_sirsStateSpace_iff.mp hp₁
  obtain ⟨_, hsum₂⟩ := mem_sirsStateSpace_iff.mp hp₂
  have hq_nonneg : 0 ≤ ‖p₁.2 - p₂.2‖ := norm_nonneg _
  have hx_le : ‖p₁.1 - p₂.1‖ ≤ 2 * ‖p₁.2 - p₂.2‖ := by
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
    have hdiff : p₁.1 i - p₂.1 i = -((p₁.2.1 i - p₂.2.1 i) + (p₁.2.2 i - p₂.2.2 i)) := by
      linarith [hsum₁ i, hsum₂ i]
    have hy_le : ‖p₁.2.1 i - p₂.2.1 i‖ ≤ ‖p₁.2 - p₂.2‖ :=
      (norm_le_pi_norm (p₁.2.1 - p₂.2.1) i).trans (le_max_left _ _)
    have hz_le : ‖p₁.2.2 i - p₂.2.2 i‖ ≤ ‖p₁.2 - p₂.2‖ :=
      (norm_le_pi_norm (p₁.2.2 - p₂.2.2) i).trans (le_max_right _ _)
    calc ‖(p₁.1 - p₂.1) i‖
        = ‖-((p₁.2.1 i - p₂.2.1 i) + (p₁.2.2 i - p₂.2.2 i))‖ := by
          change ‖p₁.1 i - p₂.1 i‖ = _; rw [hdiff]
      _ ≤ ‖p₁.2.1 i - p₂.2.1 i‖ + ‖p₁.2.2 i - p₂.2.2 i‖ := by rw [norm_neg]; exact norm_add_le _ _
      _ ≤ 2 * ‖p₁.2 - p₂.2‖ := by linarith
  rw [Prod.norm_def, max_le_iff]
  exact ⟨hx_le, by simp only [Prod.snd_sub]; linarith⟩

/-- **Theorem 3(ii) (`\label{theo:stability-END}`(ii), full state space $\mathcal{X}$)**:
Consider the network SIRS epidemic model (Equation (1)) with irreducible interaction matrix $W$
and positive recovery and loss-of-immunity rate profiles $\gamma, \delta > \mathbf{0}$. Let
$p^* = (x^*, y^*, z^*) \in \mathcal{X}$ be an endemic equilibrium. Then $p^*$ is locally
exponentially and locally asymptotically stable in $\mathcal{X}$. -/
theorem theo_stability_END_ii {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium W γ δ pStar) {r : ℝ} (hr : 0 < r) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p →
        ‖p 0 - pStar‖ < δ₀ →
        (∀ t ≥ (0 : ℝ), p t ∈ sirsStateSpace V ∧ ‖p t - pStar‖ < r ∧
          ‖p t - pStar‖ ≤ K * Real.exp (-α * t) * ‖p 0 - pStar‖) ∧
        Tendsto p atTop (𝓝 pStar) := by
  obtain ⟨δ₀, hδ₀, K₀, hK₀, α, hα, hred⟩ :=
    theo_stability_END_ii_reduced hW hγ hδ hpStar (r := r / 2) (half_pos hr)
  refine ⟨δ₀, ⟨hδ₀.1, hδ₀.2.trans (half_lt_self hr)⟩, 2 * K₀, by linarith, α, hα,
    fun p hp0 hp hdist0 ↦ ?_⟩
  have hpt : ∀ t ≥ (0 : ℝ), p t ∈ sirsStateSpace V :=
    mem_sirsStateSpace_of_isSIRSSolution hW.nonneg (fun i ↦ (hγ i).le) (fun i ↦ (hδ i).le) hp0 hp
  have hq_sol : IsSIRSReducedSolution W γ δ (fun t ↦ sirsToReduced (p t)) :=
    isSIRSReducedSolution_sirsToReduced_comp hW.nonneg (fun i ↦ (hγ i).le) (fun i ↦ (hδ i).le)
      hp0 hp
  have hq0_le : ‖sirsToReduced (p 0) - sirsToReduced pStar‖ ≤ ‖p 0 - pStar‖ := by
    rw [sirsToReduced_def, sirsToReduced_def]; exact le_max_right _ _
  obtain ⟨hq_bounds, _⟩ := hred (fun t ↦ sirsToReduced (p t)) hq_sol (hq0_le.trans_lt hdist0)
  have hfull : ∀ t ≥ (0 : ℝ), p t ∈ sirsStateSpace V ∧ ‖p t - pStar‖ < r ∧
      ‖p t - pStar‖ ≤ (2 * K₀) * Real.exp (-α * t) * ‖p 0 - pStar‖ := fun t ht ↦ by
    have h1 := norm_sub_le_two_mul_norm_sirsToReduced_sub (hpt t ht)
      (isEndemicEquilibrium_iff.mp hpStar).1.mem_sirsStateSpace
    obtain ⟨hq_lt, hq_exp⟩ := hq_bounds t ht
    refine ⟨hpt t ht, by linarith, ?_⟩
    calc ‖p t - pStar‖ ≤ 2 * ‖sirsToReduced (p t) - sirsToReduced pStar‖ := h1
      _ ≤ 2 * (K₀ * Real.exp (-α * t) * ‖sirsToReduced (p 0) - sirsToReduced pStar‖) :=
          mul_le_mul_of_nonneg_left hq_exp zero_le_two
      _ ≤ 2 * (K₀ * Real.exp (-α * t) * ‖p 0 - pStar‖) := by gcongr
      _ = (2 * K₀) * Real.exp (-α * t) * ‖p 0 - pStar‖ := by ring
  refine ⟨hfull, ?_⟩; rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm'
    (a := fun t : ℝ ↦ (2 * K₀) * Real.exp (-α * t) * ‖p 0 - pStar‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hfull t ht).2.2
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    simpa [mul_zero, zero_mul] using
      ((Real.tendsto_exp_atBot.comp harg).const_mul (2 * K₀)).mul_const ‖p 0 - pStar‖

/-- Every endemic equilibrium $p^* \in \mathcal{X}$ of the network SIRS epidemic model with
irreducible $W$ and $\gamma, \delta > \mathbf{0}$ is Lyapunov stable on $\mathcal{X}$. -/
theorem isLyapunovStableOn_endemicEquilibrium {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium W γ δ pStar) :
    ODE.IsLyapunovStableOn (sirsVectorField W γ δ) (sirsStateSpace V) pStar := by
  rw [ODE.isLyapunovStableOn_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, _, _, _, _, hstab⟩ := theo_stability_END_ii hW hγ hδ hpStar hε
  refine ⟨δ₀, hδ₀.1, fun p₀ hp₀ hdist p hp t ht ↦ ?_⟩
  obtain ⟨hp0, _, hderiv⟩ := ODE.isGlobalForwardODESol_iff.mp hp
  have hdist' : ‖p 0 - pStar‖ < δ₀ := by simpa [hp0, dist_eq_norm] using hdist
  have hsol : IsSIRSSolution W γ δ p := isSIRSSolution_iff.mpr hderiv
  have hlt := ((hstab p (hp0.symm ▸ hp₀) hsol hdist').1 t ht).2.1
  simpa [dist_eq_norm] using hlt

/-- **Theorem 3 (`\label{theo:stability-END}`, Section IV-B)**:
For the network SIRS epidemic model with irreducible interaction matrix $W$ and positive rate
profiles $\gamma, \delta > \mathbf{0}$, if $R_0 = \rho([\gamma]^{-1} W) > 1$, then:
(i) the disease-free equilibrium $(\mathbf{1}, \mathbf{0}, \mathbf{0})$ is unstable and its
region of attraction in $\mathcal{X}$ is $\{p \in \mathcal{X} : y = \mathbf{0}\}$; and
(ii) the unique endemic equilibrium $p^* = (x^*, y^*, z^*) \in \mathcal{X}$ is locally
asymptotically (and locally exponentially) stable in $\mathcal{X}$. -/
theorem theo_stability_END [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR₀ : 1 < basicReproductionNumber W γ) :
    (¬ ODE.IsLyapunovStableOn (sirsVectorField W γ δ) (sirsStateSpace V)
        (diseaseFreeEquilibrium V) ∧
      ∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p →
        (Tendsto p atTop (𝓝 (diseaseFreeEquilibrium V)) ↔ (p 0).2.1 = 0)) ∧
    (∃! pStar : SIRSState V, IsEndemicEquilibrium W γ δ pStar ∧
      ODE.IsLyapunovStableOn (sirsVectorField W γ δ) (sirsStateSpace V) pStar ∧
      (∀ r > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p →
          ‖p 0 - pStar‖ < δ₀ →
          (∀ t ≥ (0 : ℝ), p t ∈ sirsStateSpace V ∧ ‖p t - pStar‖ < r ∧
            ‖p t - pStar‖ ≤ K * Real.exp (-α * t) * ‖p 0 - pStar‖) ∧
          Tendsto p atTop (𝓝 pStar))) := by
  obtain ⟨_, _, hUnstab, hROA⟩ := theo_stability_END_instability_DFE hW hγ hδ hR₀
  refine ⟨⟨hUnstab, hROA⟩, ?_⟩
  obtain ⟨pStar, hpSpec, _⟩ := corollario_sirs_equilibrium_gt_one hW hγ hδ hR₀
  refine ⟨pStar, ⟨hpSpec.1, isLyapunovStableOn_endemicEquilibrium hW hγ hδ hpSpec.1,
    fun r hr ↦ theo_stability_END_ii hW hγ hδ hpSpec.1 hr⟩, ?_⟩
  rintro q ⟨hqEnd, _, _⟩
  rcases (hpSpec.2.2.2.2.2 q).mp (isEndemicEquilibrium_iff.mp hqEnd).1 with hdfe | hq
  · exact False.elim ((isEndemicEquilibrium_iff.mp hqEnd).2
      ((congrArg (fun r : SIRSState V ↦ r.2.1) hdfe).trans (diseaseFreeEquilibrium_snd_fst V)))
  · exact hq

end

end Papers.arxiv_2604_21065
