module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfo Borzi, Guofeng Zhang, "Symplectic H2
   Model Reduction for High-Dimensional Linear Quantum Systems", arXiv:2605.07152 (v1),
   https://arxiv.org/abs/2605.07152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07152.SymplecticStructure
public import Papers.arxiv_2605_07152.H2NormAndKrylov
public import Papers.arxiv_2605_07152.PhysicalRealizability
public import Papers.arxiv_2605_07152.QIRKA

/-!
# Low-Channel Port-Hamiltonian and Bosonic Kitaev–Majorana Chain Benchmarks

This module formalizes Sections 5 and 6 of Borzì and Zhang,
*Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear Quantum Systems*
(`arXiv:2605.07152v1`, `QIRKAv11.tex`, lines 1083–1542):

1. **Section 5 — Low-channel port-Hamiltonian full-port dilation**:
   - Channel coupling
     $B_{\mathrm{ch}} = (S \mathrm{diag}(\sqrt{\kappa_{\mathrm{ch}}})) \otimes I_2$,
     site coupling
     $B_{\mathrm{site}} = \mathrm{diag}(\sqrt{\kappa_{\mathrm{site}}}) \otimes I_2$,
     full-port coupling $B_{\mathrm{tot}} = [B_{\mathrm{ch}}, B_{\mathrm{site}}]$,
     $J_{\mathrm{tot}} = \mathrm{blkdiag}(J_m, J_n)$, and $D_{\mathrm{tot}} = I_{2(m+n)}$.
   - Algebraic simplification of the full-port drift matrix:
     $$A = J_n R + \tfrac{1}{2} B_{\mathrm{tot}} J_{\mathrm{tot}} B_{\mathrm{tot}}^\top J_n
         = J_n R - \tfrac{1}{2} \bigl((S \mathrm{diag}(\kappa_{\mathrm{ch}}) S^\top
           + \mathrm{diag}(\kappa_{\mathrm{site}})) \otimes I_2\bigr).$$
   - Exact physical realizability (`IsPhysicallyRealizable`) of the full-port dilation for every
     symmetric energy matrix $R = R^\top$ and preservation under arbitrary symplectic projection
     $V \in \mathbb{R}^{2n \times 2r}$ ($\Delta_{\mathrm{symp}} = 0$, $\Delta_{\mathrm{PR},j} = 0$).

2. **Section 6 — Bosonic Kitaev–Majorana chain**:
   - Block-tridiagonal Hamiltonian $R$ with on-site blocks $R_0^{(j)} = \omega_j I_2$ and
     nearest-neighbour coupling blocks
     $R_1 = \begin{bmatrix} 0 & \beta \\ \alpha & 0 \end{bmatrix}$ where
     $\alpha = |\lambda| - |J|$ and $\beta = |\lambda| + |J|$.
   - Symmetry of $R$, characterization of the balanced regime $\alpha = 0 \iff |J| = |\lambda|$,
     exact physical realizability of the BKC full-port dilation and its Q-IRKA projection, and a
     concrete non-degenerate $(n = 2, m = 1, r = 1)$ joint non-vacuity witness.

## Main declarations

- `kronEyeTwo`, `lowChannelBCh`, `lowChannelBSite`, `lowChannelBTot`, `lowChannelJTot`,
  `sumSympEquiv`, `lowChannelJTot_reindex`, `lowChannelDrift`, `lowChannelCTot`,
  `lowChannelCExt`, `lowChannelSpatialDamping`, `lowChannelDrift_eq`,
  `lowChannelBTotReindexed`, `lowChannelCTotReindexed`, `lowChannelFullPort_isPhysicallyRealizable`,
  `lowChannelFullPort_symplecticProject_pr`
- `bkcAlpha`, `bkcBeta`, `bkcCouplingBlock`, `bkcAlpha_eq_zero_iff`, `bkcCouplingBlock_balanced`,
  `bkcHamiltonian`, `bkcHamiltonian_transpose`, `bkcFullPort_isPhysicallyRealizable`,
  `bkcFullPort_symplecticProject_pr`
- `bkcWitnessV`, `bkcWitnessV_isSymplecticBasis`, `bkcWitnessS`, `bkc_nonvacuity_witness`

## Source correspondence

- `QIRKAv11.tex` (`arXiv:2605.07152v1`):
  - Section 5 (`\label{sec:lowchannel_detailed}`, `eq:benchmark2_fullport_template`,
    lines 1083–1279).
  - Section 6 (`\label{sec:bkc_benchmark}`, `eq:bkc_fullport_template_compact`, lines 1280–1542).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_07152

open scoped Matrix

/-! ### 1. Kronecker Product with $I_2$ and Section 5 Full-Port Dilation -/

section LowChannelPortHamiltonian

/-- Kronecker product $M \otimes I_2 \in \mathbb{R}^{(p \times 2) \times (q \times 2)}$ for a
spatial coupling matrix $M \in \mathbb{R}^{p \times q}$. -/
def kronEyeTwo {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p × Fin 2) (Fin q × Fin 2) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦ if a = b then M i j else 0

@[simp]
theorem kronEyeTwo_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) (a : Fin 2)
    (j : Fin q) (b : Fin 2) :
    kronEyeTwo M (i, a) (j, b) = if a = b then M i j else 0 := rfl

theorem kronEyeTwo_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (kronEyeTwo M)ᵀ = kronEyeTwo Mᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kronEyeTwo, eq_comm]

theorem kronEyeTwo_mul {p q s : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin s) ℝ) :
    kronEyeTwo M * kronEyeTwo N = kronEyeTwo (M * N) := by
  ext ⟨i, a⟩ ⟨k, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kronEyeTwo_apply]
  fin_cases a <;> fin_cases c <;> simp

theorem kronEyeTwo_mul_sympJ_mul_transpose_mul_sympJ {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) :
    kronEyeTwo M * sympJ q * (kronEyeTwo M)ᵀ * sympJ p = -kronEyeTwo (M * Mᵀ) := by
  ext ⟨i, a⟩ ⟨k, c⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    kronEyeTwo_apply, sympJ_apply, Matrix.neg_apply]
  fin_cases a <;> fin_cases c <;>
    simp [jTwo_apply, Finset.mul_sum, mul_comm]

/-- External channel coupling matrix
$B_{\mathrm{ch}} = (S \mathrm{diag}(\sqrt{\kappa_{\mathrm{ch}}})) \otimes I_2
  \in \mathbb{R}^{2n \times 2m}$ (Section 5, line 1115). -/
noncomputable def lowChannelBCh {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ :=
  kronEyeTwo (S * Matrix.diagonal fun l ↦ Real.sqrt (kappaCh l))

/-- Hidden site-wise damping coupling matrix
$B_{\mathrm{site}} = \mathrm{diag}(\sqrt{\kappa_{\mathrm{site}}}) \otimes I_2
  \in \mathbb{R}^{2n \times 2n}$ (Section 5, line 1120). -/
noncomputable def lowChannelBSite {n : ℕ} (kappaSite : Fin n → ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  kronEyeTwo (Matrix.diagonal fun j ↦ Real.sqrt (kappaSite j))

/-- Full-port coupling matrix $B_{\mathrm{tot}} = [B_{\mathrm{ch}},\, B_{\mathrm{site}}]$
indexed by `(Fin m ⊕ Fin n) × Fin 2` (Section 5, line 1127). -/
noncomputable def lowChannelBTot {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    Matrix (Fin n × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ :=
  Matrix.of fun row ⟨col, b⟩ ↦
    Sum.elim (fun l ↦ lowChannelBCh S kappaCh row (l, b))
      (fun k ↦ lowChannelBSite kappaSite row (k, b)) col

/-- Full-port symplectic structure matrix $J_{\mathrm{tot}} = \mathrm{blkdiag}(J_m, J_n)$
indexed by `(Fin m ⊕ Fin n) × Fin 2` (Section 5, line 1129). -/
def lowChannelJTot (m n : ℕ) :
    Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ :=
  Matrix.of fun ⟨p, a⟩ ⟨q, b⟩ ↦
    match p, q with
    | Sum.inl i, Sum.inl j => sympJ m (i, a) (j, b)
    | Sum.inr i, Sum.inr j => sympJ n (i, a) (j, b)
    | _, _ => 0

/-- Reindexing equivalence `((Fin m ⊕ Fin n) × Fin 2) ≃ (Fin (m + n) × Fin 2)` preserving the
canonical block-diagonal symplectic structure `lowChannelJTot m n ↔ sympJ (m + n)`. -/
def sumSympEquiv (m n : ℕ) : ((Fin m ⊕ Fin n) × Fin 2) ≃ (Fin (m + n) × Fin 2) :=
  Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 2))

theorem lowChannelJTot_reindex (m n : ℕ) :
    (lowChannelJTot m n).submatrix (sumSympEquiv m n).symm (sumSympEquiv m n).symm =
      sympJ (m + n) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.submatrix_apply, sumSympEquiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, lowChannelJTot, sympJ_apply]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]

/-- Full-port drift matrix
$A = J_n R + \tfrac{1}{2} B_{\mathrm{tot}} J_{\mathrm{tot}} B_{\mathrm{tot}}^\top J_n$
(`eq:benchmark2_fullport_template`, line 1137). -/
noncomputable def lowChannelDrift {n m : ℕ}
    (R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  sympJ n * R +
    ((1 / 2 : ℝ) •
      (lowChannelBTot S kappaCh kappaSite * lowChannelJTot m n *
        (lowChannelBTot S kappaCh kappaSite)ᵀ * sympJ n))

/-- Full-port output matrix $C_{\mathrm{tot}} = J_{\mathrm{tot}} B_{\mathrm{tot}}^\top J_n$
(`eq:benchmark2_fullport_template`, line 1138). -/
noncomputable def lowChannelCTot {n m : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    Matrix ((Fin m ⊕ Fin n) × Fin 2) (Fin n × Fin 2) ℝ :=
  lowChannelJTot m n * (lowChannelBTot S kappaCh kappaSite)ᵀ * sympJ n

/-- External-port output matrix $C_{\mathrm{ext}} = J_m B_{\mathrm{ch}}^\top J_n$ (first $2m$ rows
of $C_{\mathrm{tot}}$, line 1378). -/
noncomputable def lowChannelCExt {n m : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (kappaCh : Fin m → ℝ) :
    Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ :=
  sympJ m * (lowChannelBCh S kappaCh)ᵀ * sympJ n

/-- Spatial damping matrix
$\Gamma = S \mathrm{diag}(\kappa_{\mathrm{ch}}) S^\top +
  \mathrm{diag}(\kappa_{\mathrm{site}}) \in \mathbb{R}^{n \times n}$. -/
def lowChannelSpatialDamping {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S * Matrix.diagonal kappaCh * Sᵀ + Matrix.diagonal kappaSite

private lemma lowChannelBTot_block_split {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    lowChannelBTot S kappaCh kappaSite * lowChannelJTot m n *
        (lowChannelBTot S kappaCh kappaSite)ᵀ =
      lowChannelBCh S kappaCh * sympJ m * (lowChannelBCh S kappaCh)ᵀ +
        lowChannelBSite kappaSite * sympJ n * (lowChannelBSite kappaSite)ᵀ := by
  ext row col
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, lowChannelBTot, lowChannelJTot, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, mul_zero, add_zero, zero_add, Finset.sum_const_zero]

/-- **Algebraic simplification of the full-port drift matrix**: for nonnegative damping rates
$\kappa_{\mathrm{ch}} \ge 0$ and $\kappa_{\mathrm{site}} \ge 0$,
$$A = J_n R - \tfrac{1}{2} (\Gamma \otimes I_2),$$
where $\Gamma = S \mathrm{diag}(\kappa_{\mathrm{ch}}) S^\top +
\mathrm{diag}(\kappa_{\mathrm{site}})$. -/
theorem lowChannelDrift_eq {n m : ℕ}
    (R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ)
    {kappaCh : Fin m → ℝ} {kappaSite : Fin n → ℝ}
    (hCh : ∀ l : Fin m, 0 ≤ kappaCh l) (hSite : ∀ j : Fin n, 0 ≤ kappaSite j) :
    lowChannelDrift R S kappaCh kappaSite =
      sympJ n * R - (1 / 2 : ℝ) • kronEyeTwo (lowChannelSpatialDamping S kappaCh kappaSite) := by
  unfold lowChannelDrift
  rw [sub_eq_add_neg]
  congr 1
  rw [← smul_neg]
  congr 1
  rw [lowChannelBTot_block_split, Matrix.add_mul,
    lowChannelBCh, lowChannelBSite,
    kronEyeTwo_mul_sympJ_mul_transpose_mul_sympJ,
    kronEyeTwo_mul_sympJ_mul_transpose_mul_sympJ]
  have hch_diag :
      (S * Matrix.diagonal fun l ↦ Real.sqrt (kappaCh l)) *
        (S * Matrix.diagonal fun l ↦ Real.sqrt (kappaCh l))ᵀ =
      S * Matrix.diagonal kappaCh * Sᵀ := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    exact congrArg (fun D ↦ S * D * Sᵀ)
      (congrArg Matrix.diagonal (funext fun l ↦ Real.mul_self_sqrt (hCh l)))
  have hsite_diag :
      (Matrix.diagonal fun j ↦ Real.sqrt (kappaSite j)) *
        (Matrix.diagonal fun j ↦ Real.sqrt (kappaSite j))ᵀ =
      Matrix.diagonal kappaSite := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ Real.mul_self_sqrt (hSite j))
  rw [hch_diag, hsite_diag]
  ext ⟨j, a⟩ ⟨k, b⟩
  by_cases hab : a = b <;> simp [kronEyeTwo, lowChannelSpatialDamping, hab, add_comm]

/-- Reindexed full-port coupling matrix
$B_{\mathrm{tot}} \in \mathbb{R}^{(n \times 2) \times ((m + n) \times 2)}$. -/
noncomputable def lowChannelBTotReindexed {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    Matrix (Fin n × Fin 2) (Fin (m + n) × Fin 2) ℝ :=
  (lowChannelBTot S kappaCh kappaSite).submatrix id (sumSympEquiv m n).symm

/-- Reindexed full-port output matrix
$C_{\mathrm{tot}} \in \mathbb{R}^{((m + n) \times 2) \times (n \times 2)}$. -/
noncomputable def lowChannelCTotReindexed {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    Matrix (Fin (m + n) × Fin 2) (Fin n × Fin 2) ℝ :=
  (lowChannelCTot S kappaCh kappaSite).submatrix (sumSympEquiv m n).symm id

private lemma lowChannel_reindex_template {n m : ℕ}
    (R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    lowChannelDrift R S kappaCh kappaSite =
      (prTemplate R (lowChannelBTotReindexed S kappaCh kappaSite)).1 ∧
    lowChannelCTotReindexed S kappaCh kappaSite =
      (prTemplate R (lowChannelBTotReindexed S kappaCh kappaSite)).2.2.1 := by
  have hB : lowChannelBTotReindexed S kappaCh kappaSite * sympJ (m + n) *
      (lowChannelBTotReindexed S kappaCh kappaSite)ᵀ =
      lowChannelBTot S kappaCh kappaSite * lowChannelJTot m n *
        (lowChannelBTot S kappaCh kappaSite)ᵀ := by
    rw [← lowChannelJTot_reindex m n]
    ext row col
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      lowChannelBTotReindexed]
    rw [← Equiv.sum_comp (sumSympEquiv m n).symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [← Equiv.sum_comp (sumSympEquiv m n).symm]
  have hC : lowChannelCTotReindexed S kappaCh kappaSite =
      sympJ (m + n) * (lowChannelBTotReindexed S kappaCh kappaSite)ᵀ * sympJ n := by
    rw [← lowChannelJTot_reindex m n]
    ext row col
    simp only [lowChannelCTotReindexed, lowChannelCTot, Matrix.submatrix_apply, id_eq,
      Matrix.mul_apply, Matrix.transpose_apply, lowChannelBTotReindexed]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [← Equiv.sum_comp (sumSympEquiv m n).symm]
  rw [lowChannelDrift, prTemplate_def, hB]
  exact ⟨rfl, hC⟩

/-- **Physical realizability of the low-channel full-port dilation
(`eq:benchmark2_fullport_template`)**: for any symmetric energy matrix $R = R^\top$, the full-port
dilation $(A, B_{\mathrm{tot}}, C_{\mathrm{tot}}, I_{2(m+n)})$ satisfies all three physical
realizability conditions identically. -/
theorem lowChannelFullPort_isPhysicallyRealizable {n m : ℕ}
    {R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ} (hR : Rᵀ = R)
    (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    IsPhysicallyRealizable
      (lowChannelDrift R S kappaCh kappaSite)
      (lowChannelBTotReindexed S kappaCh kappaSite)
      (lowChannelCTotReindexed S kappaCh kappaSite)
      (1 : Matrix (Fin (m + n) × Fin 2) (Fin (m + n) × Fin 2) ℝ) := by
  rcases lowChannel_reindex_template R S kappaCh kappaSite with ⟨hA, hC⟩
  rw [hA, hC]
  exact isPhysicallyRealizable_prTemplate hR (lowChannelBTotReindexed S kappaCh kappaSite)

/-- **Full-port symplectic projection preservation (Section 5, line 1190)**:
projecting the full-port dilation $(A, B_{\mathrm{tot}}, C_{\mathrm{tot}}, I_{2(m+n)})$ by any
symplectic basis $V \in \mathbb{R}^{2n \times 2r}$ ($V^\top J_n V = J_r$) with
$U = J_r^{-1} V^\top J_n$ yields $U V = I_{2r}$ and a reduced full-port model whose PR residuals
vanish identically. -/
theorem lowChannelFullPort_symplecticProject_pr {n m r : ℕ}
    {R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ} (hR : Rᵀ = R)
    (S : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ)
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    let U := sympTestBasis V
    let A := lowChannelDrift R S kappaCh kappaSite
    let Btot := lowChannelBTotReindexed S kappaCh kappaSite
    let Ctot := lowChannelCTotReindexed S kappaCh kappaSite
    U * V = 1 ∧
      IsPhysicallyRealizable (U * A * V) (U * Btot) (Ctot * V)
        (1 : Matrix (Fin (m + n) × Fin 2) (Fin (m + n) × Fin 2) ℝ) :=
  ⟨hV.sympTestBasis_mul_self,
    (lowChannelFullPort_isPhysicallyRealizable hR S kappaCh kappaSite).symplecticProject V⟩

end LowChannelPortHamiltonian

/-! ### 2. Section 6: Bosonic Kitaev–Majorana Chain (BKC) Benchmark -/

section BosonicKitaevChain

/-- Anisotropic coupling parameter $\alpha = |\lambda| - |J|$ (Section 6, line 1321). -/
def bkcAlpha (lam J : ℝ) : ℝ := |lam| - |J|

/-- Symmetric coupling parameter $\beta = |\lambda| + |J|$ (Section 6, line 1323). -/
def bkcBeta (lam J : ℝ) : ℝ := |lam| + |J|

/-- Nearest-neighbour $2 \times 2$ quadrature coupling block
$R_1 = \begin{bmatrix} 0 & \beta \\ \alpha & 0 \end{bmatrix}$ (Section 6, line 1315). -/
def bkcCouplingBlock (lam J : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 ∧ b = 1 then bkcBeta lam J
    else if a = 1 ∧ b = 0 then bkcAlpha lam J
    else 0

/-- Balanced regime characterization (Section 6, line 1325): $\alpha = 0$ if and only if
$|J| = |\lambda|$, in which $R_1 = \begin{bmatrix} 0 & 2|\lambda| \\ 0 & 0 \end{bmatrix}$
has unidirectional quadrature coupling. -/
theorem bkcAlpha_eq_zero_iff (lam J : ℝ) : bkcAlpha lam J = 0 ↔ |J| = |lam| := by
  unfold bkcAlpha
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem bkcCouplingBlock_balanced {lam J : ℝ} (hbal : |J| = |lam|) :
    bkcCouplingBlock lam J =
      Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 2 * |lam| else 0 := by
  ext a b
  unfold bkcCouplingBlock bkcBeta
  have ha : bkcAlpha lam J = 0 := (bkcAlpha_eq_zero_iff lam J).mpr hbal
  rw [ha]
  fin_cases a <;> fin_cases b <;> simp [hbal, two_mul]

/-- Block-tridiagonal Bosonic Kitaev–Majorana chain energy matrix
$R \in \mathbb{R}^{2n \times 2n}$ with on-site blocks $R_0^{(j)} = \omega_j I_2$ and
nearest-neighbour coupling blocks $R_1$ (`Section 6`, lines 1303–1319). -/
def bkcHamiltonian {n : ℕ} (omega : Fin n → ℝ) (lam J : ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if i = j then (if a = b then omega i else 0)
    else if (i : ℕ) = (j : ℕ) + 1 then bkcCouplingBlock lam J a b
    else if (j : ℕ) = (i : ℕ) + 1 then bkcCouplingBlock lam J b a
    else 0

/-- Symmetry $R^\top = R$ of the BKC block-tridiagonal Hamiltonian for all site frequencies
$\omega_j$ and couplings $\lambda, J \in \mathbb{R}$. -/
theorem bkcHamiltonian_transpose {n : ℕ} (omega : Fin n → ℝ) (lam J : ℝ) :
    (bkcHamiltonian omega lam J)ᵀ = bkcHamiltonian omega lam J := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, bkcHamiltonian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [eq_comm]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-- **Exact physical realizability of the BKC full-port realization
(`eq:bkc_fullport_template_compact`, line 1362)** and its Q-IRKA reduced full-port model. -/
theorem bkcFullPort_isPhysicallyRealizable {n m : ℕ}
    (omega : Fin n → ℝ) (lam J : ℝ)
    (S_ext : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ) :
    IsPhysicallyRealizable
      (lowChannelDrift (bkcHamiltonian omega lam J) S_ext kappaCh kappaSite)
      (lowChannelBTotReindexed S_ext kappaCh kappaSite)
      (lowChannelCTotReindexed S_ext kappaCh kappaSite)
      (1 : Matrix (Fin (m + n) × Fin 2) (Fin (m + n) × Fin 2) ℝ) :=
  lowChannelFullPort_isPhysicallyRealizable (bkcHamiltonian_transpose omega lam J)
    S_ext kappaCh kappaSite

theorem bkcFullPort_symplecticProject_pr {n m r : ℕ}
    (omega : Fin n → ℝ) (lam J : ℝ)
    (S_ext : Matrix (Fin n) (Fin m) ℝ)
    (kappaCh : Fin m → ℝ) (kappaSite : Fin n → ℝ)
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    let U := sympTestBasis V
    let A := lowChannelDrift (bkcHamiltonian omega lam J) S_ext kappaCh kappaSite
    let Btot := lowChannelBTotReindexed S_ext kappaCh kappaSite
    let Ctot := lowChannelCTotReindexed S_ext kappaCh kappaSite
    U * V = 1 ∧
      IsPhysicallyRealizable (U * A * V) (U * Btot) (Ctot * V)
        (1 : Matrix (Fin (m + n) × Fin 2) (Fin (m + n) × Fin 2) ℝ) :=
  ⟨hV.sympTestBasis_mul_self,
    (bkcFullPort_isPhysicallyRealizable omega lam J S_ext kappaCh kappaSite).symplecticProject V⟩

end BosonicKitaevChain

/-! ### 3. Concrete Non-Degenerate Joint Non-Vacuity Witness ($n = 2, m = 1, r = 1$) -/

/-- Non-orthogonal symplectic basis
$V_{\mathrm{wit}} \in \mathbb{R}^{(2 \times 2) \times (1 \times 2)}$ supporting the first bosonic
mode with reciprocal quadrature scalings $2$ and $1/2$
($V_{\mathrm{wit}}^\top J_2 V_{\mathrm{wit}} = J_1$). -/
noncomputable def bkcWitnessV : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨_, b⟩ ↦
    if i = 0 ∧ a = 0 ∧ b = 0 then (2 : ℝ)
    else if i = 0 ∧ a = 1 ∧ b = 1 then (1 / 2 : ℝ)
    else 0

theorem bkcWitnessV_isSymplecticBasis : IsSymplecticBasis bkcWitnessV := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i
  fin_cases j
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, bkcWitnessV, sympJ_apply, jTwo_apply]

/-- Boundary channel attachment matrix
$S_{\mathrm{ext}} = [1, 0]^\top \in \mathbb{R}^{2 \times 1}$ driving site $0$ of the 2-site BKC
chain. -/
def bkcWitnessS : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- **Joint Non-Vacuity Witness for the BKC Full-Port System and Q-IRKA Reduction**:
For the balanced $n = 2$ bosonic Kitaev–Majorana chain ($\omega = (1, 1)$, $\lambda = J = 1$,
$\alpha = 0, \beta = 2$) with $m = 1$ boundary channel and $r = 1$ reduced order via
$V_{\mathrm{wit}}$:
1. $V_{\mathrm{wit}}$ is a non-orthogonal symplectic basis
   ($V_{\mathrm{wit}}^\top J_2 V_{\mathrm{wit}} = J_1$),
2. The full-port BKC system $(A, B_{\mathrm{tot}}, C_{\mathrm{tot}}, I_6)$ is physically realizable,
3. The Q-IRKA reduced full-port model
   $(U A V_{\mathrm{wit}}, U B_{\mathrm{tot}}, C_{\mathrm{tot}} V_{\mathrm{wit}}, I_6)$
   is physically realizable with zero structural defects ($\Delta_{\mathrm{symp}} = 0$,
   $\Delta_{\mathrm{left}} = 0$, $\Delta_{\mathrm{PR},j} = 0$). -/
theorem bkc_nonvacuity_witness :
    let omega : Fin 2 → ℝ := fun _ ↦ 1
    let kappaCh : Fin 1 → ℝ := fun _ ↦ 1
    let kappaSite : Fin 2 → ℝ := fun _ ↦ 1
    let A := lowChannelDrift (bkcHamiltonian omega 1 1) bkcWitnessS kappaCh kappaSite
    let Btot := lowChannelBTotReindexed bkcWitnessS kappaCh kappaSite
    let Ctot := lowChannelCTotReindexed bkcWitnessS kappaCh kappaSite
    let V := bkcWitnessV
    let U := sympTestBasis V
    IsSymplecticBasis V ∧
      IsPhysicallyRealizable A Btot Ctot 1 ∧
      IsPhysicallyRealizable (U * A * V) (U * Btot) (Ctot * V) 1 ∧
      sympDefect V = 0 ∧
      leftInvDefect V = 0 ∧
      prDefect1 (U * A * V) (U * Btot) = 0 ∧
      prDefect2 (U * Btot) (Ctot * V) 1 = 0 ∧
      prDefect3 (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) = 0 := by
  dsimp only
  have hV := bkcWitnessV_isSymplecticBasis
  have hPR := bkcFullPort_isPhysicallyRealizable (fun _ : Fin 2 ↦ (1 : ℝ)) 1 1
    bkcWitnessS (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
  have hPRr := hPR.symplecticProject bkcWitnessV
  rcases hPRr.prDefects_eq_zero with ⟨hd1, hd2, hd3⟩
  exact ⟨hV, hPR, hPRr, hV.sympDefect_eq_zero, hV.leftInvDefect_eq_zero, hd1, hd2, hd3⟩

end Papers.arxiv_2605_07152
