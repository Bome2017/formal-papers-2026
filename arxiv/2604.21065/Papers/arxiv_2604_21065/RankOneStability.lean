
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
public import Papers.arxiv_2604_21065.EndemicStability
public import Papers.arxiv_2604_21065.Equilibria

/-!
# Global Endemic Stability for Rank-One Matrices (`arXiv:2604.21065v1`, Appendix G & Section V)

This module formalizes Appendix G (`\label{sec:rank-one}`, Proposition 2
`\label{theo:stability_end_rank1}`) and the 5-population benchmark network of Section V of
Giulia Gatti and Giacomo Como, *"On the dynamic behavior of the
network SIRS epidemic model"* (`arXiv:2604.21065v1`):

1. **Rank-one interaction matrix $W = a b^T$, reproduction number $R_0 = (a^T b)/\bar{\gamma}$,
   and equilibrium identities**: `rankOneMatrix`, `rankOneH`, `rankOneMatrix_mulVec`,
   `isIrreducible_rankOneMatrix`, `basicReproductionNumber_rankOneMatrix`,
   `rankOne_sum_a_b_xStar_eq_gammaBar`, `IsSIRSEquilibrium.rankOne_y_eq`, and
   `one_lt_basicReproductionNumber_of_isEndemicEquilibrium_rankOne`.
2. **Logarithmic-quadratic Lyapunov function $V = V_1 + V_2 + V_3$** (Appendix G, lines 967–985):
   `rankOneLyapunovV1`, `rankOneLyapunovV2`, `rankOneLyapunovV3`, `rankOneLyapunov`, positive
   definiteness (`rankOneLyapunov_nonneg`, `rankOneLyapunov_eq_zero_iff`), orbital derivatives
   (`hasDerivWithinAt_rankOneLyapunov`, `hasDerivAt_rankOneLyapunov`), and the cancellation law
   `rankOneLyapunovDeriv_eq_add`.
3. **Proposition 2 (`\label{theo:stability_end_rank1}`, Appendix G)**:
   uniform positive lower bound on $h(y(t))$ (`rankOneH_ge_pos_of_isSIRSSolution`), global
   convergence on $\mathcal{X} \setminus \{y = \mathbf{0}\}$
   (`tendsto_endemicEquilibrium_of_rankOne`), and full asymptotic stability with exact region of
   attraction $\mathcal{X} \setminus \{y = \mathbf{0}\}$ (`theo_stability_end_rank1`).
4. **Section V 5-population network**:
   `simDelta`, `simScaledW`, `simDelta_pos`, `isIrreducible_simScaledW`, and
   `one_lt_basicReproductionNumber_simScaledW`.
-/

public section

namespace Papers.arxiv_2604_21065

open Filter Function Matrix Metric Real Set Topology
open scoped Matrix NNReal Topology

noncomputable section

variable {V : Type*}

/-! ### 1. Rank-One Interaction Matrix $W = a b^T$, $R_0$, and Equilibrium Identities -/

/-- Rank-one interaction matrix $W = a b^T$ with entries $W_{ij} = a_i b_j$ (Appendix G, p. 8). -/
def rankOneMatrix (a b : V → ℝ) : Matrix V V ℝ := Matrix.of fun i j ↦ a i * b j

@[simp] theorem rankOneMatrix_apply (a b : V → ℝ) (i j : V) :
    rankOneMatrix a b i j = a i * b j := by rfl

theorem rankOneMatrix_eq_vecMulVec (a b : V → ℝ) : rankOneMatrix a b = Matrix.vecMulVec a b := by
  rfl

theorem rankOneMatrix_nonneg {a b : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (i j : V) :
    0 ≤ rankOneMatrix a b i j := mul_nonneg (ha i) (hb j)

/-- For positive activity and infectiousness profiles $a, b > \mathbf{0}$, $W = a b^T$ is
irreducible. -/
theorem isIrreducible_rankOneMatrix {a b : V → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (rankOneMatrix a b).IsIrreducible :=
  ⟨rankOneMatrix_nonneg (fun i ↦ (ha i).le) (fun j ↦ (hb j).le),
   fun i j ↦ ⟨@Quiver.Hom.toPath V (rankOneMatrix a b).toQuiver i j ⟨mul_pos (ha i) (hb j)⟩,
     by rw [@Quiver.Path.length_toPath V (rankOneMatrix a b).toQuiver]; exact Nat.one_pos⟩⟩

variable [Fintype V]

/-- Weighted infection functional $h(y) = b^T y = \sum_{j \in \mathcal{V}} b_j y_j$
(Appendix G, p. 8). -/
def rankOneH (b y : V → ℝ) : ℝ := ∑ j, b j * y j

theorem rankOneH_def (b y : V → ℝ) : rankOneH b y = ∑ j, b j * y j := by rfl
theorem rankOneH_eq_dotProduct (b y : V → ℝ) : rankOneH b y = b ⬝ᵥ y := by rfl
@[simp] theorem rankOneH_zero (b : V → ℝ) : rankOneH b 0 = 0 := by simp [rankOneH]

@[simp] theorem rankOneMatrix_mulVec (a b y : V → ℝ) (i : V) :
    (rankOneMatrix a b *ᵥ y) i = a i * rankOneH b y := by
  simp [rankOneMatrix, rankOneH, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem rankOneH_nonneg {b y : V → ℝ} (hb : ∀ j, 0 ≤ b j) (hy : ∀ j, 0 ≤ y j) :
    0 ≤ rankOneH b y := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (hy j)

theorem rankOneH_pos_of_ne_zero {b y : V → ℝ} (hb : ∀ j, 0 < b j) (hy : ∀ j, 0 ≤ y j)
    (hy_ne : y ≠ 0) : 0 < rankOneH b y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy_ne
  exact lt_of_lt_of_le (mul_pos (hb j) (lt_of_le_of_ne (hy j) (Ne.symm hj)))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hb k).le (hy k)) (Finset.mem_univ j))

theorem rankOneH_eq_zero_iff {b y : V → ℝ} (hb : ∀ j, 0 < b j) (hy : ∀ j, 0 ≤ y j) :
    rankOneH b y = 0 ↔ y = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (rankOneH_pos_of_ne_zero hb hy hne).ne' h0,
   fun h ↦ by subst h; exact rankOneH_zero b⟩

/-- For homogeneous recovery rate $\gamma = \bar{\gamma} \mathbf{1}$, $a$ is a right eigenvector
of $[\gamma]^{-1} (a b^T)$ with eigenvalue $(a^T b) / \bar{\gamma}$. -/
theorem scaledInteractionMatrix_rankOneMatrix_mulVec_self [DecidableEq V] (a b : V → ℝ) (γBar : ℝ) :
    scaledInteractionMatrix (rankOneMatrix a b) (fun _ ↦ γBar) *ᵥ a =
      ((∑ i, a i * b i) / γBar) • a := by
  ext i; simp only [Matrix.mulVec, dotProduct, scaledInteractionMatrix_apply, rankOneMatrix_apply,
    Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- In the rank-one network SIRS model with $W = a b^T$ ($a, b > \mathbf{0}$) and homogeneous
recovery rate $\gamma = \bar{\gamma} \mathbf{1}$ ($\bar{\gamma} > 0$),
$R_0 = (\sum_i a_i b_i) / \bar{\gamma}$ (Proposition 2, Appendix G). -/
theorem basicReproductionNumber_rankOneMatrix [DecidableEq V] [Nonempty V] {a b : V → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {γBar : ℝ} (hγ : 0 < γBar) :
    basicReproductionNumber (rankOneMatrix a b) (fun _ ↦ γBar) = (∑ i, a i * b i) / γBar := by
  rw [basicReproductionNumber_def]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec
    (isIrreducible_scaledInteractionMatrix (isIrreducible_rankOneMatrix ha hb) (fun _ ↦ hγ))
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (hb i).le) hγ.le) ha
    (scaledInteractionMatrix_rankOneMatrix_mulVec_self a b γBar)

theorem IsSIRSEquilibrium.rankOne_mul_x_eq {a b γ δ : V → ℝ} {pStar : SIRSState V}
    (hpStar : IsSIRSEquilibrium (rankOneMatrix a b) γ δ pStar) (i : V) :
    a i * rankOneH b pStar.2.1 * pStar.1 i = γ i * pStar.2.1 i := by
  simpa [rankOneMatrix_mulVec] using hpStar.mulVec_mul_x_eq i

theorem IsEndemicEquilibrium.rankOneH_pos {W : Matrix V V ℝ} {b γ δ : V → ℝ}
    (hb : ∀ j, 0 < b j) {pStar : SIRSState V} (hpStar : IsEndemicEquilibrium W γ δ pStar) :
    0 < rankOneH b pStar.2.1 := by
  obtain ⟨hp_eq, hy_ne⟩ := isEndemicEquilibrium_iff.mp hpStar
  exact rankOneH_pos_of_ne_zero hb
    (fun j ↦ ((mem_sirsStateSpace_iff.mp hp_eq.mem_sirsStateSpace).1 j).2.1) hy_ne

/-- **Rank-one endemic equilibrium conservation identity** (Appendix G): at any endemic equilibrium
$p^* = (x^*, y^*, z^*)$ of the rank-one network SIRS system with $W = a b^T$, $b > \mathbf{0}$, and
homogeneous recovery rate $\gamma = \bar{\gamma} \mathbf{1}$,
$\sum_{i \in \mathcal{V}} a_i b_i x^*_i = \bar{\gamma}$. -/
theorem rankOne_sum_a_b_xStar_eq_gammaBar {a b δ : V → ℝ} (hb : ∀ j, 0 < b j) {γBar : ℝ}
    {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar) :
    ∑ i : V, a i * b i * pStar.1 i = γBar := by
  refine mul_right_cancel₀ (hpStar.rankOneH_pos hb).ne' ?_
  calc (∑ i : V, a i * b i * pStar.1 i) * rankOneH b pStar.2.1
      = ∑ i : V, b i * (a i * rankOneH b pStar.2.1 * pStar.1 i) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : V, b i * (γBar * pStar.2.1 i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [(isEndemicEquilibrium_iff.mp hpStar).1.rankOne_mul_x_eq i]
    _ = γBar * rankOneH b pStar.2.1 := by
        simp only [rankOneH, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit formula for the infected equilibrium fraction $y^*_i$ of the rank-one network SIRS
system in terms of $h^* = h(y^*)$:
$y^*_i = a_i h^* / (\gamma_i + (1 + \gamma_i / \delta_i) a_i h^*)$. -/
theorem IsSIRSEquilibrium.rankOne_y_eq {a b γ δ : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {pStar : SIRSState V}
    (hpStar : IsSIRSEquilibrium (rankOneMatrix a b) γ δ pStar) (i : V) :
    pStar.2.1 i =
      a i * rankOneH b pStar.2.1 / (γ i + (1 + γ i / δ i) * (a i * rankOneH b pStar.2.1)) := by
  obtain ⟨hnonneg, hsum⟩ := mem_sirsStateSpace_iff.mp hpStar.mem_sirsStateSpace
  have hh_nn : 0 ≤ rankOneH b pStar.2.1 := rankOneH_nonneg hb (fun j ↦ (hnonneg j).2.1)
  have hγi := hγ i; have hδi := hδ i
  have hden : 0 < γ i + (1 + γ i / δ i) * (a i * rankOneH b pStar.2.1) :=
    add_pos_of_pos_of_nonneg hγi (mul_nonneg (by positivity) (mul_nonneg (ha i) hh_nn))
  have hz : pStar.2.2 i = (γ i / δ i) * pStar.2.1 i := by
    rw [div_mul_eq_mul_div, eq_div_iff hδi.ne', mul_comm (pStar.2.2 i), ← hpStar.gamma_mul_y_eq i]
  have hx : pStar.1 i = 1 - (1 + γ i / δ i) * pStar.2.1 i := by linarith [hsum i, hz]
  have hmain := hpStar.rankOne_mul_x_eq i
  rw [hx] at hmain; rw [eq_div_iff hden.ne']; linarith

/-- Any endemic equilibrium of the rank-one SIRS system with homogeneous recovery rate
$\gamma = \bar{\gamma} \mathbf{1}$ necessarily has $R_0 = (\sum_i a_i b_i) / \bar{\gamma} > 1$. -/
theorem one_lt_basicReproductionNumber_of_isEndemicEquilibrium_rankOne [DecidableEq V]
    {a b δ : V → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {γBar : ℝ} (hγ : 0 < γBar)
    (hδ : ∀ i, 0 < δ i) {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar) :
    1 < basicReproductionNumber (rankOneMatrix a b) (fun _ ↦ γBar) := by
  have : Nonempty V := hpStar.nonempty
  obtain ⟨hnonneg, hsum⟩ :=
    mem_sirsStateSpace_iff.mp (isEndemicEquilibrium_iff.mp hpStar).1.mem_sirsStateSpace
  rw [basicReproductionNumber_rankOneMatrix ha hb hγ, one_lt_div hγ,
    ← rankOne_sum_a_b_xStar_eq_gammaBar hb hpStar]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hy := hpStar.y_pos (isIrreducible_rankOneMatrix ha hb) hδ i
  exact mul_lt_of_lt_one_right (mul_pos (ha i) (hb i))
    (by linarith [hsum i, (hnonneg i).2.2])

/-! ### 2. Logarithmic-Quadratic Lyapunov Function $V = V_1 + V_2 + V_3$ (Appendix G) -/

/-- Susceptible quadratic Lyapunov term
$V_1(p) = \frac{1}{2} \sum_{i \in \mathcal{V}} \frac{b_i}{x^*_i} (x_i - x^*_i)^2$ (line 969). -/
def rankOneLyapunovV1 (b : V → ℝ) (pStar p : SIRSState V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, (b i / pStar.1 i) * (p.1 i - pStar.1 i) ^ 2

/-- Recovered quadratic Lyapunov term
$V_2(p) = \frac{1}{2} \sum_{i \in \mathcal{V}} \frac{\delta_i b_i}{\bar{\gamma} x^*_i}
(z_i - z^*_i)^2$ (line 969). -/
def rankOneLyapunovV2 (b δ : V → ℝ) (γBar : ℝ) (pStar p : SIRSState V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, (δ i * b i / (γBar * pStar.1 i)) * (p.2.2 i - pStar.2.2 i) ^ 2

/-- Logarithmic infection Lyapunov term $V_3(p) = h(y) - h^* + h^* \ln(h^* / h(y))$ (line 970). -/
def rankOneLyapunovV3 (b : V → ℝ) (pStar p : SIRSState V) : ℝ :=
  rankOneH b p.2.1 - rankOneH b pStar.2.1 +
    rankOneH b pStar.2.1 * Real.log (rankOneH b pStar.2.1 / rankOneH b p.2.1)

/-- Total logarithmic-quadratic Lyapunov function $V(p) = V_1(p) + V_2(p) + V_3(p)$ (line 971). -/
def rankOneLyapunov (b δ : V → ℝ) (γBar : ℝ) (pStar p : SIRSState V) : ℝ :=
  rankOneLyapunovV1 b pStar p + rankOneLyapunovV2 b δ γBar pStar p + rankOneLyapunovV3 b pStar p

@[simp] theorem rankOneLyapunovV1_self (b : V → ℝ) (pStar : SIRSState V) :
    rankOneLyapunovV1 b pStar pStar = 0 := by simp [rankOneLyapunovV1]
@[simp] theorem rankOneLyapunovV2_self (b δ : V → ℝ) (γBar : ℝ) (pStar : SIRSState V) :
    rankOneLyapunovV2 b δ γBar pStar pStar = 0 := by simp [rankOneLyapunovV2]
@[simp] theorem rankOneLyapunovV3_self (b : V → ℝ) {pStar : SIRSState V}
    (hh : rankOneH b pStar.2.1 ≠ 0) : rankOneLyapunovV3 b pStar pStar = 0 := by
  simp [rankOneLyapunovV3, div_self hh]
@[simp] theorem rankOneLyapunov_self (b δ : V → ℝ) (γBar : ℝ) {pStar : SIRSState V}
    (hh : rankOneH b pStar.2.1 ≠ 0) : rankOneLyapunov b δ γBar pStar pStar = 0 := by
  simp [rankOneLyapunov, rankOneLyapunovV3_self b hh]

theorem rankOneLyapunovV1_nonneg {b : V → ℝ} (hb : ∀ i, 0 ≤ b i) {pStar : SIRSState V}
    (hxStar : ∀ i, 0 < pStar.1 i) (p : SIRSState V) : 0 ≤ rankOneLyapunovV1 b pStar p :=
  mul_nonneg (by norm_num) <|
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hb i) (hxStar i).le) (sq_nonneg _)

theorem rankOneLyapunovV2_nonneg {b δ : V → ℝ} (hb : ∀ i, 0 ≤ b i) (hδ : ∀ i, 0 ≤ δ i)
    {γBar : ℝ} (hγ : 0 < γBar) {pStar : SIRSState V} (hxStar : ∀ i, 0 < pStar.1 i)
    (p : SIRSState V) : 0 ≤ rankOneLyapunovV2 b δ γBar pStar p :=
  mul_nonneg (by norm_num) <| Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (mul_nonneg (hδ i) (hb i)) (mul_pos hγ (hxStar i)).le) (sq_nonneg _)

theorem rankOneLyapunovV3_nonneg {b : V → ℝ} {pStar p : SIRSState V}
    (hhStar : 0 < rankOneH b pStar.2.1) (hh : 0 < rankOneH b p.2.1) :
    0 ≤ rankOneLyapunovV3 b pStar p := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hh hhStar)
  have hinv : Real.log (rankOneH b pStar.2.1 / rankOneH b p.2.1) =
      -Real.log (rankOneH b p.2.1 / rankOneH b pStar.2.1) := by rw [← Real.log_inv, inv_div]
  have hrew : rankOneLyapunovV3 b pStar p = rankOneH b pStar.2.1 *
      (rankOneH b p.2.1 / rankOneH b pStar.2.1 - 1 -
        Real.log (rankOneH b p.2.1 / rankOneH b pStar.2.1)) := by
    unfold rankOneLyapunovV3; rw [hinv]; field_simp [hhStar.ne']; ring
  rw [hrew]; exact mul_nonneg hhStar.le (by linarith)

theorem rankOneLyapunov_nonneg {b δ : V → ℝ} (hb : ∀ i, 0 ≤ b i) (hδ : ∀ i, 0 ≤ δ i)
    {γBar : ℝ} (hγ : 0 < γBar) {pStar p : SIRSState V} (hxStar : ∀ i, 0 < pStar.1 i)
    (hhStar : 0 < rankOneH b pStar.2.1) (hh : 0 < rankOneH b p.2.1) :
    0 ≤ rankOneLyapunov b δ γBar pStar p :=
  add_nonneg (add_nonneg (rankOneLyapunovV1_nonneg hb hxStar p)
    (rankOneLyapunovV2_nonneg hb hδ hγ hxStar p)) (rankOneLyapunovV3_nonneg hhStar hh)

theorem rankOneLyapunovV1_eq_zero_iff {b : V → ℝ} (hb : ∀ i, 0 < b i) {pStar : SIRSState V}
    (hxStar : ∀ i, 0 < pStar.1 i) {p : SIRSState V} :
    rankOneLyapunovV1 b pStar p = 0 ↔ p.1 = pStar.1 := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun h ↦ by simp [rankOneLyapunovV1, h]⟩
  have hsum0 := (mul_eq_zero.mp h0).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (div_nonneg (hb j).le (hxStar j).le) (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hterm0).resolve_left (div_pos (hb i) (hxStar i)).ne'))

theorem rankOneLyapunovV2_eq_zero_iff {b δ : V → ℝ} (hb : ∀ i, 0 < b i) (hδ : ∀ i, 0 < δ i)
    {γBar : ℝ} (hγ : 0 < γBar) {pStar : SIRSState V} (hxStar : ∀ i, 0 < pStar.1 i)
    {p : SIRSState V} :
    rankOneLyapunovV2 b δ γBar pStar p = 0 ↔ p.2.2 = pStar.2.2 := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun h ↦ by simp [rankOneLyapunovV2, h]⟩
  have hsum0 := (mul_eq_zero.mp h0).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (div_nonneg (mul_pos (hδ j) (hb j)).le (mul_pos hγ (hxStar j)).le)
      (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left
    (div_pos (mul_pos (hδ i) (hb i)) (mul_pos hγ (hxStar i))).ne'))

theorem rankOneLyapunovV3_eq_zero_iff {b : V → ℝ} {pStar p : SIRSState V}
    (hhStar : 0 < rankOneH b pStar.2.1) (hh : 0 < rankOneH b p.2.1) :
    rankOneLyapunovV3 b pStar p = 0 ↔ rankOneH b p.2.1 = rankOneH b pStar.2.1 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [rankOneLyapunovV3, h, div_self hhStar.ne']⟩
  have hu_pos : 0 < rankOneH b p.2.1 / rankOneH b pStar.2.1 := div_pos hh hhStar
  have hinv : Real.log (rankOneH b pStar.2.1 / rankOneH b p.2.1) =
      -Real.log (rankOneH b p.2.1 / rankOneH b pStar.2.1) := by rw [← Real.log_inv, inv_div]
  have hrew : rankOneLyapunovV3 b pStar p = rankOneH b pStar.2.1 *
      (rankOneH b p.2.1 / rankOneH b pStar.2.1 - 1 -
        Real.log (rankOneH b p.2.1 / rankOneH b pStar.2.1)) := by
    unfold rankOneLyapunovV3; rw [hinv]; field_simp [hhStar.ne']; ring
  rw [hrew] at h0
  have hlog_eq : Real.log (rankOneH b p.2.1 / rankOneH b pStar.2.1) + 1 =
      rankOneH b p.2.1 / rankOneH b pStar.2.1 := by
    linarith [(mul_eq_zero.mp h0).resolve_left hhStar.ne']
  have hlog0 : Real.log (rankOneH b p.2.1 / rankOneH b pStar.2.1) = 0 := by
    by_contra hne; have hlt := Real.add_one_lt_exp hne; rw [Real.exp_log hu_pos] at hlt; linarith
  exact (div_eq_one_iff_eq hhStar.ne').mp (by linarith)

/-- Positive-definiteness characterization of $V$: for $p, p^* \in \mathcal{X}$ with $h(y) > 0$,
$h(y^*) > 0$, $b, \delta > \mathbf{0}$, $\bar{\gamma} > 0$, and $x^* > \mathbf{0}$,
$V(p) = 0 \iff p = p^*$. -/
theorem rankOneLyapunov_eq_zero_iff {b δ : V → ℝ} (hb : ∀ i, 0 < b i) (hδ : ∀ i, 0 < δ i)
    {γBar : ℝ} (hγ : 0 < γBar) {pStar p : SIRSState V} (hpStar : pStar ∈ sirsStateSpace V)
    (hp : p ∈ sirsStateSpace V) (hxStar : ∀ i, 0 < pStar.1 i)
    (hhStar : 0 < rankOneH b pStar.2.1) (hh : 0 < rankOneH b p.2.1) :
    rankOneLyapunov b δ γBar pStar p = 0 ↔ p = pStar := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact rankOneLyapunov_self b δ γBar hhStar.ne'⟩
  have hV1_nn := rankOneLyapunovV1_nonneg (fun i ↦ (hb i).le) hxStar p
  have hV2_nn := rankOneLyapunovV2_nonneg (fun i ↦ (hb i).le) (fun i ↦ (hδ i).le) hγ hxStar p
  have hV3_nn := rankOneLyapunovV3_nonneg hhStar hh
  unfold rankOneLyapunov at h0
  have hx_eq : p.1 = pStar.1 := (rankOneLyapunovV1_eq_zero_iff hb hxStar).mp (by linarith)
  have hz_eq : p.2.2 = pStar.2.2 :=
    (rankOneLyapunovV2_eq_zero_iff hb hδ hγ hxStar).mp (by linarith)
  have hy_eq : p.2.1 = pStar.2.1 := funext fun i ↦ by
    linarith [(mem_sirsStateSpace_iff.mp hp).2 i, (mem_sirsStateSpace_iff.mp hpStar).2 i,
      congrFun hx_eq i, congrFun hz_eq i]
  rcases p with ⟨x, y, z⟩; rcases pStar with ⟨xS, yS, zS⟩
  exact Prod.ext hx_eq (Prod.ext hy_eq hz_eq)

/-! ### 3. Orbital Derivatives of $V_1, V_2, V_3, V$ and Cancellation Identity (lines 973–985) -/

/-- Exact orbital derivative expression $\dot{V}_1(p)$ (Appendix G, lines 973–974). -/
def rankOneLyapunovV1Deriv (a b δ : V → ℝ) (pStar p : SIRSState V) : ℝ :=
  -(∑ i : V, (b i * a i * rankOneH b p.2.1 / pStar.1 i) * (p.1 i - pStar.1 i) ^ 2) -
    (rankOneH b p.2.1 - rankOneH b pStar.2.1) * (∑ i : V, b i * a i * (p.1 i - pStar.1 i)) +
    ∑ i : V, (b i * δ i / pStar.1 i) * (p.1 i - pStar.1 i) * (p.2.2 i - pStar.2.2 i)

/-- Exact orbital derivative expression $\dot{V}_2(p)$ on $\mathcal{X}$ (lines 975–977). -/
def rankOneLyapunovV2Deriv (b δ : V → ℝ) (γBar : ℝ) (pStar p : SIRSState V) : ℝ :=
  -(∑ i : V, (δ i * b i / pStar.1 i) * (p.2.2 i - pStar.2.2 i) * (p.1 i - pStar.1 i)) -
    ∑ i : V, (δ i * b i * (γBar + δ i) / (γBar * pStar.1 i)) * (p.2.2 i - pStar.2.2 i) ^ 2

/-- Exact orbital derivative expression $\dot{V}_3(p)$ (Appendix G, line 980). -/
def rankOneLyapunovV3Deriv (a b : V → ℝ) (pStar p : SIRSState V) : ℝ :=
  (rankOneH b p.2.1 - rankOneH b pStar.2.1) * ∑ i : V, b i * a i * (p.1 i - pStar.1 i)

/-- Exact cancelled orbital derivative expression $\dot{V}(p)$ (Appendix G, lines 982–984). -/
def rankOneLyapunovDeriv (a b δ : V → ℝ) (γBar : ℝ) (pStar p : SIRSState V) : ℝ :=
  -∑ i : V, ((b i * a i * rankOneH b p.2.1 / pStar.1 i) * (p.1 i - pStar.1 i) ^ 2 +
    (δ i * b i * (γBar + δ i) / (γBar * pStar.1 i)) * (p.2.2 i - pStar.2.2 i) ^ 2)

/-- **Lyapunov derivative cancellation identity** (Appendix G, lines 982–984):
$\dot{V}_1(p) + \dot{V}_2(p) + \dot{V}_3(p) = \dot{V}(p)$. -/
theorem rankOneLyapunovDeriv_eq_add (a b δ : V → ℝ) (γBar : ℝ) (pStar p : SIRSState V) :
    rankOneLyapunovV1Deriv a b δ pStar p + rankOneLyapunovV2Deriv b δ γBar pStar p +
      rankOneLyapunovV3Deriv a b pStar p = rankOneLyapunovDeriv a b δ γBar pStar p := by
  unfold rankOneLyapunovV1Deriv rankOneLyapunovV2Deriv rankOneLyapunovV3Deriv rankOneLyapunovDeriv
  rw [Finset.sum_add_distrib]
  have hcross :
      (∑ i : V, (b i * δ i / pStar.1 i) * (p.1 i - pStar.1 i) * (p.2.2 i - pStar.2.2 i)) =
      ∑ i : V, (δ i * b i / pStar.1 i) * (p.2.2 i - pStar.2.2 i) * (p.1 i - pStar.1 i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcross]; ring

theorem rankOneLyapunovDeriv_nonpos {a b δ : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hδ : ∀ i, 0 ≤ δ i) {γBar : ℝ} (hγ : 0 < γBar) {pStar p : SIRSState V}
    (hxStar : ∀ i, 0 < pStar.1 i) (hh : 0 ≤ rankOneH b p.2.1) :
    rankOneLyapunovDeriv a b δ γBar pStar p ≤ 0 := by
  unfold rankOneLyapunovDeriv; rw [neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hb i) (ha i)) hh) (hxStar i).le) (sq_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hδ i) (hb i)) (by linarith [hδ i]))
      (mul_pos hγ (hxStar i)).le) (sq_nonneg _))

/-- On $\{p \in \mathcal{X} : h(y) > 0\}$, $\dot{V}(p) = 0 \iff p = p^*$ (Appendix G, line 985). -/
theorem rankOneLyapunovDeriv_eq_zero_iff {a b δ : V → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar) {pStar p : SIRSState V}
    (hpStar : pStar ∈ sirsStateSpace V) (hp : p ∈ sirsStateSpace V)
    (hxStar : ∀ i, 0 < pStar.1 i) (hh : 0 < rankOneH b p.2.1) :
    rankOneLyapunovDeriv a b δ γBar pStar p = 0 ↔ p = pStar := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp [rankOneLyapunovDeriv]⟩
  have hsum0 := neg_eq_zero.mp h0
  have h1_nn (j : V) : 0 ≤ (b j * a j * rankOneH b p.2.1 / pStar.1 j) * (p.1 j - pStar.1 j) ^ 2 :=
    mul_nonneg (div_nonneg (mul_pos (mul_pos (hb j) (ha j)) hh).le (hxStar j).le) (sq_nonneg _)
  have h2_nn (j : V) : 0 ≤ (δ j * b j * (γBar + δ j) / (γBar * pStar.1 j)) *
      (p.2.2 j - pStar.2.2 j) ^ 2 :=
    mul_nonneg (div_nonneg (mul_pos (mul_pos (hδ j) (hb j)) (by linarith [hδ j])).le
      (mul_pos hγ (hxStar j)).le) (sq_nonneg _)
  have hterm0 (i : V) := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    add_nonneg (h1_nn j) (h2_nn j)).mp hsum0 i (Finset.mem_univ i)
  have hx_eq : p.1 = pStar.1 := funext fun i ↦ by
    have h1_0 : (b i * a i * rankOneH b p.2.1 / pStar.1 i) * (p.1 i - pStar.1 i) ^ 2 = 0 := by
      linarith [hterm0 i, h1_nn i, h2_nn i]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1_0).resolve_left
      (div_pos (mul_pos (mul_pos (hb i) (ha i)) hh) (hxStar i)).ne'))
  have hz_eq : p.2.2 = pStar.2.2 := funext fun i ↦ by
    have h2_0 : (δ i * b i * (γBar + δ i) / (γBar * pStar.1 i)) *
        (p.2.2 i - pStar.2.2 i) ^ 2 = 0 := by linarith [hterm0 i, h1_nn i, h2_nn i]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2_0).resolve_left
      (div_pos (mul_pos (mul_pos (hδ i) (hb i)) (by linarith [hδ i]))
        (mul_pos hγ (hxStar i))).ne'))
  have hy_eq : p.2.1 = pStar.2.1 := funext fun i ↦ by
    linarith [(mem_sirsStateSpace_iff.mp hp).2 i, (mem_sirsStateSpace_iff.mp hpStar).2 i,
      congrFun hx_eq i, congrFun hz_eq i]
  rcases p with ⟨x, y, z⟩; rcases pStar with ⟨xS, yS, zS⟩
  exact Prod.ext hx_eq (Prod.ext hy_eq hz_eq)

/-- Within-set derivative of $V_1(p(t))$ along a rank-one SIRS trajectory (lines 973–974). -/
theorem hasDerivWithinAt_rankOneLyapunovV1 {a b γ δ : V → ℝ} {pStar : SIRSState V}
    (hpStar : IsSIRSEquilibrium (rankOneMatrix a b) γ δ pStar)
    (hxStar : ∀ i, pStar.1 i ≠ 0) {p : ℝ → SIRSState V} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p (sirsVectorField (rankOneMatrix a b) γ δ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ rankOneLyapunovV1 b pStar (p r))
      (rankOneLyapunovV1Deriv a b δ pStar (p t)) s t := by
  unfold rankOneLyapunovV1
  have hpi (i : V) : HasDerivWithinAt (fun r ↦ (p r).1 i)
      ((sirsVectorField (rankOneMatrix a b) γ δ (p t)).1 i) s t := (hasDerivWithinAt_pi.mp hp.fst) i
  have hsum : HasDerivWithinAt
      (fun r ↦ ∑ i : V, (b i / pStar.1 i) * ((p r).1 i - pStar.1 i) ^ 2)
      (∑ i : V, (b i / pStar.1 i) *
        (2 * ((p t).1 i - pStar.1 i) * (sirsVectorField (rankOneMatrix a b) γ δ (p t)).1 i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ by
      have hsub := (hpi i).sub_const (pStar.1 i)
      exact (by simpa only [sq] using (hsub.fun_mul hsub).congr_deriv (by ring) :
        HasDerivWithinAt (fun r ↦ ((p r).1 i - pStar.1 i) ^ 2) _ s t).const_mul (b i / pStar.1 i)
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Finset.mul_sum]
  have hterm (i : V) :
      (1 / 2 : ℝ) * ((b i / pStar.1 i) *
        (2 * ((p t).1 i - pStar.1 i) * (sirsVectorField (rankOneMatrix a b) γ δ (p t)).1 i)) =
      -((b i * a i * rankOneH b (p t).2.1 / pStar.1 i) * ((p t).1 i - pStar.1 i) ^ 2) -
        (rankOneH b (p t).2.1 - rankOneH b pStar.2.1) * (b i * a i * ((p t).1 i - pStar.1 i)) +
        (b i * δ i / pStar.1 i) * ((p t).1 i - pStar.1 i) * ((p t).2.2 i - pStar.2.2 i) := by
    rw [sirsVectorField_fst, rankOneMatrix_mulVec]
    have heq_i : δ i * pStar.2.2 i = a i * rankOneH b pStar.2.1 * pStar.1 i := by
      linarith [hpStar.rankOne_mul_x_eq i, hpStar.gamma_mul_y_eq i]
    have hxdot : -(a i * rankOneH b (p t).2.1) * (p t).1 i + δ i * (p t).2.2 i =
        -(a i * rankOneH b (p t).2.1) * ((p t).1 i - pStar.1 i) -
          a i * pStar.1 i * (rankOneH b (p t).2.1 - rankOneH b pStar.2.1) +
          δ i * ((p t).2.2 i - pStar.2.2 i) := by linarith [heq_i]
    rw [hxdot]; have hxs := hxStar i; field_simp [hxs]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; unfold rankOneLyapunovV1Deriv
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]

theorem hasDerivAt_rankOneLyapunovV1 {a b γ δ : V → ℝ} {pStar : SIRSState V}
    (hpStar : IsSIRSEquilibrium (rankOneMatrix a b) γ δ pStar)
    (hxStar : ∀ i, pStar.1 i ≠ 0) {p : ℝ → SIRSState V} {t : ℝ}
    (hp : HasDerivAt p (sirsVectorField (rankOneMatrix a b) γ δ (p t)) t) :
    HasDerivAt (fun r ↦ rankOneLyapunovV1 b pStar (p r))
      (rankOneLyapunovV1Deriv a b δ pStar (p t)) t :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_rankOneLyapunovV1 hpStar hxStar (hasDerivWithinAt_univ.mpr hp)

/-- Within-set derivative of $V_2(p(t))$ along a rank-one SIRS trajectory in $\mathcal{X}$
(lines 975–977). -/
theorem hasDerivWithinAt_rankOneLyapunovV2 {a b δ : V → ℝ} {γBar : ℝ} (hγ : γBar ≠ 0)
    {pStar : SIRSState V}
    (hpStar : IsSIRSEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} {s : Set ℝ} {t : ℝ} (hpt : p t ∈ sirsStateSpace V)
    (hp : HasDerivWithinAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ rankOneLyapunovV2 b δ γBar pStar (p r))
      (rankOneLyapunovV2Deriv b δ γBar pStar (p t)) s t := by
  unfold rankOneLyapunovV2
  have hpi (i : V) : HasDerivWithinAt (fun r ↦ (p r).2.2 i)
      ((sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)).2.2 i) s t :=
    (hasDerivWithinAt_pi.mp hp.snd.snd) i
  have hsum : HasDerivWithinAt
      (fun r ↦ ∑ i : V, (δ i * b i / (γBar * pStar.1 i)) * ((p r).2.2 i - pStar.2.2 i) ^ 2)
      (∑ i : V, (δ i * b i / (γBar * pStar.1 i)) *
        (2 * ((p t).2.2 i - pStar.2.2 i) *
          (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)).2.2 i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ by
      have hsub := (hpi i).sub_const (pStar.2.2 i)
      exact (by simpa only [sq] using (hsub.fun_mul hsub).congr_deriv (by ring) :
        HasDerivWithinAt (fun r ↦ ((p r).2.2 i - pStar.2.2 i) ^ 2) _ s t).const_mul
          (δ i * b i / (γBar * pStar.1 i))
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Finset.mul_sum]
  have hterm (i : V) :
      (1 / 2 : ℝ) * ((δ i * b i / (γBar * pStar.1 i)) *
        (2 * ((p t).2.2 i - pStar.2.2 i) *
          (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)).2.2 i)) =
      -((δ i * b i / pStar.1 i) * ((p t).2.2 i - pStar.2.2 i) * ((p t).1 i - pStar.1 i)) -
        (δ i * b i * (γBar + δ i) / (γBar * pStar.1 i)) * ((p t).2.2 i - pStar.2.2 i) ^ 2 := by
    rw [sirsVectorField_snd_snd]
    have hy_diff : (p t).2.1 i - pStar.2.1 i =
        -((p t).1 i - pStar.1 i) - ((p t).2.2 i - pStar.2.2 i) := by
      linarith [(mem_sirsStateSpace_iff.mp hpt).2 i,
        (mem_sirsStateSpace_iff.mp hpStar.mem_sirsStateSpace).2 i]
    have hzdot : γBar * (p t).2.1 i - δ i * (p t).2.2 i =
        -γBar * ((p t).1 i - pStar.1 i) - (γBar + δ i) * ((p t).2.2 i - pStar.2.2 i) := by
      calc γBar * (p t).2.1 i - δ i * (p t).2.2 i
          = γBar * ((p t).2.1 i - pStar.2.1 i) - δ i * ((p t).2.2 i - pStar.2.2 i) := by
            linarith [hpStar.gamma_mul_y_eq i]
        _ = -γBar * ((p t).1 i - pStar.1 i) - (γBar + δ i) * ((p t).2.2 i - pStar.2.2 i) := by
            rw [hy_diff]; ring
    rw [hzdot]
    by_cases hxs : pStar.1 i = 0
    · simp [hxs]
    · field_simp [hγ, hxs]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; unfold rankOneLyapunovV2Deriv
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

theorem hasDerivAt_rankOneLyapunovV2 {a b δ : V → ℝ} {γBar : ℝ} (hγ : γBar ≠ 0)
    {pStar : SIRSState V}
    (hpStar : IsSIRSEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} {t : ℝ} (hpt : p t ∈ sirsStateSpace V)
    (hp : HasDerivAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) t) :
    HasDerivAt (fun r ↦ rankOneLyapunovV2 b δ γBar pStar (p r))
      (rankOneLyapunovV2Deriv b δ γBar pStar (p t)) t :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_rankOneLyapunovV2 hγ hpStar hpt (hasDerivWithinAt_univ.mpr hp)

/-- Within-set derivative of $h(y(t))$ along a rank-one SIRS trajectory. -/
theorem hasDerivWithinAt_rankOneH {a b δ : V → ℝ} {γBar : ℝ} {p : ℝ → SIRSState V} {s : Set ℝ}
    {t : ℝ}
    (hp : HasDerivWithinAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ rankOneH b (p r).2.1)
      (rankOneH b (p t).2.1 * ((∑ i : V, b i * a i * (p t).1 i) - γBar)) s t := by
  unfold rankOneH
  have hpi (j : V) : HasDerivWithinAt (fun r ↦ (p r).2.1 j)
      ((sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)).2.1 j) s t :=
    (hasDerivWithinAt_pi.mp hp.snd.fst) j
  refine (HasDerivWithinAt.fun_sum fun j _ ↦ (hpi j).const_mul (b j)).congr_deriv ?_
  calc ∑ j : V, b j * (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)).2.1 j
      = ∑ i : V, b i * (a i * (∑ j : V, b j * (p t).2.1 j) * (p t).1 i - γBar * (p t).2.1 i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [sirsVectorField_snd_fst, rankOneMatrix_mulVec, rankOneH_def]
    _ = (∑ j : V, b j * (p t).2.1 j) * ((∑ i : V, b i * a i * (p t).1 i) - γBar) := by
        simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem hasDerivWithinAt_rankOneH_of_isEndemicEquilibrium {a b δ : V → ℝ} (hb : ∀ j, 0 < b j)
    {γBar : ℝ} {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ rankOneH b (p r).2.1)
      (rankOneH b (p t).2.1 * ∑ i : V, b i * a i * ((p t).1 i - pStar.1 i)) s t := by
  refine (hasDerivWithinAt_rankOneH hp).congr_deriv ?_
  rw [← rankOne_sum_a_b_xStar_eq_gammaBar hb hpStar, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Within-set derivative of $V_3(p(t))$ along a rank-one SIRS trajectory with $h(y(t)) \ne 0$
(line 980). -/
theorem hasDerivWithinAt_rankOneLyapunovV3 {a b δ : V → ℝ} (hb : ∀ j, 0 < b j) {γBar : ℝ}
    {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} {s : Set ℝ} {t : ℝ} (hh : rankOneH b (p t).2.1 ≠ 0)
    (hp : HasDerivWithinAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ rankOneLyapunovV3 b pStar (p r))
      (rankOneLyapunovV3Deriv a b pStar (p t)) s t := by
  unfold rankOneLyapunovV3
  have hhStar : 0 < rankOneH b pStar.2.1 := hpStar.rankOneH_pos hb
  have hhd := hasDerivWithinAt_rankOneH_of_isEndemicEquilibrium hb hpStar hp
  have hdiv := (hasDerivWithinAt_const t s (rankOneH b pStar.2.1)).div hhd hh
  have hlog := (hdiv.log (div_ne_zero hhStar.ne' hh)).const_mul (rankOneH b pStar.2.1)
  refine ((hhd.sub_const (rankOneH b pStar.2.1)).add hlog).congr_deriv ?_
  unfold rankOneLyapunovV3Deriv; dsimp only [Pi.div_apply]
  have hhStar_ne := hhStar.ne'; field_simp [hh, hhStar_ne]; ring

theorem hasDerivAt_rankOneLyapunovV3 {a b δ : V → ℝ} (hb : ∀ j, 0 < b j) {γBar : ℝ}
    {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} {t : ℝ} (hh : rankOneH b (p t).2.1 ≠ 0)
    (hp : HasDerivAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) t) :
    HasDerivAt (fun r ↦ rankOneLyapunovV3 b pStar (p r))
      (rankOneLyapunovV3Deriv a b pStar (p t)) t :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_rankOneLyapunovV3 hb hpStar hh (hasDerivWithinAt_univ.mpr hp)

/-- Within-set derivative of the total Lyapunov function $V(p(t))$ along a rank-one SIRS trajectory
in $\mathcal{X} \setminus \{y = \mathbf{0}\}$ (lines 982–984). -/
theorem hasDerivWithinAt_rankOneLyapunov {a b δ : V → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar) {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} {s : Set ℝ} {t : ℝ} (hpt : p t ∈ sirsStateSpace V)
    (hh : rankOneH b (p t).2.1 ≠ 0)
    (hp : HasDerivWithinAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ rankOneLyapunov b δ γBar pStar (p r))
      (rankOneLyapunovDeriv a b δ γBar pStar (p t)) s t := by
  have hxStar : ∀ i, pStar.1 i ≠ 0 :=
    fun i ↦ (hpStar.x_pos (isIrreducible_rankOneMatrix ha hb) (fun _ ↦ hγ) hδ i).ne'
  have hpStar_eq := (isEndemicEquilibrium_iff.mp hpStar).1
  unfold rankOneLyapunov
  exact (((hasDerivWithinAt_rankOneLyapunovV1 hpStar_eq hxStar hp).add
    (hasDerivWithinAt_rankOneLyapunovV2 hγ.ne' hpStar_eq hpt hp)).add
    (hasDerivWithinAt_rankOneLyapunovV3 hb hpStar hh hp)).congr_deriv
    (rankOneLyapunovDeriv_eq_add a b δ γBar pStar (p t))

/-- Two-sided derivative of the total Lyapunov function $V(p(t))$ along a rank-one SIRS trajectory
in $\mathcal{X} \setminus \{y = \mathbf{0}\}$. -/
theorem hasDerivAt_rankOneLyapunov {a b δ : V → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar) {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} {t : ℝ} (hpt : p t ∈ sirsStateSpace V)
    (hh : rankOneH b (p t).2.1 ≠ 0)
    (hp : HasDerivAt p (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ (p t)) t) :
    HasDerivAt (fun r ↦ rankOneLyapunov b δ γBar pStar (p r))
      (rankOneLyapunovDeriv a b δ γBar pStar (p t)) t :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_rankOneLyapunov ha hb hδ hγ hpStar hpt hh (hasDerivWithinAt_univ.mpr hp)

/-! ### 4. Proposition 2 (`\label{theo:stability_end_rank1}`, Appendix G) -/

/-- Along any solution $p(t)$ of the rank-one network SIRS system starting in $\mathcal{X}$,
$h(y(t)) \ge h(y(0)) e^{-\bar{\gamma} t}$ for all $t \ge 0$. -/
theorem rankOneH_mul_exp_ge_of_isSIRSSolution {a b δ : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (hδ : ∀ i, 0 ≤ δ i) {γBar : ℝ} (hγ : 0 ≤ γBar)
    {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V)
    (hp : IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p) {t : ℝ} (ht : 0 ≤ t) :
    rankOneH b (p 0).2.1 * Real.exp (-γBar * t) ≤ rankOneH b (p t).2.1 := by
  have hpt : ∀ s ≥ (0 : ℝ), p s ∈ sirsStateSpace V :=
    mem_sirsStateSpace_of_isSIRSSolution (rankOneMatrix_nonneg ha hb) (fun _ ↦ hγ) hδ hp0 hp
  let w : ℝ → ℝ := fun s ↦ -(Real.exp (γBar * s) * rankOneH b (p s).2.1)
  let w' : ℝ → ℝ := fun s ↦
    -(Real.exp (γBar * s) * rankOneH b (p s).2.1 * ∑ i : V, b i * a i * (p s).1 i)
  have hwd0 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (γBar * r))
        (Real.exp (γBar * s) * γBar) (Ici 0) s := by
      simpa using (((hasDerivAt_id s).const_mul γBar).exp).hasDerivWithinAt
    refine (hexp.mul (hasDerivWithinAt_rankOneH (isSIRSSolution_iff.mp hp s hs))).neg.congr_deriv ?_
    dsimp [w']; ring
  have hw_cont : ContinuousOn w (Ici 0) := fun s hs ↦ (hwd0 s hs).continuousWithinAt
  have hwd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' s) (Ici s) s :=
    fun s hs ↦ (hwd0 s hs).mono (Ici_subset_Ici.mpr hs)
  have hw_le : ∀ s ∈ Ici (0 : ℝ), w' s ≤ -0 * w s := fun s hs ↦ by
    dsimp [w']; simp only [neg_zero, zero_mul, neg_nonpos]
    obtain ⟨hnonneg, _⟩ := mem_sirsStateSpace_iff.mp (hpt s hs)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (rankOneH_nonneg hb (fun j ↦ (hnonneg j).2.1)))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hb i) (ha i)) (hnonneg i).1)
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hw_cont hwd hw_le ht
  simp only [w, zero_mul, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one,
    neg_le_neg_iff] at hcomp
  calc rankOneH b (p 0).2.1 * Real.exp (-γBar * t)
      ≤ (Real.exp (γBar * t) * rankOneH b (p t).2.1) * Real.exp (-γBar * t) :=
        mul_le_mul_of_nonneg_right hcomp (Real.exp_pos _).le
    _ = rankOneH b (p t).2.1 * (Real.exp (γBar * t) * Real.exp (-γBar * t)) := by ring
    _ = rankOneH b (p t).2.1 := by rw [← Real.exp_add]; simp

/-- Along any solution $p(t)$ of the rank-one network SIRS system starting at
$p(0) \in \mathcal{X}$ with $y(0) \ne \mathbf{0}$ and $b > \mathbf{0}$, $h(y(t)) > 0$ for all
$t \ge 0$. -/
theorem rankOneH_pos_of_isSIRSSolution {a b δ : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j)
    (hδ : ∀ i, 0 ≤ δ i) {γBar : ℝ} (hγ : 0 ≤ γBar) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hy0 : (p 0).2.1 ≠ 0)
    (hp : IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p) {t : ℝ} (ht : 0 ≤ t) :
    0 < rankOneH b (p t).2.1 :=
  lt_of_lt_of_le
    (mul_pos (rankOneH_pos_of_ne_zero hb
      (fun j ↦ ((mem_sirsStateSpace_iff.mp hp0).1 j).2.1) hy0) (Real.exp_pos _))
    (rankOneH_mul_exp_ge_of_isSIRSSolution ha (fun j ↦ (hb j).le) hδ hγ hp0 hp ht)

/-- Along any solution $p(t)$ of the rank-one network SIRS system starting in
$\mathcal{X} \setminus \{y = \mathbf{0}\}$, $t \mapsto V(p(t))$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_rankOneLyapunov_of_isSIRSSolution {a b δ : V → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar)
    {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V) (hy0 : (p 0).2.1 ≠ 0)
    (hp : IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p) :
    AntitoneOn (fun t ↦ rankOneLyapunov b δ γBar pStar (p t)) (Ici 0) := by
  have hxStar : ∀ i, 0 < pStar.1 i :=
    hpStar.x_pos (isIrreducible_rankOneMatrix ha hb) (fun _ ↦ hγ) hδ
  have hpt : ∀ s ≥ (0 : ℝ), p s ∈ sirsStateSpace V :=
    mem_sirsStateSpace_of_isSIRSSolution (rankOneMatrix_nonneg (fun i ↦ (ha i).le)
      (fun j ↦ (hb j).le)) (fun _ ↦ hγ.le) (fun i ↦ (hδ i).le) hp0 hp
  have hh_pos : ∀ s ≥ (0 : ℝ), 0 < rankOneH b (p s).2.1 := fun s hs ↦
    rankOneH_pos_of_isSIRSSolution (fun i ↦ (ha i).le) hb (fun i ↦ (hδ i).le) hγ.le hp0 hy0 hp hs
  have hVd0 : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ rankOneLyapunov b δ γBar pStar (p r))
        (rankOneLyapunovDeriv a b δ γBar pStar (p s)) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_rankOneLyapunov ha hb hδ hγ hpStar (hpt s hs) (hh_pos s hs).ne'
      (isSIRSSolution_iff.mp hp s hs)
  have hV_cont : ContinuousOn (fun r ↦ rankOneLyapunov b δ γBar pStar (p r)) (Ici 0) :=
    fun s hs ↦ (hVd0 s hs).continuousWithinAt
  intro s₁ hs₁ s₂ _ hs₁₂
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hV_cont.mono (Ici_subset_Ici.mpr hs₁))
    (fun s hs ↦ (hVd0 s (hs₁.trans hs)).mono (Ici_subset_Ici.mpr (hs₁.trans hs)))
    (fun s hs ↦ by
      simpa using rankOneLyapunovDeriv_nonpos (fun i ↦ (ha i).le) (fun j ↦ (hb j).le)
        (fun i ↦ (hδ i).le) hγ hxStar (hh_pos s (hs₁.trans hs)).le)
    hs₁₂

/-- **Uniform positive lower bound on $h(y(t))$** along any solution in
$\mathcal{X} \setminus \{y = \mathbf{0}\}$:
$h(y(t)) \ge h^* \exp(-V(p(0)) / h^* - 1) > 0$ for all $t \ge 0$. -/
theorem rankOneH_ge_pos_of_isSIRSSolution {a b δ : V → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar)
    {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V) (hy0 : (p 0).2.1 ≠ 0)
    (hp : IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p) :
    let hMin : ℝ :=
      rankOneH b pStar.2.1 *
        Real.exp (-rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 - 1)
    0 < hMin ∧ ∀ t ≥ (0 : ℝ), hMin ≤ rankOneH b (p t).2.1 := by
  intro hMin
  have hxStar : ∀ i, 0 < pStar.1 i :=
    hpStar.x_pos (isIrreducible_rankOneMatrix ha hb) (fun _ ↦ hγ) hδ
  have hhStar : 0 < rankOneH b pStar.2.1 := hpStar.rankOneH_pos hb
  refine ⟨mul_pos hhStar (Real.exp_pos _), fun t ht ↦ ?_⟩
  have hh_t : 0 < rankOneH b (p t).2.1 :=
    rankOneH_pos_of_isSIRSSolution (fun i ↦ (ha i).le) hb (fun i ↦ (hδ i).le) hγ.le hp0 hy0 hp ht
  have hVt_le : rankOneLyapunov b δ γBar pStar (p t) ≤ rankOneLyapunov b δ γBar pStar (p 0) :=
    antitoneOn_rankOneLyapunov_of_isSIRSSolution ha hb hδ hγ hpStar hp0 hy0 hp
      (le_rfl : (0 : ℝ) ≤ 0) ht ht
  have hV1_nn := rankOneLyapunovV1_nonneg (fun i ↦ (hb i).le) hxStar (p t)
  have hV2_nn := rankOneLyapunovV2_nonneg (fun i ↦ (hb i).le) (fun i ↦ (hδ i).le) hγ hxStar (p t)
  have hV3_le : rankOneLyapunovV3 b pStar (p t) ≤ rankOneLyapunov b δ γBar pStar (p 0) :=
    (le_add_of_nonneg_left (add_nonneg hV1_nn hV2_nn)).trans hVt_le
  have hlog_mul : rankOneH b pStar.2.1 * Real.log (rankOneH b pStar.2.1 / rankOneH b (p t).2.1) ≤
      rankOneLyapunov b δ γBar pStar (p 0) + rankOneH b pStar.2.1 := by
    unfold rankOneLyapunovV3 at hV3_le; linarith [hh_t]
  have hlog_le : Real.log (rankOneH b pStar.2.1 / rankOneH b (p t).2.1) ≤
      rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 + 1 := by
    rw [← le_div_iff₀' hhStar] at hlog_mul
    exact hlog_mul.trans_eq (by rw [add_div, div_self hhStar.ne'])
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (div_pos hhStar hh_t)] at hexp_le
  have h1 : rankOneH b pStar.2.1 ≤
      rankOneH b (p t).2.1 *
        Real.exp (rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 + 1) := by
    rw [mul_comm (rankOneH b (p t).2.1)]; exact (div_le_iff₀ hh_t).mp hexp_le
  have h2 := mul_le_mul_of_nonneg_right h1
    (Real.exp_pos (-rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 - 1)).le
  calc hMin
      ≤ rankOneH b (p t).2.1 *
          (Real.exp (rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 + 1) *
            Real.exp (-rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 - 1)) := by
        dsimp [hMin]; linarith
    _ = rankOneH b (p t).2.1 := by
        rw [← Real.exp_add]
        have hsum0 : rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 + 1 +
            (-rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 - 1) = 0 := by ring
        rw [hsum0, Real.exp_zero, mul_one]

/-- Every solution of the network SIRS model starting in $\mathcal{X}$ is uniformly continuous on
$[0, \infty)$. -/
private theorem uniformContinuousOn_of_isSIRSSolution {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i)
    {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) :
    UniformContinuousOn p (Ici 0) := by
  have hpt : ∀ t ≥ (0 : ℝ), p t ∈ sirsStateSpace V :=
    mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp
  obtain ⟨M, hM⟩ := (isCompact_sirsStateSpace.image
    (contDiff_sirsVectorField W γ δ (n := 1)).continuous).isBounded.exists_norm_le
  have hM' : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hLip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖p t - p s‖ ≤ max M 1 * |t - s| :=
    fun s hs t ht ↦ by
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (isSIRSSolution_iff.mp hp)
          (fun r hr ↦ (hM _ ⟨p r, hpt r hr, rfl⟩).trans (le_max_left M 1)) hs ht
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  refine ⟨ε / max M 1, div_pos hε hM', fun s hs t ht hst ↦ ?_⟩
  rw [dist_eq_norm]; rw [Real.dist_eq] at hst
  calc ‖p s - p t‖ ≤ max M 1 * |s - t| := hLip t ht s hs
    _ < max M 1 * (ε / max M 1) := mul_lt_mul_of_pos_left hst hM'
    _ = ε := mul_div_cancel₀ ε hM'.ne'

/-- **Global attractivity of the endemic equilibrium on $\mathcal{X} \setminus \{y = \mathbf{0}\}$
for rank-one interaction matrices** (Proposition 2,
Appendix G). -/
theorem tendsto_endemicEquilibrium_of_rankOne {a b δ : V → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar)
    {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar)
    {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V) (hy0 : (p 0).2.1 ≠ 0)
    (hp : IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p) :
    Tendsto p atTop (𝓝 pStar) := by
  have hxStar : ∀ i, 0 < pStar.1 i :=
    hpStar.x_pos (isIrreducible_rankOneMatrix ha hb) (fun _ ↦ hγ) hδ
  have hhStar : 0 < rankOneH b pStar.2.1 := hpStar.rankOneH_pos hb
  have hpt : ∀ t ≥ (0 : ℝ), p t ∈ sirsStateSpace V :=
    mem_sirsStateSpace_of_isSIRSSolution (rankOneMatrix_nonneg (fun i ↦ (ha i).le)
      (fun j ↦ (hb j).le)) (fun _ ↦ hγ.le) (fun i ↦ (hδ i).le) hp0 hp
  have hh_pos : ∀ t ≥ (0 : ℝ), 0 < rankOneH b (p t).2.1 := fun t ht ↦
    rankOneH_pos_of_isSIRSSolution (fun i ↦ (ha i).le) hb (fun i ↦ (hδ i).le) hγ.le hp0 hy0 hp ht
  let g : ℝ → ℝ := fun t ↦ rankOneLyapunov b δ γBar pStar (p t)
  let g' : ℝ → ℝ := fun t ↦ rankOneLyapunovDeriv a b δ γBar pStar (p t)
  have hgd0 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_rankOneLyapunov ha hb hδ hγ hpStar (hpt t ht) (hh_pos t ht).ne'
      (isSIRSSolution_iff.mp hp t ht)
  have hg_cont : ContinuousOn g (Ici 0) := fun t ht ↦ (hgd0 t ht).continuousWithinAt
  have hgd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt g (g' t) (Ici t) t :=
    fun t ht ↦ (hgd0 t ht).mono (Ici_subset_Ici.mpr ht)
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_rankOneLyapunov_of_isSIRSSolution ha hb hδ hγ hpStar hp0 hy0 hp
  have hg_bdd : BddBelow (g '' Ici (0 : ℝ)) :=
    ⟨0, fun _ ⟨t, ht, hgt⟩ ↦ hgt ▸ rankOneLyapunov_nonneg (fun i ↦ (hb i).le)
      (fun i ↦ (hδ i).le) hγ hxStar hhStar (hh_pos t ht)⟩
  let L : ℝ := sInf (g '' Ici (0 : ℝ))
  have hg_lim : Tendsto g atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (g '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image g ⟨0, mem_Ici.mpr le_rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hg_bdd ⟨s, hs0, rfl⟩))]
    linarith [hg_anti hT0 hs0 ((le_max_left T 0).trans hs)]
  have hderiv_cont : Continuous (rankOneLyapunovDeriv a b δ γBar pStar) := by
    unfold rankOneLyapunovDeriv rankOneH; fun_prop
  have hg'_uc : UniformContinuousOn g' (Ici 0) :=
    (isCompact_sirsStateSpace.uniformContinuousOn_of_continuous hderiv_cont.continuousOn).comp
      (uniformContinuousOn_of_isSIRSSolution
        (rankOneMatrix_nonneg (fun i ↦ (ha i).le) (fun j ↦ (hb j).le))
        (fun _ ↦ hγ.le) (fun i ↦ (hδ i).le) hp0 hp)
      (fun t ht ↦ hpt t ht)
  have hneg_g'_lim : Tendsto (fun t ↦ -g' t) atTop (𝓝 0) := by
    simpa using (ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      hg_cont hg_lim hgd hg'_uc).neg
  let hMin : ℝ :=
    rankOneH b pStar.2.1 *
      Real.exp (-rankOneLyapunov b δ γBar pStar (p 0) / rankOneH b pStar.2.1 - 1)
  obtain ⟨hhMin_pos, hhMin_le⟩ :=
    rankOneH_ge_pos_of_isSIRSSolution ha hb hδ hγ hpStar hp0 hy0 hp
  have hterm_nonneg (t : ℝ) (ht : 0 ≤ t) (j : V) :
      0 ≤ (b j * a j * rankOneH b (p t).2.1 / pStar.1 j) * ((p t).1 j - pStar.1 j) ^ 2 +
        (δ j * b j * (γBar + δ j) / (γBar * pStar.1 j)) * ((p t).2.2 j - pStar.2.2 j) ^ 2 :=
    add_nonneg
      (mul_nonneg (div_nonneg (mul_pos (mul_pos (hb j) (ha j)) (hh_pos t ht)).le (hxStar j).le)
        (sq_nonneg _))
      (mul_nonneg (div_nonneg (mul_pos (mul_pos (hδ j) (hb j)) (by linarith [hδ j])).le
        (mul_pos hγ (hxStar j)).le) (sq_nonneg _))
  have hcoord_tendsto {u : ℝ → ℝ} {uStar c : ℝ} (hc : 0 < c)
      (hbound : ∀ t ≥ (0 : ℝ), c * (u t - uStar) ^ 2 ≤ -g' t) :
      Tendsto u atTop (𝓝 uStar) := by
    have hsq_lim : Tendsto (fun t ↦ (u t - uStar) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        (by simpa using hneg_g'_lim.div_const c)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (le_div_iff₀' hc).mpr (hbound t ht)
    have habs_lim : Tendsto (fun t ↦ |u t - uStar|) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [← tendsto_sub_nhds_zero_iff]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
  have hx_tendsto (i : V) : Tendsto (fun t ↦ (p t).1 i) atTop (𝓝 (pStar.1 i)) :=
    hcoord_tendsto (div_pos (mul_pos (mul_pos (hb i) (ha i)) hhMin_pos) (hxStar i)) fun t ht ↦ by
      have hsingle := Finset.single_le_sum (fun j _ ↦ hterm_nonneg t ht j) (Finset.mem_univ i)
      have h1 : (b i * a i * hMin / pStar.1 i) * ((p t).1 i - pStar.1 i) ^ 2 ≤
          (b i * a i * rankOneH b (p t).2.1 / pStar.1 i) * ((p t).1 i - pStar.1 i) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hhMin_le t ht) (mul_pos (hb i) (ha i)).le)
            (hxStar i).le)
          (sq_nonneg _)
      dsimp [g', rankOneLyapunovDeriv]; rw [neg_neg]
      exact h1.trans ((le_add_of_nonneg_right (mul_nonneg
        (div_nonneg (mul_pos (mul_pos (hδ i) (hb i)) (by linarith [hδ i])).le
          (mul_pos hγ (hxStar i)).le) (sq_nonneg _))).trans hsingle)
  have hz_tendsto (i : V) : Tendsto (fun t ↦ (p t).2.2 i) atTop (𝓝 (pStar.2.2 i)) :=
    hcoord_tendsto
      (div_pos (mul_pos (mul_pos (hδ i) (hb i)) (add_pos hγ (hδ i))) (mul_pos hγ (hxStar i)))
      fun t ht ↦ by
        have hsingle := Finset.single_le_sum (fun j _ ↦ hterm_nonneg t ht j) (Finset.mem_univ i)
        dsimp [g', rankOneLyapunovDeriv]; rw [neg_neg]
        exact (le_add_of_nonneg_left (mul_nonneg
          (div_nonneg (mul_pos (mul_pos (hb i) (ha i)) (hh_pos t ht)).le (hxStar i).le)
          (sq_nonneg _))).trans hsingle
  have hy_tendsto (i : V) : Tendsto (fun t ↦ (p t).2.1 i) atTop (𝓝 (pStar.2.1 i)) := by
    have hlim : Tendsto (fun t ↦ 1 - (p t).1 i - (p t).2.2 i) atTop
        (𝓝 (1 - pStar.1 i - pStar.2.2 i)) :=
      (tendsto_const_nhds.sub (hx_tendsto i)).sub (hz_tendsto i)
    have hsumStar :=
      (mem_sirsStateSpace_iff.mp (isEndemicEquilibrium_iff.mp hpStar).1.mem_sirsStateSpace).2 i
    rw [show 1 - pStar.1 i - pStar.2.2 i = pStar.2.1 i by linarith] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [(mem_sirsStateSpace_iff.mp (hpt t ht)).2 i]
  rw [Prod.tendsto_iff, Prod.tendsto_iff]
  exact ⟨tendsto_pi_nhds.mpr hx_tendsto, tendsto_pi_nhds.mpr hy_tendsto,
    tendsto_pi_nhds.mpr hz_tendsto⟩

/-- No trajectory starting in $\{p \in \mathcal{X} : y = \mathbf{0}\}$ converges to an endemic
equilibrium $p^*$. -/
theorem not_tendsto_endemicEquilibrium_of_y_eq_zero {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {pStar : SIRSState V} (hpStar : IsEndemicEquilibrium W γ δ pStar)
    {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) (hy0 : (p 0).2.1 = 0) :
    ¬ Tendsto p atTop (𝓝 pStar) := fun hlim ↦ by
  have hy_lim : Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 pStar.2.1) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hlim
  have hy_zero : Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (y_eq_zero_of_isSIRSSolution hp hy0 t ht).1.symm)
  exact (isEndemicEquilibrium_iff.mp hpStar).2 (tendsto_nhds_unique hy_lim hy_zero)

/-- **Proposition 2 (`\label{theo:stability_end_rank1}`, Appendix G)**:
For the network SIRS epidemic model with rank-one interaction matrix $W = a b^T$
($a, b > \mathbf{0}$), homogeneous recovery rate $\gamma = \bar{\gamma} \mathbf{1}$
($\bar{\gamma} > 0$), and loss-of-immunity rate $\delta > \mathbf{0}$, any endemic equilibrium
$p^* = (x^*, y^*, z^*) \in \mathcal{X}$ is locally exponentially and Lyapunov stable in
$\mathcal{X}$, and its region of attraction in $\mathcal{X}$ is
$\mathcal{X} \setminus \{y = \mathbf{0}\}$. -/
theorem theo_stability_end_rank1 {a b δ : V → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar) {pStar : SIRSState V}
    (hpStar : IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar) :
    ODE.IsLyapunovStableOn (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ)
      (sirsStateSpace V) pStar ∧
    (∀ r > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V →
        IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p →
        ‖p 0 - pStar‖ < δ₀ →
        ∀ t ≥ (0 : ℝ), p t ∈ sirsStateSpace V ∧ ‖p t - pStar‖ < r ∧
          ‖p t - pStar‖ ≤ K * Real.exp (-α * t) * ‖p 0 - pStar‖) ∧
    (∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V →
      IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p →
      (Tendsto p atTop (𝓝 pStar) ↔ (p 0).2.1 ≠ 0)) := by
  refine ⟨isLyapunovStableOn_endemicEquilibrium (isIrreducible_rankOneMatrix ha hb) (fun _ ↦ hγ)
      hδ hpStar, fun r hr ↦ ?_, fun p hp0 hp ↦
    ⟨fun hlim hy0 ↦ not_tendsto_endemicEquilibrium_of_y_eq_zero hpStar hp hy0 hlim,
     fun hy0 ↦ tendsto_endemicEquilibrium_of_rankOne ha hb hδ hγ hpStar hp0 hy0 hp⟩⟩
  obtain ⟨δ₀, hδ₀, K, hK, α, hα, hstab⟩ :=
    theo_stability_END_ii (isIrreducible_rankOneMatrix ha hb) (fun _ ↦ hγ) hδ hpStar hr
  exact ⟨δ₀, hδ₀, K, hK, α, hα, fun p hp0 hp h0 ↦ (hstab p hp0 hp h0).1⟩

/-- **Proposition 2 (`\label{theo:stability_end_rank1}`, threshold form)**:
For $W = a b^T$ with $a, b > \mathbf{0}$, $\gamma = \bar{\gamma}\mathbf{1}$ ($\bar{\gamma} > 0$),
and $\delta > \mathbf{0}$, if $R_0 = (a^T b) / \bar{\gamma} > 1$, then there is a unique endemic
equilibrium $p^* \in \mathcal{X}$, which is Lyapunov and locally exponentially stable on
$\mathcal{X}$ with exact region of attraction $\mathcal{X} \setminus \{y = \mathbf{0}\}$. -/
theorem theo_stability_end_rank1_of_gt_one [Nonempty V] {a b δ : V → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hδ : ∀ i, 0 < δ i) {γBar : ℝ} (hγ : 0 < γBar)
    (hR₀ : 1 < (∑ i, a i * b i) / γBar) :
    ∃! pStar : SIRSState V,
      IsEndemicEquilibrium (rankOneMatrix a b) (fun _ ↦ γBar) δ pStar ∧
      ODE.IsLyapunovStableOn (sirsVectorField (rankOneMatrix a b) (fun _ ↦ γBar) δ)
        (sirsStateSpace V) pStar ∧
      (∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V →
        IsSIRSSolution (rankOneMatrix a b) (fun _ ↦ γBar) δ p →
        (Tendsto p atTop (𝓝 pStar) ↔ (p 0).2.1 ≠ 0)) := by
  classical
  have hIrr := isIrreducible_rankOneMatrix ha hb
  have hR₀' : 1 < basicReproductionNumber (rankOneMatrix a b) (fun _ ↦ γBar) := by
    rwa [basicReproductionNumber_rankOneMatrix ha hb hγ]
  obtain ⟨pStar, hpSpec, hpUniq⟩ :=
    corollario_sirs_equilibrium_gt_one hIrr (fun _ ↦ hγ) hδ hR₀'
  obtain ⟨hLyap, _, hROA⟩ := theo_stability_end_rank1 ha hb hδ hγ hpSpec.1
  refine ⟨pStar, ⟨hpSpec.1, hLyap, hROA⟩, ?_⟩
  rintro q ⟨hqEnd, _, _⟩
  rcases (hpSpec.2.2.2.2.2 q).mp (isEndemicEquilibrium_iff.mp hqEnd).1 with hdfe | hq
  · exact False.elim ((isEndemicEquilibrium_iff.mp hqEnd).2
      ((congrArg (fun r : SIRSState V ↦ r.2.1) hdfe).trans (diseaseFreeEquilibrium_snd_fst V)))
  · exact hq

/-! ### 5. Section V 5-Population Benchmark Network -/

/-- The 5-population loss-of-immunity rate profile $\delta = (0.3, 0.4, 0.2, 0.1, 0.6)$ of
Section V (`\label{sec:simulations}`, p. 4, line 640). -/
def simDelta : Fin 5 → ℝ := ![3 / 10, 4 / 10, 2 / 10, 1 / 10, 6 / 10]

/-- The 5-population recovery-normalized interaction matrix $[\gamma]^{-1} W$ of Section V
(`\label{sec:simulations}`, p. 4, lines 644–650), matching the exact decimal entries printed in
the paper. -/
def simScaledW : Matrix (Fin 5) (Fin 5) ℝ :=
  !![3, 6, 4, 1, 8;
     1 / 10, 4 / 10, 1, 0, 5 / 10;
     2, 14 / 10, 28 / 10, 2, 14 / 10;
     6 / 10, 0, 0, 12 / 10, 4 / 10;
     28571 / 10000, 0, 0, 7143 / 10000, 12857 / 10000]

theorem simDelta_pos (i : Fin 5) : 0 < simDelta i := by fin_cases i <;> norm_num [simDelta]

theorem simScaledW_nonneg (i j : Fin 5) : 0 ≤ simScaledW i j := by
  fin_cases i <;> fin_cases j <;> norm_num [simScaledW]

private theorem simScaledW_col_zero_pos (i : Fin 5) : 0 < simScaledW i 0 := by
  fin_cases i <;> norm_num [simScaledW]

private theorem simScaledW_row_zero_pos (j : Fin 5) : 0 < simScaledW 0 j := by
  fin_cases j <;> norm_num [simScaledW]

/-- The Section V 5-population recovery-normalized interaction matrix $[\gamma]^{-1} W$ is
irreducible. -/
theorem isIrreducible_simScaledW : simScaledW.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos simScaledW_nonneg]
  intro i j; refine ⟨2, by decide, ?_⟩; rw [sq, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos (simScaledW_col_zero_pos i) (simScaledW_row_zero_pos j))
    (Finset.single_le_sum (fun l _ ↦ mul_nonneg (simScaledW_nonneg i l) (simScaledW_nonneg l j))
      (Finset.mem_univ 0))

/-- Every row sum of the Section V matrix `simScaledW` is at least $2$. -/
theorem two_le_rowSum_simScaledW (i : Fin 5) : (2 : ℝ) ≤ ∑ j : Fin 5, simScaledW i j := by
  fin_cases i <;> norm_num [simScaledW, Fin.sum_univ_five]

/-- The Perron root (basic reproduction number $R_0$) of the Section V 5-population network
satisfies $R_0 \ge 2 > 1$. -/
theorem one_lt_perronRoot_simScaledW : 1 < simScaledW.perronRoot := by
  linarith [Matrix.le_perronRoot_of_le_rowSum simScaledW_nonneg (by norm_num)
    two_le_rowSum_simScaledW]

/-- With unit recovery rate normalization $\gamma = \mathbf{1}$, the basic reproduction number of
the Section V 5-population network satisfies $R_0 > 1$. -/
theorem one_lt_basicReproductionNumber_simScaledW :
    1 < basicReproductionNumber simScaledW (fun _ ↦ 1) := by
  have hscaled : scaledInteractionMatrix simScaledW (fun _ ↦ 1) = simScaledW := by
    ext i j; simp [scaledInteractionMatrix_apply]
  rw [basicReproductionNumber_def, hscaled]; exact one_lt_perronRoot_simScaledW

/-- **Intended-domain non-vacuity witness on the Section V 5-population network**:
With interaction matrix `simScaledW`, unit recovery rates $\gamma = \mathbf{1}$, and
loss-of-immunity rates `simDelta`, the network SIRS model admits a unique endemic equilibrium
$p^*$ with $0 < x^*_i, y^*_i, z^*_i < 1$, positive spectral margin $\eta > 0$, invertible Schur
complement $S(\lambda)$ on $\{\mathrm{Re}(\lambda) > -\eta\}$, and Hurwitz-stable Jacobian. -/
theorem exists_endemicEquilibrium_simScaledW :
    ∃! pStar : SIRSState (Fin 5),
      IsEndemicEquilibrium simScaledW (fun _ ↦ 1) simDelta pStar ∧
      (∀ i, 0 < pStar.1 i ∧ 0 < pStar.2.1 i ∧ 0 < pStar.2.2 i) ∧
      0 < endemicEta simScaledW simDelta pStar.2.1 ∧
      (endemicJacobianMatrix simScaledW (fun _ ↦ 1) simDelta pStar.1 pStar.2.1).IsHurwitzStable :=
  by
  have hγ : ∀ i : Fin 5, 0 < (1 : Fin 5 → ℝ) i := fun _ ↦ zero_lt_one
  obtain ⟨pStar, ⟨hpEnd, hpPos, _, _, _, _⟩, hpUniq⟩ :=
    corollario_sirs_equilibrium_gt_one isIrreducible_simScaledW hγ simDelta_pos
      one_lt_basicReproductionNumber_simScaledW
  refine ⟨pStar, ⟨hpEnd, hpPos, hpEnd.endemicEta_pos isIrreducible_simScaledW simDelta_pos,
    isHurwitzStable_endemicJacobianMatrix isIrreducible_simScaledW hγ simDelta_pos hpEnd⟩, ?_⟩
  rintro p ⟨hpEnd', hpPos', _, _⟩
  obtain ⟨hpEnd'_eq, hpEnd'_ne⟩ := isEndemicEquilibrium_iff.mp hpEnd'
  exact hpUniq p ⟨hpEnd', hpPos', by
    obtain ⟨q, ⟨_, _, hbox, hfix, heq, hall⟩, _⟩ :=
      corollario_sirs_equilibrium_gt_one isIrreducible_simScaledW hγ simDelta_pos
        one_lt_basicReproductionNumber_simScaledW
    have hp_eq_q : p = q := by
      rcases (hall p).mp hpEnd'_eq with hdfe | hq
      · exact False.elim (hpEnd'_ne
          ((congrArg (fun r : SIRSState (Fin 5) ↦ r.2.1) hdfe).trans
            (diseaseFreeEquilibrium_snd_fst (Fin 5))))
      · exact hq
    subst hp_eq_q; exact ⟨hbox, hfix, heq, hall⟩⟩

end

end Papers.arxiv_2604_21065
