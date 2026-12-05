module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25145.AnalyticFoundations

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous

/-!
# Ordinary Inner-Product Gromov–Wasserstein Envelope and Kantorovich Duality

This module formalizes Section 2.1 of `arXiv:2608.25145` (*Barycentric Weak Inner-Product
Gromov–Wasserstein* by Youssef Mroueh), establishing the moment-norm expansion of the ordinary
inner-product Gromov–Wasserstein discrepancy, existence of an optimal coupling, the bilinear optimal
transport envelope over $\mathcal{A}_2(\mu, \nu)$, and its two-potential and one-potential
Kantorovich dual representations, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».igwCouplingObj_eq_moment_norms`: moment-norm expansion
  $J_{\mathrm{IGW}}(\pi) = \lVert S_\mu \rVert_F^2 + \lVert S_\nu \rVert_F^2 -
  2 \lVert M_\pi \rVert_F^2$.
- `Papers.«arxiv-2608.25145».abs_bilinearOTCost_le`,
  `Papers.«arxiv-2608.25145».integrable_bilinearOTCost`,
  `Papers.«arxiv-2608.25145».integral_bilinearOTCost_eq`: quadratic marginal bound, coupling
  integrability, and cross-moment identity $\int c_A \, d\pi = -4 \langle A, M_\pi \rangle_F$.
- `Papers.«arxiv-2608.25145».igw_exists_minimizer`,
  `Papers.«arxiv-2608.25145».ordinary_igw_envelope`: coupling minimizer existence and the bilinear
  OT envelope (`\label{thm:ordinary-igw-envelope}`, `\label{eq:ordinary-igw-envelope}`).
- `Papers.«arxiv-2608.25145».kantorovichPotentials`,
  `Papers.«arxiv-2608.25145».bilinearOT_kantorovich_dual`,
  `Papers.«arxiv-2608.25145».bilinearQTransform`,
  `Papers.«arxiv-2608.25145».onePotentialClass`,
  `Papers.«arxiv-2608.25145».bilinearOT_one_potential_dual`: two-potential and one-potential
  Kantorovich duals (`\label{eq:ordinary-igw-kantorovich-dual}`, `\label{eq:ordinary-igw-Q-dual}`).

## Source correspondence

- `main.tex`: Section 2.1 (`\label{thm:ordinary-igw-envelope}`,
  lines 706–834).
- `proofs_appendix_v_4.tex`: Appendix A.2 (`\label{proof:2.1}`,
  lines 76–175).

-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped BoundedContinuousFunction

/-! ### Shared helpers for Section 2.1 -/

private lemma sq_integral_mul_le_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * ∫ x, (g x) ^ 2 ∂μ := by
  set A := ∫ x, (f x) ^ 2 ∂μ; set B := ∫ x, f x * g x ∂μ; set C := ∫ x, (g x) ^ 2 ∂μ
  have hq : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun x ↦ (f x - t * g x) ^ 2) =
        fun x ↦ (f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2 := by ext x; ring
    have h1 : Integrable (fun x ↦ f x ^ 2 - 2 * t * (f x * g x)) μ :=
      hf2.sub (hfg.const_mul (2 * t))
    have h2 : Integrable (fun x ↦ t ^ 2 * g x ^ 2) μ := hg2.const_mul (t ^ 2)
    have hadd : ∫ x, ((f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2) ∂μ =
        (∫ x, (f x ^ 2 - 2 * t * (f x * g x)) ∂μ) + ∫ x, t ^ 2 * g x ^ 2 ∂μ := integral_add h1 h2
    have hsub : ∫ x, (f x ^ 2 - 2 * t * (f x * g x)) ∂μ =
        (∫ x, f x ^ 2 ∂μ) - ∫ x, 2 * t * (f x * g x) ∂μ :=
      integral_sub hf2 (hfg.const_mul (2 * t))
    rw [hrew, hadd, hsub, integral_const_mul, integral_const_mul] at h0; linarith
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · rw [← hC0, mul_zero]; by_contra hBp
    have hBne : B ≠ 0 := fun h0 ↦ hBp (by simp [h0])
    have ht := hq ((A + 1) / (2 * B))
    have hc : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne]
    rw [← hC0, mul_zero, add_zero, hc] at ht; linarith
  · have ht := mul_nonneg hC_pos.le (hq (B / C))
    have hc : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC_pos.ne']; ring
    linarith

private lemma memLp_fst_snd_of_coupling {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    MemLp (Prod.fst : Eucl dx × Eucl dy → Eucl dx) 2 π ∧
      MemLp (Prod.snd : Eucl dx × Eucl dy → Eucl dy) 2 π :=
  ⟨(hπ.measurePreserving_fst.map_eq.symm ▸ hμ).comp_of_map measurable_fst.aemeasurable,
   (hπ.measurePreserving_snd.map_eq.symm ▸ hν).comp_of_map measurable_snd.aemeasurable⟩

private lemma upperSemicontinuous_sInf_range_of_continuous {X Y : Type*} [TopologicalSpace X]
    [Nonempty Y] {F : X → Y → ℝ} (hF : ∀ y, Continuous (fun x ↦ F x y))
    (hbdd : ∀ x, BddBelow (Set.range fun y ↦ F x y)) :
    UpperSemicontinuous (fun x ↦ sInf (Set.range fun y ↦ F x y)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  have heq : { x : X | sInf (Set.range fun y ↦ F x y) < r } = ⋃ y : Y, { x : X | F x y < r } := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hlt ↦ let ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ (csInf_le (hbdd x) ⟨y, rfl⟩).trans_lt hy⟩
  change IsOpen { x : X | sInf (Set.range fun y ↦ F x y) < r }
  rw [heq]; exact isOpen_iUnion fun y ↦ isOpen_lt (hF y) continuous_const

/-! ### Section 2.1: Ordinary IGW OT Envelope and Kantorovich Duals -/

private lemma integrable_and_integral_prod_sum_sq {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {π : Measure α} [SFinite π] {a : ι → α → ℝ} (ha : ∀ k, Integrable (a k) π) :
    Integrable (fun q : α × α ↦ ∑ k : ι, a k q.1 * a k q.2) (π.prod π) ∧
      (∫ q, (∑ k : ι, a k q.1 * a k q.2) ∂(π.prod π)) = ∑ k : ι, (∫ p, a k p ∂π) ^ 2 := by
  have hterm : ∀ k : ι, Integrable (fun q : α × α ↦ a k q.1 * a k q.2) (π.prod π) :=
    fun k ↦ (ha k).mul_prod (ha k)
  refine ⟨integrable_finsetSum _ fun k _ ↦ hterm k, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ hterm k]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_prod_mul, sq]

/-- Moment-norm expansion of the ordinary IGW coupling objective:
for any coupling $\pi \in \Pi(\mu, \nu)$ of $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$,
$J_{\mathrm{IGW}}(\pi) = \lVert S_\mu \rVert_F^2 + \lVert S_\nu \rVert_F^2 -
2 \lVert M_\pi \rVert_F^2$. -/
theorem igwCouplingObj_eq_moment_norms {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {π : Measure (Eucl dx × Eucl dy)} (hπ : TauCeti.IsCoupling π μ ν) :
    igwCouplingObj π =
      ‖secondMomentMatrix μ‖ ^ 2 + ‖secondMomentMatrix ν‖ ^ 2 -
        2 * ‖couplingCrossMoment π‖ ^ 2 := by
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := memLp_fst_snd_of_coupling hμ hν hπ
  obtain ⟨hiX, hvalX⟩ := integrable_and_integral_prod_sum_sq (π := π)
    (a := fun k : Fin dx × Fin dx ↦ fun p ↦ p.1 k.1 * p.1 k.2)
    (fun k ↦ integrable_coord_mul_of_memLp_two h1 h1 k.1 k.2)
  obtain ⟨hiY, hvalY⟩ := integrable_and_integral_prod_sum_sq (π := π)
    (a := fun k : Fin dy × Fin dy ↦ fun p ↦ p.2 k.1 * p.2 k.2)
    (fun k ↦ integrable_coord_mul_of_memLp_two h2 h2 k.1 k.2)
  obtain ⟨hiXY, hvalXY⟩ := integrable_and_integral_prod_sum_sq (π := π)
    (a := fun k : Fin dx × Fin dy ↦ fun p ↦ p.1 k.1 * p.2 k.2)
    (fun k ↦ integrable_coord_mul_of_memLp_two h1 h2 k.1 k.2)
  have hinner_mul : ∀ {m n : ℕ} (a b : Eucl m) (c d : Eucl n),
      ⟪a, b⟫ * ⟪c, d⟫ = ∑ k : Fin m × Fin n, (a k.1 * c k.2) * (b k.1 * d k.2) := by
    intro m n a b c d
    rw [eucl_inner_eq_sum, eucl_inner_eq_sum, Finset.sum_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  let fX := fun q : (Eucl dx × Eucl dy) × (Eucl dx × Eucl dy) ↦
    ∑ k : Fin dx × Fin dx, (q.1.1 k.1 * q.1.1 k.2) * (q.2.1 k.1 * q.2.1 k.2)
  let fY := fun q : (Eucl dx × Eucl dy) × (Eucl dx × Eucl dy) ↦
    ∑ k : Fin dy × Fin dy, (q.1.2 k.1 * q.1.2 k.2) * (q.2.2 k.1 * q.2.2 k.2)
  let fXY := fun q : (Eucl dx × Eucl dy) × (Eucl dx × Eucl dy) ↦
    ∑ k : Fin dx × Fin dy, (q.1.1 k.1 * q.1.2 k.2) * (q.2.1 k.1 * q.2.2 k.2)
  have hpt : (fun q : (Eucl dx × Eucl dy) × (Eucl dx × Eucl dy) ↦
      (⟪q.1.1, q.2.1⟫ - ⟪q.1.2, q.2.2⟫) ^ 2) = fun q ↦ (fX q + fY q) - 2 * fXY q := by
    ext q
    have hX := hinner_mul q.1.1 q.2.1 q.1.1 q.2.1
    have hY := hinner_mul q.1.2 q.2.2 q.1.2 q.2.2
    have hXY := hinner_mul q.1.1 q.2.1 q.1.2 q.2.2
    dsimp only [fX, fY, fXY]; rw [← hX, ← hY, ← hXY]; ring
  rw [igwCouplingObj_def, hpt]
  have hsub : ∫ q, ((fX q + fY q) - 2 * fXY q) ∂(π.prod π) =
      (∫ q, (fX q + fY q) ∂(π.prod π)) - ∫ q, 2 * fXY q ∂(π.prod π) :=
    integral_sub (hiX.fun_add hiY) (hiXY.const_mul 2)
  rw [hsub, integral_add hiX hiY, integral_const_mul, hvalX, hvalY, hvalXY,
    frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hmX : ∀ r s : Fin dx, (∫ p, p.1 r * p.1 s ∂π) = secondMomentMatrix μ r s := fun r s ↦ by
    rw [secondMomentMatrix_apply]
    exact hπ.integral_comp_fst (f := fun x : Eucl dx ↦ x r * x s) (by fun_prop)
  have hmY : ∀ r s : Fin dy, (∫ p, p.2 r * p.2 s ∂π) = secondMomentMatrix ν r s := fun r s ↦ by
    rw [secondMomentMatrix_apply]
    exact hπ.integral_comp_snd (f := fun y : Eucl dy ↦ y r * y s) (by fun_prop)
  simp only [hmX, hmY, couplingCrossMoment_apply]

private lemma bilinearOTCost_eq_sum {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (x : Eucl dx) (y : Eucl dy) :
    bilinearOTCost A x y = -4 * ∑ i : Fin dx, ∑ j : Fin dy, A i j * (x i * y j) := by
  rw [bilinearOTCost_apply, eucl_inner_eq_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic marginal growth bound $|c_A(x, y)| \le 2 \lVert A \rVert_F (\lVert x \rVert^2 +
\lVert y \rVert^2)$ for the bilinear OT cost. -/
theorem abs_bilinearOTCost_le {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (x : Eucl dx) (y : Eucl dy) :
    |bilinearOTCost A x y| ≤ 2 * ‖A‖ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hinner : ⟪y, Aᵀ.toEuclideanLin x⟫ = ⟪A, vecOuter x y⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, eucl_inner_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      vecOuter_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have houter : ‖vecOuter x y‖ = ‖x‖ * ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
    congr 1; rw [frobenius_norm_sq_eq_sum_sq, mul_pow, eucl_norm_sq_eq_sum, eucl_norm_sq_eq_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [vecOuter_apply, mul_pow]
  rw [bilinearOTCost_apply, hinner, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
  have hcs : |⟪A, vecOuter x y⟫| ≤ ‖A‖ * (‖x‖ * ‖y‖) := by
    rw [← houter]; exact abs_real_inner_le_norm A (vecOuter x y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg A]

/-- Integrability of `bilinearOTCost A` under any coupling $\pi \in \Pi(\mu, \nu)$ of
square-integrable marginals. -/
theorem integrable_bilinearOTCost {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {π : Measure (Eucl dx × Eucl dy)} (hπ : TauCeti.IsCoupling π μ ν)
    (A : Matrix (Fin dx) (Fin dy) ℝ) :
    Integrable (fun q : Eucl dx × Eucl dy ↦ bilinearOTCost A q.1 q.2) π := by
  obtain ⟨h1, h2⟩ := memLp_fst_snd_of_coupling hμ hν hπ
  have hrew : (fun q : Eucl dx × Eucl dy ↦ bilinearOTCost A q.1 q.2) =
      fun q ↦ -4 * ∑ i : Fin dx, ∑ j : Fin dy, A i j * (q.1 i * q.2 j) :=
    funext fun q ↦ bilinearOTCost_eq_sum A q.1 q.2
  rw [hrew]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul_of_memLp_two h1 h2 i j).const_mul (A i j)).const_mul (-4)

/-- Cross-moment identity $\int c_A(x, y) \, d\pi(x, y) = -4 \langle A, M_\pi \rangle_F$ for any
coupling $\pi \in \Pi(\mu, \nu)$. -/
theorem integral_bilinearOTCost_eq {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {π : Measure (Eucl dx × Eucl dy)} (hπ : TauCeti.IsCoupling π μ ν)
    (A : Matrix (Fin dx) (Fin dy) ℝ) :
    ∫ q, bilinearOTCost A q.1 q.2 ∂π = -4 * ⟪A, couplingCrossMoment π⟫ := by
  obtain ⟨h1, h2⟩ := memLp_fst_snd_of_coupling hμ hν hπ
  have hint : ∀ i : Fin dx, ∀ j : Fin dy, Integrable (fun q ↦ A i j * (q.1 i * q.2 j)) π :=
    fun i j ↦ (integrable_coord_mul_of_memLp_two h1 h2 i j).const_mul (A i j)
  have hrew : (∫ q, bilinearOTCost A q.1 q.2 ∂π) =
      ∫ q, -4 * ∑ i : Fin dx, ∑ j : Fin dy, A i j * (q.1 i * q.2 j) ∂π :=
    integral_congr_ae (Eventually.of_forall fun q ↦ bilinearOTCost_eq_sum A q.1 q.2)
  rw [hrew, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j,
    Matrix.frobenius_real_inner_eq_sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, couplingCrossMoment_apply]

private def realClamp (r t : ℝ) : ℝ := max (-r) (min r t)

private lemma abs_realClamp_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : |realClamp r t| ≤ r := by
  rw [realClamp, abs_le]; exact ⟨le_max_left (-r) _, max_le (by linarith) (min_le_left r t)⟩

private lemma abs_realClamp_le_abs {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : |realClamp r t| ≤ |t| := by
  rw [realClamp]
  rcases le_total t (-r) with ht | ht
  · rw [min_eq_right (by linarith), max_eq_left ht, abs_neg, abs_of_nonneg hr,
      abs_of_nonpos (by linarith)]; linarith
  · rcases le_total r t with ht' | ht'
    · rw [min_eq_left ht', max_eq_right (by linarith), abs_of_nonneg hr,
        abs_of_nonneg (by linarith)]; exact ht'
    · rw [min_eq_right ht', max_eq_right ht]

private lemma tendsto_norm_sq_tail {d : ℕ} {ρ : Measure (Eucl d)}
    (hρ : MemLp (id : Eucl d → Eucl d) 2 ρ) :
    Tendsto (fun n : ℕ ↦
      ∫ z, Set.indicator { u : Eucl d | (n : ℝ) + 1 < ‖u‖ } (fun u ↦ ‖u‖ ^ 2) z ∂ρ)
      atTop (𝓝 0) := by
  have hdom : Integrable (fun z : Eucl d ↦ ‖z‖ ^ 2) ρ := hρ.integrable_norm_pow two_ne_zero
  have h := tendsto_integral_of_dominated_convergence (fun z : Eucl d ↦ ‖z‖ ^ 2)
    (fun n ↦ (hdom.indicator
      (isOpen_lt continuous_const continuous_norm).measurableSet).aestronglyMeasurable)
    hdom
    (fun n ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; by_cases hz : (n : ℝ) + 1 < ‖z‖
      · rw [Set.indicator_of_mem hz, abs_of_nonneg (sq_nonneg ‖z‖)]
      · rw [Set.indicator_of_notMem hz, abs_zero]; exact sq_nonneg ‖z‖)
    (Eventually.of_forall fun z ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hle : ¬ ((n : ℝ) + 1 < ‖z‖) := by linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      exact (Set.indicator_of_notMem hle _).symm)
  simpa using h

private lemma continuousOn_couplingCrossMoment_entry {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    (i : Fin dx) (j : Fin dy) :
    ContinuousOn (fun π : ProbabilityMeasure (Eucl dx × Eucl dy) ↦
      couplingCrossMoment π.toMeasure i j)
      { π : ProbabilityMeasure (Eucl dx × Eucl dy) | TauCeti.IsCoupling π.toMeasure μ ν } := by
  set C : Set (ProbabilityMeasure (Eucl dx × Eucl dy)) :=
    { π | TauCeti.IsCoupling π.toMeasure μ ν }
  let gn : ℕ → (Eucl dx × Eucl dy) →ᵇ ℝ := fun n ↦
    let r : ℝ := (n : ℝ) + 1
    { toFun := fun q ↦ realClamp r (q.1 i) * realClamp r (q.2 j)
      continuous_toFun := by unfold realClamp; fun_prop
      map_bounded' := ⟨2 * r ^ 2, fun p q ↦ by
        have hr : 0 ≤ r := by positivity
        have hbd : ∀ z : Eucl dx × Eucl dy, |realClamp r (z.1 i) * realClamp r (z.2 j)| ≤ r ^ 2 :=
          fun z ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (abs_realClamp_le hr _) (abs_realClamp_le hr _) (abs_nonneg _) hr
        rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbd p, hbd q])⟩ }
  let tailX : ℕ → Eucl dx → ℝ := fun n x ↦
    Set.indicator { u : Eucl dx | (n : ℝ) + 1 < ‖u‖ } (fun u ↦ ‖u‖ ^ 2) x
  let tailY : ℕ → Eucl dy → ℝ := fun n y ↦
    Set.indicator { v : Eucl dy | (n : ℝ) + 1 < ‖v‖ } (fun v ↦ ‖v‖ ^ 2) y
  let err : ℕ → ℝ := fun n ↦
    2 * Real.sqrt ((∫ x, tailX n x ∂μ) * secondMoment ν) +
      2 * Real.sqrt (secondMoment μ * ∫ y, tailY n y ∂ν)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hX0 : Tendsto (fun n ↦ (∫ x, tailX n x ∂μ) * secondMoment ν) atTop (𝓝 0) := by
      simpa using (tendsto_norm_sq_tail hμ).mul_const (secondMoment ν)
    have hY0 : Tendsto (fun n ↦ secondMoment μ * ∫ y, tailY n y ∂ν) atTop (𝓝 0) := by
      simpa using (tendsto_norm_sq_tail hν).const_mul (secondMoment μ)
    have h1 : Tendsto (fun n ↦ 2 * Real.sqrt ((∫ x, tailX n x ∂μ) * secondMoment ν))
        atTop (𝓝 0) := by simpa using ((Real.continuous_sqrt.tendsto 0).comp hX0).const_mul 2
    have h2 : Tendsto (fun n ↦ 2 * Real.sqrt (secondMoment μ * ∫ y, tailY n y ∂ν))
        atTop (𝓝 0) := by simpa using ((Real.continuous_sqrt.tendsto 0).comp hY0).const_mul 2
    simpa [err] using h1.add h2
  have happrox : ∀ (n : ℕ) (π : ProbabilityMeasure (Eucl dx × Eucl dy)), π ∈ C →
      |couplingCrossMoment π.toMeasure i j - ∫ q, gn n q ∂π.toMeasure| ≤ err n := by
    intro n π hπC
    let r : ℝ := (n : ℝ) + 1; have hr : 0 ≤ r := by positivity
    let _ : IsProbabilityMeasure π.toMeasure := π.prop
    obtain ⟨h1, h2⟩ := memLp_fst_snd_of_coupling hμ hν hπC
    have hf1 : Integrable (fun q : Eucl dx × Eucl dy ↦ q.1 i * q.2 j) π.toMeasure :=
      integrable_coord_mul_of_memLp_two h1 h2 i j
    have hf2 : Integrable (gn n) π.toMeasure := (gn n).integrable π.toMeasure
    have hmsX : MeasurableSet (Prod.fst ⁻¹' { u : Eucl dx | r < ‖u‖ } : Set (Eucl dx × Eucl dy)) :=
      measurable_fst (isOpen_lt continuous_const continuous_norm).measurableSet
    have hmsY : MeasurableSet (Prod.snd ⁻¹' { v : Eucl dy | r < ‖v‖ } : Set (Eucl dx × Eucl dy)) :=
      measurable_snd (isOpen_lt continuous_const continuous_norm).measurableSet
    let indX : Eucl dx × Eucl dy → ℝ :=
      Set.indicator (Prod.fst ⁻¹' { u : Eucl dx | r < ‖u‖ }) (fun q ↦ ‖q.1‖)
    let indY : Eucl dx × Eucl dy → ℝ :=
      Set.indicator (Prod.snd ⁻¹' { v : Eucl dy | r < ‖v‖ }) (fun q ↦ ‖q.2‖)
    have hmX : MemLp indX 2 π.toMeasure := MemLp.indicator hmsX.nullMeasurableSet h1.norm
    have hmY : MemLp indY 2 π.toMeasure := MemLp.indicator hmsY.nullMeasurableSet h2.norm
    have hd1 : Integrable (fun q ↦ indX q * ‖q.2‖) π.toMeasure := hmX.integrable_mul h2.norm
    have hd2 : Integrable (fun q ↦ ‖q.1‖ * indY q) π.toMeasure := h1.norm.integrable_mul hmY
    rw [couplingCrossMoment_apply, ← integral_sub hf1 hf2]
    have hpt : ∀ q : Eucl dx × Eucl dy,
        |q.1 i * q.2 j - gn n q| ≤ 2 * (indX q * ‖q.2‖) + 2 * (‖q.1‖ * indY q) := fun q ↦ by
      have hc1 : |q.1 i| ≤ ‖q.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q.1 i
      have hc2 : |q.2 j| ≤ ‖q.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q.2 j
      have hraw : |q.1 i * q.2 j - gn n q| ≤ 2 * (‖q.1‖ * ‖q.2‖) := by
        have ha : |q.1 i * q.2 j| ≤ ‖q.1‖ * ‖q.2‖ := by
          rw [abs_mul]; exact mul_le_mul hc1 hc2 (abs_nonneg _) (norm_nonneg _)
        have hb : |gn n q| ≤ ‖q.1‖ * ‖q.2‖ := by
          change |realClamp r (q.1 i) * realClamp r (q.2 j)| ≤ _
          rw [abs_mul]; exact mul_le_mul ((abs_realClamp_le_abs hr _).trans hc1)
            ((abs_realClamp_le_abs hr _).trans hc2) (abs_nonneg _) (norm_nonneg _)
        exact (abs_sub _ _).trans (by linarith)
      have hnn1 : 0 ≤ indX q * ‖q.2‖ :=
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _) (norm_nonneg _)
      have hnn2 : 0 ≤ ‖q.1‖ * indY q :=
        mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      by_cases hx : r < ‖q.1‖
      · have heq : indX q = ‖q.1‖ := Set.indicator_of_mem hx _
        rw [heq]; linarith
      · by_cases hy : r < ‖q.2‖
        · have heq : indY q = ‖q.2‖ := Set.indicator_of_mem hy _
          rw [heq]; linarith
        · push Not at hx hy
          have h0 : q.1 i * q.2 j - gn n q = 0 := by
            change q.1 i * q.2 j - realClamp r (q.1 i) * realClamp r (q.2 j) = 0
            rw [realClamp, min_eq_right (abs_le.mp (hc1.trans hx)).2,
              max_eq_right (abs_le.mp (hc1.trans hx)).1,
              realClamp, min_eq_right (abs_le.mp (hc2.trans hy)).2,
              max_eq_right (abs_le.mp (hc2.trans hy)).1, sub_self]
          rw [h0, abs_zero]; linarith
    have hint_le : |∫ q, (q.1 i * q.2 j - gn n q) ∂π.toMeasure| ≤
        2 * (∫ q, indX q * ‖q.2‖ ∂π.toMeasure) + 2 * ∫ q, ‖q.1‖ * indY q ∂π.toMeasure := by
      calc |∫ q, (q.1 i * q.2 j - gn n q) ∂π.toMeasure|
          ≤ ∫ q, |q.1 i * q.2 j - gn n q| ∂π.toMeasure := abs_integral_le_integral_abs
        _ ≤ ∫ q, (2 * (indX q * ‖q.2‖) + 2 * (‖q.1‖ * indY q)) ∂π.toMeasure :=
            integral_mono (hf1.sub hf2).abs ((hd1.const_mul 2).fun_add (hd2.const_mul 2)) hpt
        _ = _ := by
            rw [integral_add (hd1.const_mul 2) (hd2.const_mul 2), integral_const_mul,
              integral_const_mul]
    have htailX_aem : AEStronglyMeasurable (tailX n) μ :=
      ((continuous_norm.pow 2).stronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_norm).measurableSet).aestronglyMeasurable
    have htailY_aem : AEStronglyMeasurable (tailY n) ν :=
      ((continuous_norm.pow 2).stronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_norm).measurableSet).aestronglyMeasurable
    have hcs1 : ∫ q, indX q * ‖q.2‖ ∂π.toMeasure ≤
        Real.sqrt ((∫ x, tailX n x ∂μ) * secondMoment ν) := by
      rw [← Real.sqrt_sq (integral_nonneg fun q ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _) (norm_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      have hsq := sq_integral_mul_le_local hmX.integrable_sq h2.norm.integrable_sq hd1
      have hsqX : (fun q ↦ (indX q) ^ 2) = fun q ↦ tailX n q.1 := by
        ext q; simp only [indX, tailX, r]; by_cases h : (n : ℝ) + 1 < ‖q.1‖
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_pow two_ne_zero]
      have hint1 : (∫ q, (indX q) ^ 2 ∂π.toMeasure) = ∫ x, tailX n x ∂μ := by
        rw [hsqX]; exact hπC.integral_comp_fst htailX_aem
      have hint2 : (∫ q, ‖q.2‖ ^ 2 ∂π.toMeasure) = secondMoment ν :=
        (hπC.integral_comp_snd (f := fun y : Eucl dy ↦ ‖y‖ ^ 2) (by fun_prop)).trans
          (secondMoment_def ν).symm
      rwa [hint1, hint2] at hsq
    have hcs2 : ∫ q, ‖q.1‖ * indY q ∂π.toMeasure ≤
        Real.sqrt (secondMoment μ * ∫ y, tailY n y ∂ν) := by
      rw [← Real.sqrt_sq (integral_nonneg fun q ↦
        mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))]
      refine Real.sqrt_le_sqrt ?_
      have hsq := sq_integral_mul_le_local h1.norm.integrable_sq hmY.integrable_sq hd2
      have hsqY : (fun q ↦ (indY q) ^ 2) = fun q ↦ tailY n q.2 := by
        ext q; simp only [indY, tailY, r]; by_cases h : (n : ℝ) + 1 < ‖q.2‖
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_pow two_ne_zero]
      have hint1 : (∫ q, ‖q.1‖ ^ 2 ∂π.toMeasure) = secondMoment μ :=
        (hπC.integral_comp_fst (f := fun x : Eucl dx ↦ ‖x‖ ^ 2) (by fun_prop)).trans
          (secondMoment_def μ).symm
      have hint2 : (∫ q, (indY q) ^ 2 ∂π.toMeasure) = ∫ y, tailY n y ∂ν := by
        rw [hsqY]; exact hπC.integral_comp_snd htailY_aem
      rwa [hint1, hint2] at hsq
    linarith [hint_le, hcs1, hcs2]
  intro π₀ hπ₀C
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn_ge⟩ := Metric.tendsto_atTop.mp herr_tend (ε / 3) (by positivity)
  have hn := hn_ge n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by simp only [err]; positivity)] at hn
  have hgn_tend : Tendsto (fun π : ProbabilityMeasure (Eucl dx × Eucl dy) ↦
      ∫ q, gn n q ∂π.toMeasure) (𝓝[C] π₀) (𝓝 (∫ q, gn n q ∂π₀.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (gn n)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hgn_tend (ε / 3) (by positivity), self_mem_nhdsWithin]
    with π hπ_near hπC
  rw [Real.dist_eq] at hπ_near ⊢
  have htri : |couplingCrossMoment π.toMeasure i j - couplingCrossMoment π₀.toMeasure i j| ≤
      |couplingCrossMoment π.toMeasure i j - ∫ q, gn n q ∂π.toMeasure| +
      |(∫ q, gn n q ∂π.toMeasure) - ∫ q, gn n q ∂π₀.toMeasure| +
      |couplingCrossMoment π₀.toMeasure i j - ∫ q, gn n q ∂π₀.toMeasure| := by
    calc |couplingCrossMoment π.toMeasure i j - couplingCrossMoment π₀.toMeasure i j|
        = |(couplingCrossMoment π.toMeasure i j - ∫ q, gn n q ∂π.toMeasure) +
            ((∫ q, gn n q ∂π.toMeasure) - ∫ q, gn n q ∂π₀.toMeasure) -
            (couplingCrossMoment π₀.toMeasure i j - ∫ q, gn n q ∂π₀.toMeasure)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [happrox n π hπC, happrox n π₀ hπ₀C]

/-- Existence of an optimal coupling $\pi^\star \in \Pi(\mu, \nu)$ attaining
$\mathrm{IGW}^2(\mu, \nu)$. -/
theorem igw_exists_minimizer {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    ∃ πStar : Measure (Eucl dx × Eucl dy),
      TauCeti.IsCoupling πStar μ ν ∧
      IsMinOn igwCouplingObj { π | TauCeti.IsCoupling π μ ν } πStar ∧
      igwCouplingObj πStar = igwSq μ ν := by
  set C : Set (ProbabilityMeasure (Eucl dx × Eucl dy)) :=
    { π | TauCeti.IsCoupling π.toMeasure μ ν }
  have hC_comp : IsCompact C :=
    TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩
  have hπ₀ : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  have hC_ne : C.Nonempty := ⟨⟨μ.prod ν, hπ₀.isProbabilityMeasure⟩, hπ₀⟩
  have hJ_cont : ContinuousOn (fun π : ProbabilityMeasure (Eucl dx × Eucl dy) ↦
      igwCouplingObj π.toMeasure) C := by
    have hsum : ContinuousOn (fun π : ProbabilityMeasure (Eucl dx × Eucl dy) ↦
        ∑ i : Fin dx, ∑ j : Fin dy, (couplingCrossMoment π.toMeasure i j) ^ 2) C :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (continuousOn_couplingCrossMoment_entry hμ hν i j).pow 2
    have hform : ContinuousOn (fun π : ProbabilityMeasure (Eucl dx × Eucl dy) ↦
        ‖secondMomentMatrix μ‖ ^ 2 + ‖secondMomentMatrix ν‖ ^ 2 -
          2 * ∑ i : Fin dx, ∑ j : Fin dy, (couplingCrossMoment π.toMeasure i j) ^ 2) C :=
      continuousOn_const.sub (continuousOn_const.mul hsum)
    refine hform.congr fun π hπ ↦ ?_
    dsimp only
    rw [igwCouplingObj_eq_moment_norms hμ hν hπ,
      frobenius_norm_sq_eq_sum_sq (couplingCrossMoment π.toMeasure)]
  obtain ⟨πStar, hπStar_C, hminP⟩ := hC_comp.exists_isMinOn hC_ne hJ_cont
  have hmin : IsMinOn igwCouplingObj { π | TauCeti.IsCoupling π μ ν } πStar.toMeasure :=
    isMinOn_iff.mpr fun π hπ ↦ isMinOn_iff.mp hminP ⟨π, hπ.isProbabilityMeasure⟩ hπ
  refine ⟨πStar.toMeasure, hπStar_C, hmin, le_antisymm ?_ ?_⟩
  · rw [igwSq_def]
    refine le_csInf ⟨_, πStar.toMeasure, hπStar_C, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩; exact isMinOn_iff.mp hmin π hπ
  · rw [igwSq_def]
    refine csInf_le ⟨igwCouplingObj πStar.toMeasure, ?_⟩ ⟨πStar.toMeasure, hπStar_C, rfl⟩
    rintro _ ⟨π, hπ, rfl⟩; exact isMinOn_iff.mp hmin π hπ

/-- Ordinary IGW optimal transport envelope, outer-ball restriction to $\mathcal{A}_2(\mu, \nu)$,
and outer matrix attainment. -/
theorem ordinary_igw_envelope {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    igwSq μ ν =
        ‖secondMomentMatrix μ‖ ^ 2 + ‖secondMomentMatrix ν‖ ^ 2 +
          sInf (Set.range fun A : Matrix (Fin dx) (Fin dy) ℝ ↦
            2 * ‖A‖ ^ 2 + bilinearOT A μ ν) ∧
      sInf (Set.range fun A : Matrix (Fin dx) (Fin dy) ℝ ↦ 2 * ‖A‖ ^ 2 + bilinearOT A μ ν) =
        sInf ((fun A : Matrix (Fin dx) (Fin dy) ℝ ↦ 2 * ‖A‖ ^ 2 + bilinearOT A μ ν) ''
          outerBallA μ ν) ∧
      ∃ AStar ∈ outerBallA μ ν,
        IsMinOn (fun A : Matrix (Fin dx) (Fin dy) ℝ ↦ 2 * ‖A‖ ^ 2 + bilinearOT A μ ν)
          Set.univ AStar ∧
        2 * ‖AStar‖ ^ 2 + bilinearOT AStar μ ν =
          sInf (Set.range fun A : Matrix (Fin dx) (Fin dy) ℝ ↦
            2 * ‖A‖ ^ 2 + bilinearOT A μ ν) := by
  obtain ⟨πStar, hπStar, _, hJStar⟩ := igw_exists_minimizer hμ hν
  set AStar : Matrix (Fin dx) (Fin dy) ℝ := couplingCrossMoment πStar
  have hAStar_mem : AStar ∈ outerBallA μ ν := by
    rw [mem_outerBallA_iff]; exact frobNorm_couplingCrossMoment_le hμ hν hπStar
  have hOT_bdd : ∀ A : Matrix (Fin dx) (Fin dy) ℝ,
      BddBelow ((fun π : Measure (Eucl dx × Eucl dy) ↦ ∫ q, bilinearOTCost A q.1 q.2 ∂π) ''
        { π | TauCeti.IsCoupling π μ ν }) := fun A ↦ by
    refine ⟨-4 * ‖A‖ * Real.sqrt (secondMoment μ * secondMoment ν), ?_⟩
    rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [integral_bilinearOTCost_eq hμ hν hπ A]
    have hcs := (real_inner_le_norm A _).trans
      (mul_le_mul_of_nonneg_left (frobNorm_couplingCrossMoment_le hμ hν hπ) (norm_nonneg A))
    linarith
  have hlower : ∀ A : Matrix (Fin dx) (Fin dy) ℝ,
      igwSq μ ν ≤ ‖secondMomentMatrix μ‖ ^ 2 + ‖secondMomentMatrix ν‖ ^ 2 +
        (2 * ‖A‖ ^ 2 + bilinearOT A μ ν) := fun A ↦ by
    have hle_ot : igwSq μ ν - (‖secondMomentMatrix μ‖ ^ 2 + ‖secondMomentMatrix ν‖ ^ 2 +
        2 * ‖A‖ ^ 2) ≤ bilinearOT A μ ν := by
      rw [bilinearOT_def]; refine le_csInf ⟨_, πStar, hπStar, rfl⟩ ?_
      rintro _ ⟨π, hπ, rfl⟩; dsimp only
      have hπ_ge : igwSq μ ν ≤ igwCouplingObj π := by
        rw [igwSq_def]; refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
        rintro _ ⟨π', _, rfl⟩; rw [igwCouplingObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
      rw [igwCouplingObj_eq_moment_norms hμ hν hπ] at hπ_ge
      rw [integral_bilinearOTCost_eq hμ hν hπ A]
      have hsq := two_mul_norm_sq_sub_four_inner A (couplingCrossMoment π)
      nlinarith [sq_nonneg ‖A - couplingCrossMoment π‖]
    linarith
  have hupper : ‖secondMomentMatrix μ‖ ^ 2 + ‖secondMomentMatrix ν‖ ^ 2 +
      (2 * ‖AStar‖ ^ 2 + bilinearOT AStar μ ν) ≤ igwSq μ ν := by
    have hot_le : bilinearOT AStar μ ν ≤ -4 * ⟪AStar, AStar⟫ := by
      rw [bilinearOT_def, ← integral_bilinearOTCost_eq hμ hν hπStar AStar]
      exact csInf_le (hOT_bdd AStar) ⟨πStar, hπStar, rfl⟩
    have hfenchel := (fenchel_outerBallA hAStar_mem).2 AStar |>.mpr rfl
    have hJ_eq := igwCouplingObj_eq_moment_norms hμ hν hπStar
    linarith
  set Φ : Matrix (Fin dx) (Fin dy) ℝ → ℝ := fun A ↦ 2 * ‖A‖ ^ 2 + bilinearOT A μ ν
  have hΦ_min : ∀ A, Φ AStar ≤ Φ A := fun A ↦ by linarith [hlower A, hupper]
  have hsInf_range : sInf (Set.range Φ) = Φ AStar := le_antisymm
    (csInf_le ⟨Φ AStar, by rintro _ ⟨A, rfl⟩; exact hΦ_min A⟩ ⟨AStar, rfl⟩)
    (le_csInf ⟨Φ AStar, AStar, rfl⟩ (by rintro _ ⟨A, rfl⟩; exact hΦ_min A))
  have hsInf_ball : sInf (Φ '' outerBallA μ ν) = Φ AStar := le_antisymm
    (csInf_le ⟨Φ AStar, by rintro _ ⟨A, _, rfl⟩; exact hΦ_min A⟩ ⟨AStar, hAStar_mem, rfl⟩)
    (le_csInf ⟨Φ AStar, AStar, hAStar_mem, rfl⟩ (by rintro _ ⟨A, _, rfl⟩; exact hΦ_min A))
  refine ⟨by linarith [hsInf_range, hlower AStar, hupper], hsInf_range.trans hsInf_ball.symm,
    AStar, hAStar_mem, isMinOn_iff.mpr fun A _ ↦ hΦ_min A, hsInf_range.symm⟩

/-- Pointwise Borel Kantorovich potential pairs $\mathcal{K}_A(\mu, \nu)$ for `bilinearOTCost A`. -/
def kantorovichPotentials {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    Set ((Eucl dx → ℝ) × (Eucl dy → ℝ)) :=
  { p | Measurable p.1 ∧ Measurable p.2 ∧ Integrable p.1 μ ∧ Integrable p.2 ν ∧
      ∀ x y, p.1 x + p.2 y ≤ bilinearOTCost A x y }

/-- Membership characterization for `kantorovichPotentials`. -/
@[simp, grind =]
lemma mem_kantorovichPotentials_iff {dx dy : ℕ} {A : Matrix (Fin dx) (Fin dy) ℝ}
    {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)} {p : (Eucl dx → ℝ) × (Eucl dy → ℝ)} :
    p ∈ kantorovichPotentials A μ ν ↔
      Measurable p.1 ∧ Measurable p.2 ∧ Integrable p.1 μ ∧ Integrable p.2 ν ∧
        ∀ x y, p.1 x + p.2 y ≤ bilinearOTCost A x y := by rfl

/-- Two-potential Kantorovich duality for `bilinearOT`. -/
theorem bilinearOT_kantorovich_dual {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    bilinearOT A μ ν =
      sSup ((fun p : (Eucl dx → ℝ) × (Eucl dy → ℝ) ↦ (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν) ''
        kantorovichPotentials A μ ν) := by
  let a : Eucl dx → ℝ := fun x ↦ -2 * ‖A‖ * ‖x‖ ^ 2
  let b : Eucl dy → ℝ := fun y ↦ -2 * ‖A‖ * ‖y‖ ^ 2
  have ha_cont : Continuous a := by unfold a; fun_prop
  have hb_cont : Continuous b := by unfold b; fun_prop
  have ha_int : Integrable a μ := (hμ.integrable_norm_pow two_ne_zero).const_mul (-2 * ‖A‖)
  have hb_int : Integrable b ν := (hν.integrable_norm_pow two_ne_zero).const_mul (-2 * ‖A‖)
  have hab_le : ∀ x y, a x + b y ≤ bilinearOTCost A x y := fun x y ↦ by
    dsimp only [a, b]; linarith [neg_abs_le (bilinearOTCost A x y), abs_bilinearOTCost_le A x y]
  have hp₀_mem : (a, b) ∈ kantorovichPotentials A μ ν :=
    ⟨ha_cont.measurable, hb_cont.measurable, ha_int, hb_int, hab_le⟩
  have hweak : ∀ p ∈ kantorovichPotentials A μ ν, ∀ π : Measure (Eucl dx × Eucl dy),
      TauCeti.IsCoupling π μ ν →
      (∫ x, p.1 x ∂μ) + (∫ y, p.2 y ∂ν) ≤ ∫ q, bilinearOTCost A q.1 q.2 ∂π := by
    intro p hp π hπ; rw [mem_kantorovichPotentials_iff] at hp
    have hi1 := hπ.integrable_comp_fst hp.2.2.1; have hi2 := hπ.integrable_comp_snd hp.2.2.2.1
    calc (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν
        = ∫ q, (p.1 q.1 + p.2 q.2) ∂π := by
          rw [integral_add hi1 hi2, hπ.integral_comp_fst hp.1.aestronglyMeasurable,
            hπ.integral_comp_snd hp.2.1.aestronglyMeasurable]
      _ ≤ ∫ q, bilinearOTCost A q.1 q.2 ∂π :=
          integral_mono (hi1.fun_add hi2) (integrable_bilinearOTCost hμ hν hπ A)
            fun q ↦ hp.2.2.2.2 q.1 q.2
  have hπ_prod : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  have hdual_bdd : BddAbove
      ((fun p : (Eucl dx → ℝ) × (Eucl dy → ℝ) ↦ (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν) ''
        kantorovichPotentials A μ ν) :=
    ⟨∫ q, bilinearOTCost A q.1 q.2 ∂(μ.prod ν), by
      rintro _ ⟨p, hp, rfl⟩; exact hweak p hp (μ.prod ν) hπ_prod⟩
  refine le_antisymm ?_ ?_
  · let cres : Eucl dx × Eucl dy → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal ((bilinearOTCost A q.1 q.2 - a q.1) - b q.2)
    have hcres_cont : Continuous cres := ENNReal.continuous_ofReal.comp (by
      simp only [bilinearOTCost_apply, a, b]; fun_prop)
    have hlub := TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) hcres_cont.lowerSemicontinuous
    have hot_le_tc : ENNReal.ofReal (bilinearOT A μ ν - (∫ x, a x ∂μ) - ∫ y, b y ∂ν) ≤
        TauCeti.transportCost cres μ ν := by
      refine TauCeti.le_transportCost fun π hπ ↦ ?_
      have hi_c := integrable_bilinearOTCost hμ hν hπ A
      have hi_a := hπ.integrable_comp_fst ha_int; have hi_b := hπ.integrable_comp_snd hb_int
      have hi_ca : Integrable (fun q ↦ bilinearOTCost A q.1 q.2 - a q.1) π := hi_c.sub hi_a
      have hi_cab : Integrable (fun q ↦ (bilinearOTCost A q.1 q.2 - a q.1) - b q.2) π :=
        hi_ca.sub hi_b
      have hlint : ∫⁻ q, cres q ∂π =
          ENNReal.ofReal (∫ q, ((bilinearOTCost A q.1 q.2 - a q.1) - b q.2) ∂π) :=
        (ofReal_integral_eq_lintegral_ofReal hi_cab
          (Eventually.of_forall fun q ↦ by
            change 0 ≤ (bilinearOTCost A q.1 q.2 - a q.1) - b q.2
            linarith [hab_le q.1 q.2])).symm
      rw [hlint]; refine ENNReal.ofReal_le_ofReal ?_
      have hsub1 := integral_sub hi_ca hi_b
      have hsub2 := integral_sub hi_c hi_a
      rw [hsub1, hsub2, hπ.integral_comp_fst ha_cont.aestronglyMeasurable,
        hπ.integral_comp_snd hb_cont.aestronglyMeasurable]
      have hle : bilinearOT A μ ν ≤ ∫ q, bilinearOTCost A q.1 q.2 ∂π := by
        rw [bilinearOT_def]
        exact csInf_le ⟨(∫ x, a x ∂μ) + ∫ y, b y ∂ν, by
          rintro _ ⟨π', hπ', rfl⟩; exact hweak (a, b) hp₀_mem π' hπ'⟩ ⟨π, hπ, rfl⟩
      linarith
    set M : ℝ := sSup ((fun p : (Eucl dx → ℝ) × (Eucl dy → ℝ) ↦
      (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν) '' kantorovichPotentials A μ ν)
    have htc_le : TauCeti.transportCost cres μ ν ≤
        ENNReal.ofReal (M - (∫ x, a x ∂μ) - ∫ y, b y ∂ν) := by
      refine hlub.2 ?_; rintro _ ⟨φ₀, ψ₀, hfeas, rfl⟩
      rw [TauCeti.dualFeasible_iff_ofReal_add_le] at hfeas
      let φ : Eucl dx → ℝ := fun x ↦ φ₀ x + a x; let ψ : Eucl dy → ℝ := fun y ↦ ψ₀ y + b y
      have hmem : (φ, ψ) ∈ kantorovichPotentials A μ ν := by
        refine ⟨(φ₀.continuous.add ha_cont).measurable, (ψ₀.continuous.add hb_cont).measurable,
          (φ₀.integrable μ).fun_add ha_int, (ψ₀.integrable ν).fun_add hb_int, fun x y ↦ ?_⟩
        have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hab_le x y])).mp (hfeas x y)
        dsimp only [φ, ψ]; linarith
      have hM_ge : (∫ x, φ x ∂μ) + ∫ y, ψ y ∂ν ≤ M := le_csSup hdual_bdd ⟨(φ, ψ), hmem, rfl⟩
      rw [TauCeti.kantorovichDualValue_def]; refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add (φ₀.integrable μ) ha_int, integral_add (ψ₀.integrable ν) hb_int] at hM_ge
      linarith
    have hnn_M : 0 ≤ M - (∫ x, a x ∂μ) - ∫ y, b y ∂ν := by
      linarith [le_csSup hdual_bdd ⟨(a, b), hp₀_mem, rfl⟩]
    linarith [(ENNReal.ofReal_le_ofReal_iff hnn_M).mp (hot_le_tc.trans htc_le)]
  · refine csSup_le ⟨_, (a, b), hp₀_mem, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩; rw [bilinearOT_def]
    refine le_csInf ⟨_, μ.prod ν, hπ_prod, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩; exact hweak p hp π hπ

/-- Infimal convolution transform $Q_A u(x) = \inf_{y \in \mathbb{R}^{d_y}} \{ u(y) + c_A(x, y) \}$
for the bilinear cost $c_A$. -/
def bilinearQTransform {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (u : Eucl dy → ℝ) (x : Eucl dx) : ℝ :=
  sInf (Set.range fun y : Eucl dy ↦ u y + bilinearOTCost A x y)

/-- Definitional formula for `bilinearQTransform`. -/
lemma bilinearQTransform_def {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (u : Eucl dy → ℝ) (x : Eucl dx) :
    bilinearQTransform A u x = sInf (Set.range fun y : Eucl dy ↦ u y + bilinearOTCost A x y) := by
  rfl

/-- Admissible one-potential dual class for `bilinearOT`: Borel potentials $u \in L^1(\nu)$ with
pointwise lower-bounded infimal convolution $Q_A u \in L^1(\mu)$. -/
def onePotentialClass {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : Set (Eucl dy → ℝ) :=
  { u | Measurable u ∧ Integrable u ν ∧ Integrable (bilinearQTransform A u) μ ∧
      ∀ x, BddBelow (Set.range fun y : Eucl dy ↦ u y + bilinearOTCost A x y) }

/-- Membership characterization for `onePotentialClass`. -/
@[simp, grind =]
lemma mem_onePotentialClass_iff {dx dy : ℕ} {A : Matrix (Fin dx) (Fin dy) ℝ}
    {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)} {u : Eucl dy → ℝ} :
    u ∈ onePotentialClass A μ ν ↔
      Measurable u ∧ Integrable u ν ∧ Integrable (bilinearQTransform A u) μ ∧
        ∀ x, BddBelow (Set.range fun y : Eucl dy ↦ u y + bilinearOTCost A x y) := by rfl

/-- One-potential Kantorovich duality $\mathsf{OT}_{c_A}(\mu, \nu) = \sup_u \{ \int Q_A u \, d\mu -
\int u \, d\nu \}$. -/
theorem bilinearOT_one_potential_dual {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    bilinearOT A μ ν =
      sSup ((fun u : Eucl dy → ℝ ↦ (∫ x, bilinearQTransform A u x ∂μ) - ∫ y, u y ∂ν) ''
        onePotentialClass A μ ν) := by
  rw [bilinearOT_kantorovich_dual A hμ hν]
  have hmeasQ : ∀ (u : Eucl dy → ℝ),
      (∀ x, BddBelow (Set.range fun y ↦ u y + bilinearOTCost A x y)) →
      Measurable (bilinearQTransform A u) := fun u hbdd ↦
    (upperSemicontinuous_sInf_range_of_continuous (fun y ↦ by
      simp only [bilinearOTCost_apply]; fun_prop) hbdd).measurable
  have hfwd : ∀ p ∈ kantorovichPotentials A μ ν,
      ∃ u ∈ onePotentialClass A μ ν,
        (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν ≤ (∫ x, bilinearQTransform A u x ∂μ) - ∫ y, u y ∂ν := by
    intro p hp; rw [mem_kantorovichPotentials_iff] at hp
    let u : Eucl dy → ℝ := fun y ↦ -p.2 y
    have hbdd : ∀ x, BddBelow (Set.range fun y ↦ u y + bilinearOTCost A x y) := fun x ↦
      ⟨p.1 x, by rintro _ ⟨y, rfl⟩; dsimp only [u]; linarith [hp.2.2.2.2 x y]⟩
    have hlow : ∀ x, p.1 x ≤ bilinearQTransform A u x := fun x ↦ by
      rw [bilinearQTransform_def]; refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩; dsimp only [u]; linarith [hp.2.2.2.2 x y]
    have hhigh : ∀ x, bilinearQTransform A u x ≤ u 0 := fun x ↦
      (csInf_le (hbdd x) ⟨0, rfl⟩).trans_eq (by simp [bilinearOTCost_apply])
    have hQ_int : Integrable (bilinearQTransform A u) μ := by
      refine (hp.2.2.1.norm.fun_add (integrable_const |u 0|)).mono'
        (hmeasQ u hbdd).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      change |bilinearQTransform A u x| ≤ |p.1 x| + |u 0|; rw [abs_le]
      exact ⟨by linarith [hlow x, neg_abs_le (p.1 x), abs_nonneg (u 0)],
        by linarith [hhigh x, le_abs_self (u 0), abs_nonneg (p.1 x)]⟩
    refine ⟨u, ⟨hp.2.1.neg, hp.2.2.2.1.neg, hQ_int, hbdd⟩, ?_⟩
    have hle := integral_mono hp.2.2.1 hQ_int hlow
    have hneg : ∫ y, u y ∂ν = -∫ y, p.2 y ∂ν := integral_neg p.2
    linarith
  have hbwd : ∀ u ∈ onePotentialClass A μ ν,
      (bilinearQTransform A u, fun y ↦ -u y) ∈ kantorovichPotentials A μ ν := by
    intro u hu; rw [mem_onePotentialClass_iff] at hu
    refine ⟨hmeasQ u hu.2.2.2, hu.1.neg, hu.2.2.1, hu.2.1.neg, fun x y ↦ ?_⟩
    have h : bilinearQTransform A u x ≤ u y + bilinearOTCost A x y := by
      rw [bilinearQTransform_def]; exact csInf_le (hu.2.2.2 x) ⟨y, rfl⟩
    change bilinearQTransform A u x + -u y ≤ bilinearOTCost A x y; linarith
  have hp₀_mem : (fun x : Eucl dx ↦ -2 * ‖A‖ * ‖x‖ ^ 2, fun y : Eucl dy ↦ -2 * ‖A‖ * ‖y‖ ^ 2) ∈
      kantorovichPotentials A μ ν :=
    ⟨by fun_prop, by fun_prop, (hμ.integrable_norm_pow two_ne_zero).const_mul _,
      (hν.integrable_norm_pow two_ne_zero).const_mul _, fun x y ↦ by
        linarith [neg_abs_le (bilinearOTCost A x y), abs_bilinearOTCost_le A x y]⟩
  obtain ⟨u₀, hu₀_mem, _⟩ := hfwd _ hp₀_mem
  have hπ_prod : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  have hbdd2 : BddAbove
      ((fun p : (Eucl dx → ℝ) × (Eucl dy → ℝ) ↦ (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν) ''
        kantorovichPotentials A μ ν) := by
    refine ⟨∫ q, bilinearOTCost A q.1 q.2 ∂(μ.prod ν), ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rw [mem_kantorovichPotentials_iff] at hp
    have hi1 := hπ_prod.integrable_comp_fst hp.2.2.1
    have hi2 := hπ_prod.integrable_comp_snd hp.2.2.2.1
    calc (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν
        = ∫ q, (p.1 q.1 + p.2 q.2) ∂(μ.prod ν) := by
          rw [integral_add hi1 hi2, hπ_prod.integral_comp_fst hp.1.aestronglyMeasurable,
            hπ_prod.integral_comp_snd hp.2.1.aestronglyMeasurable]
      _ ≤ ∫ q, bilinearOTCost A q.1 q.2 ∂(μ.prod ν) :=
          integral_mono (hi1.fun_add hi2) (integrable_bilinearOTCost hμ hν hπ_prod A)
            fun q ↦ hp.2.2.2.2 q.1 q.2
  have hbdd1 : BddAbove
      ((fun u : Eucl dy → ℝ ↦ (∫ x, bilinearQTransform A u x ∂μ) - ∫ y, u y ∂ν) ''
        onePotentialClass A μ ν) := by
    obtain ⟨B, hB⟩ := hbdd2; refine ⟨B, ?_⟩; rintro _ ⟨u, hu, rfl⟩
    have hle := hB ⟨(bilinearQTransform A u, fun y ↦ -u y), hbwd u hu, rfl⟩
    have hneg : ∫ y, -u y ∂ν = -∫ y, u y ∂ν := integral_neg u; linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, _, hp₀_mem, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨u, hu, hle⟩ := hfwd p hp
    exact hle.trans (le_csSup hbdd1 ⟨u, hu, rfl⟩)
  · refine csSup_le ⟨_, u₀, hu₀_mem, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle := le_csSup hbdd2 ⟨(bilinearQTransform A u, fun y ↦ -u y), hbwd u hu, rfl⟩
    have hneg : ∫ y, -u y ∂ν = -∫ y, u y ∂ν := integral_neg u; linarith

end Papers.arxiv_2608_25145

end
