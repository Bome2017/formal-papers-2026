module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.GiderAccuracy
public import Papers.arxiv_2606_16463.ProcrustesAndExample

import Mathlib.Data.Finset.Max

/-!
# Grassmann ENO Interpolation (`GENO`) and Discrete Variation Selection

This module formalizes Section 9 (`\label{sec:geno}`) of Shingyu Leung, *"Geodesic Interpolation
on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants"* (`arXiv:2606.16463v1`).

## Main declarations

* `Papers.«arxiv-2606.16463».discreteGrassmannVariation`,
  `Papers.«arxiv-2606.16463».discreteProjVariation`: intrinsic geodesic discrete variation
  $\mathcal{V}(\widehat{\gamma}) = \sum_{\ell=0}^{K-1} d_{\mathrm{Gr}}(\widehat{\gamma}(s_\ell),
  \widehat{\gamma}(s_{\ell+1}))$ and projection-matrix variation $\mathcal{V}_P(\widehat{\gamma})
  = \frac{1}{\sqrt{2}} \sum_{\ell=0}^{K-1} \|\widehat{P}(s_\ell) - \widehat{P}(s_{\ell+1})\|_F$,
  together with their metric equivalence and stability under uniform curve perturbations.
* `Papers.«arxiv-2606.16463».genoCandidate`,
  `Papers.«arxiv-2606.16463».contiguousStencil`,
  `Papers.«arxiv-2606.16463».contiguousBracketStencils`: $\mathrm{GIDER}_n$ candidate
  reconstructions on admissible stencils bracketing $[\mathcal{Y}_i, \mathcal{Y}_{i+1}]$.
* `Papers.«arxiv-2606.16463».genoMinStencil`, `Papers.«arxiv-2606.16463».genoProjMinStencil`,
  `Papers.«arxiv-2606.16463».genoInterp`, `Papers.«arxiv-2606.16463».genoProjInterp`: GENO
  stencil selection minimizing $\mathcal{V}$ or $\mathcal{V}_P$ and the resulting interpolants.
* `Papers.«arxiv-2606.16463».geno_endpoint_interpolation`,
  `Papers.«arxiv-2606.16463».genoProj_endpoint_interpolation`,
  `Papers.«arxiv-2606.16463».geno_contiguous_endpoint_interpolation`,
  `Papers.«arxiv-2606.16463».genoProj_contiguous_endpoint_interpolation`: exact endpoint
  interpolation of $\mathcal{Y}_i$ and $\mathcal{Y}_{i+1}$ under acute intermediate angles.
* `Papers.«arxiv-2606.16463».geno_accuracy_smooth`,
  `Papers.«arxiv-2606.16463».geno_accuracy_around_point`: $(n + 1)$-st order accuracy, endpoint
  interpolation, and candidate variation comparability in smooth regimes.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 9 (`\label{sec:geno}`): discrete variations $\mathcal{V}$ and $\mathcal{V}_P$,
    candidate $\mathrm{GIDER}_n$ stencils bracketing $[\mathcal{Y}_i, \mathcal{Y}_{i+1}]$, GENO
    selection $\widehat{\gamma}_{\mathrm{GENO}} = \widehat{\gamma}_{q^\ast}$, endpoint
    interpolation, variation comparability, and $(n + 1)$-st order smooth accuracy under local
    normal-neighborhood admissibility.

## Formalization notes

None.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Discrete Grassmann and Projection Variations (Section 9) -/

/-- Discrete Grassmann variation $\mathcal{V}(\widehat{\gamma}) = \sum_{\ell=0}^{K-1}
d_{\mathrm{Gr}}(\widehat{\gamma}(s_\ell), \widehat{\gamma}(s_{\ell+1}))$ on a partition
$s : \mathrm{Fin}(K + 1) \to \mathbb{R}$. -/
@[expose] def discreteGrassmannVariation {r m K : ℕ} (γ_hat : ℝ → Grassmannian r m)
    (s : Fin (K + 1) → ℝ) : ℝ :=
  ∑ l : Fin K, dist (γ_hat (s l.castSucc)) (γ_hat (s l.succ))

theorem discreteGrassmannVariation_def {r m K : ℕ} (γ_hat : ℝ → Grassmannian r m)
    (s : Fin (K + 1) → ℝ) :
    discreteGrassmannVariation γ_hat s =
      ∑ l : Fin K, dist (γ_hat (s l.castSucc)) (γ_hat (s l.succ)) :=
  rfl

/-- Nonnegativity of `discreteGrassmannVariation`. -/
theorem discreteGrassmannVariation_nonneg {r m K : ℕ} (γ_hat : ℝ → Grassmannian r m)
    (s : Fin (K + 1) → ℝ) : 0 ≤ discreteGrassmannVariation γ_hat s :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Discrete projection-matrix variation $\mathcal{V}_P(\widehat{\gamma}) = \frac{1}{\sqrt{2}}
\sum_{\ell=0}^{K-1} \|\widehat{P}(s_\ell) - \widehat{P}(s_{\ell+1})\|_F$ on a partition
$s : \mathrm{Fin}(K + 1) \to \mathbb{R}$. -/
@[expose] def discreteProjVariation {r m K : ℕ} (γ_hat : ℝ → Grassmannian r m)
    (s : Fin (K + 1) → ℝ) : ℝ :=
  (1 / √2 : ℝ) * ∑ l : Fin K, ‖projMatrix (γ_hat (s l.castSucc)) - projMatrix (γ_hat (s l.succ))‖

theorem discreteProjVariation_def {r m K : ℕ} (γ_hat : ℝ → Grassmannian r m)
    (s : Fin (K + 1) → ℝ) :
    discreteProjVariation γ_hat s =
      (1 / √2 : ℝ) *
        ∑ l : Fin K, ‖projMatrix (γ_hat (s l.castSucc)) - projMatrix (γ_hat (s l.succ))‖ :=
  rfl

/-- Nonnegativity of `discreteProjVariation`. -/
theorem discreteProjVariation_nonneg {r m K : ℕ} (γ_hat : ℝ → Grassmannian r m)
    (s : Fin (K + 1) → ℝ) : 0 ≤ discreteProjVariation γ_hat s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Global lower equivalence $\mathcal{V}_P(\widehat{\gamma}) \le \mathcal{V}(\widehat{\gamma})$
between projection-matrix variation and intrinsic geodesic variation. -/
theorem discreteProjVariation_le_discreteGrassmannVariation {r m K : ℕ}
    (γ_hat : ℝ → Grassmannian r m) (s : Fin (K + 1) → ℝ) :
    discreteProjVariation γ_hat s ≤ discreteGrassmannVariation γ_hat s := by
  rw [discreteProjVariation_def, discreteGrassmannVariation_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦
    inv_sqrt_two_mul_frobenius_proj_sub_le_dist (γ_hat (s l.castSucc)) (γ_hat (s l.succ))

/-- Global upper equivalence
$\mathcal{V}(\widehat{\gamma}) \le \frac{\pi}{2} \mathcal{V}_P(\widehat{\gamma})$ between
intrinsic geodesic variation and projection-matrix variation. -/
theorem discreteGrassmannVariation_le_pi_div_two_mul_proj {r m K : ℕ}
    (γ_hat : ℝ → Grassmannian r m) (s : Fin (K + 1) → ℝ) :
    discreteGrassmannVariation γ_hat s ≤ (Real.pi / 2) * discreteProjVariation γ_hat s := by
  rw [discreteGrassmannVariation_def, discreteProjVariation_def, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have h := dist_le_pi_div_two_sqrt_two_mul_frobenius_proj_sub
    (γ_hat (s l.castSucc)) (γ_hat (s l.succ))
  have hcoeff : (Real.pi / 2) * (1 / √2 : ℝ) = Real.pi / (2 * √2) := by ring
  rwa [hcoeff]

/-- Zero-variation equivalence $\mathcal{V}(\widehat{\gamma}) = 0 \iff
\mathcal{V}_P(\widehat{\gamma}) = 0$. -/
theorem discreteGrassmannVariation_eq_zero_iff_proj {r m K : ℕ}
    (γ_hat : ℝ → Grassmannian r m) (s : Fin (K + 1) → ℝ) :
    discreteGrassmannVariation γ_hat s = 0 ↔ discreteProjVariation γ_hat s = 0 := by
  constructor
  · intro h
    have h1 := discreteProjVariation_le_discreteGrassmannVariation γ_hat s
    rw [h] at h1
    exact le_antisymm h1 (discreteProjVariation_nonneg γ_hat s)
  · intro h
    have h1 := discreteGrassmannVariation_le_pi_div_two_mul_proj γ_hat s
    rw [h, mul_zero] at h1
    exact le_antisymm h1 (discreteGrassmannVariation_nonneg γ_hat s)

private lemma abs_dist_sub_dist_le {α : Type*} [PseudoMetricSpace α] (a b c d : α) :
    |dist a b - dist c d| ≤ dist a c + dist b d := by
  have h1 : dist a b ≤ dist a c + dist c d + dist b d := by
    calc dist a b ≤ dist a c + dist c b := dist_triangle a c b
      _ ≤ dist a c + (dist c d + dist d b) := add_le_add le_rfl (dist_triangle c d b)
      _ = dist a c + dist c d + dist b d := by rw [dist_comm d b]; ring
  have h2 : dist c d ≤ dist a c + dist a b + dist b d := by
    calc dist c d ≤ dist c a + dist a d := dist_triangle c a d
      _ ≤ dist c a + (dist a b + dist b d) := add_le_add le_rfl (dist_triangle a b d)
      _ = dist a c + dist a b + dist b d := by rw [dist_comm c a]; ring
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- One-sided variation stability under uniform nodal perturbations: if
$d_{\mathrm{Gr}}(\gamma_1(s_j), \gamma_2(s_j)) \le \varepsilon$ for all $j$, then
$\mathcal{V}(\gamma_1) - \mathcal{V}(\gamma_2) \le 2 K \varepsilon$. -/
theorem discreteGrassmannVariation_sub_le {r m K : ℕ}
    {γ₁ γ₂ : ℝ → Grassmannian r m} {s : Fin (K + 1) → ℝ} {ε : ℝ}
    (hdist : ∀ j : Fin (K + 1), dist (γ₁ (s j)) (γ₂ (s j)) ≤ ε) :
    discreteGrassmannVariation γ₁ s - discreteGrassmannVariation γ₂ s ≤ 2 * (K : ℝ) * ε := by
  rw [discreteGrassmannVariation_def, discreteGrassmannVariation_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ l : Fin K,
      dist (γ₁ (s l.castSucc)) (γ₁ (s l.succ)) - dist (γ₂ (s l.castSucc)) (γ₂ (s l.succ)) ≤
        2 * ε := fun l ↦ by
    have htri := (abs_dist_sub_dist_le (γ₁ (s l.castSucc)) (γ₁ (s l.succ))
      (γ₂ (s l.castSucc)) (γ₂ (s l.succ))).trans' (le_abs_self _)
    linarith [hdist l.castSucc, hdist l.succ]
  calc ∑ l : Fin K,
        (dist (γ₁ (s l.castSucc)) (γ₁ (s l.succ)) - dist (γ₂ (s l.castSucc)) (γ₂ (s l.succ)))
      ≤ ∑ _l : Fin K, (2 * ε) := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = 2 * (K : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Absolute variation stability under uniform nodal perturbations: if
$d_{\mathrm{Gr}}(\gamma_1(s_j), \gamma_2(s_j)) \le \varepsilon$ for all $j$, then
$|\mathcal{V}(\gamma_1) - \mathcal{V}(\gamma_2)| \le 2 K \varepsilon$. -/
theorem abs_discreteGrassmannVariation_sub_le {r m K : ℕ}
    {γ₁ γ₂ : ℝ → Grassmannian r m} {s : Fin (K + 1) → ℝ} {ε : ℝ}
    (hdist : ∀ j : Fin (K + 1), dist (γ₁ (s j)) (γ₂ (s j)) ≤ ε) :
    |discreteGrassmannVariation γ₁ s - discreteGrassmannVariation γ₂ s| ≤
      2 * (K : ℝ) * ε := by
  have h1 := discreteGrassmannVariation_sub_le hdist
  have h2 := discreteGrassmannVariation_sub_le (γ₁ := γ₂) (γ₂ := γ₁) (s := s) fun j ↦
    (dist_comm (γ₂ (s j)) (γ₁ (s j))).le.trans (hdist j)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### 2. Candidate Stencils and GENO Stencil Selection (Section 9) -/

/-- Candidate $\mathrm{GIDER}_n$ curve
$\widehat{\gamma}_S(t) = \mathrm{GIDER}_n(\mathcal{Y}_{S(0)}, \dots, \mathcal{Y}_{S(n)}; t)$
generated from stencil $S : \mathrm{Fin}(n + 1) \to \mathbb{N}$. -/
@[expose] def genoCandidate {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ)
    (S : Fin (n + 1) → ℕ) (t : ℝ) : Grassmannian r m :=
  gider (fun j ↦ Y (S j)) (fun j ↦ tNodes (S j)) t

theorem genoCandidate_def {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ)
    (S : Fin (n + 1) → ℕ) (t : ℝ) :
    genoCandidate Y tNodes S t = gider (fun j ↦ Y (S j)) (fun j ↦ tNodes (S j)) t :=
  rfl

/-- Contiguous stencil $\{q, q + 1, \dots, q + n\}$ starting at index $q$. -/
@[expose] def contiguousStencil (n q : ℕ) : Fin (n + 1) → ℕ :=
  fun j ↦ q + j.1

theorem contiguousStencil_def (n q : ℕ) :
    contiguousStencil n q = fun j ↦ q + j.1 :=
  rfl

@[simp]
theorem contiguousStencil_apply (n q : ℕ) (j : Fin (n + 1)) :
    contiguousStencil n q j = q + j.1 :=
  rfl

/-- Set of starting indices $q \in \{0, \dots, N\}$ whose contiguous stencil $\{q, \dots, q + n\}$
stays inside $\{0, \dots, N\}$ and brackets $[i, i + 1]$ ($q \le i$ and $i + 1 \le q + n$). -/
@[expose] def contiguousBracketStencils (N n i : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun q ↦ q + n ≤ N ∧ q ≤ i ∧ i + 1 ≤ q + n

theorem mem_contiguousBracketStencils {N n i q : ℕ} :
    q ∈ contiguousBracketStencils N n i ↔ q + n ≤ N ∧ q ≤ i ∧ i + 1 ≤ q + n := by
  simp only [contiguousBracketStencils, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨by omega, h⟩

/-- For $1 \le n \le N$ and $i < N$, the family `contiguousBracketStencils N n i` is nonempty,
witnessed by `stencilStart N n i`. -/
theorem contiguousBracketStencils_nonempty {N n i : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hi : i < N) : (contiguousBracketStencils N n i).Nonempty := by
  refine ⟨stencilStart N n i, mem_contiguousBracketStencils.2 ?_⟩
  exact ⟨stencilStart_add_le hnN, stencilStart_brackets_interval hn1 hnN hi⟩

/-- GENO-selected candidate index $q^\ast = \arg\min_{q \in Q} \mathcal{V}(\widehat{\gamma}_q)$
minimizing the discrete Grassmann variation over a nonempty finite candidate set $Q$. -/
def genoMinStencil {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) {ι : Type*}
    (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) : ι :=
  Classical.choose
    (Q.exists_min_image
      (fun q ↦ discreteGrassmannVariation (genoCandidate Y tNodes (stencils q)) s) hQ)

/-- The GENO minimizer `genoMinStencil` belongs to the candidate set $Q$. -/
theorem genoMinStencil_mem {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) {ι : Type*}
    (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) :
    genoMinStencil Y tNodes Q hQ stencils s ∈ Q :=
  (Classical.choose_spec
    (Q.exists_min_image
      (fun q ↦ discreteGrassmannVariation (genoCandidate Y tNodes (stencils q)) s) hQ)).1

/-- Minimality of `genoMinStencil`: its discrete Grassmann variation is no larger than that of
every candidate $q \in Q$. -/
theorem discreteGrassmannVariation_genoMinStencil_le {r m n : ℕ} (Y : ℕ → Grassmannian r m)
    (tNodes : ℕ → ℝ) {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty)
    (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ} (s : Fin (K + 1) → ℝ) {q : ι} (hq : q ∈ Q) :
    discreteGrassmannVariation
        (genoCandidate Y tNodes (stencils (genoMinStencil Y tNodes Q hQ stencils s))) s ≤
      discreteGrassmannVariation (genoCandidate Y tNodes (stencils q)) s :=
  (Classical.choose_spec
    (Q.exists_min_image
      (fun p ↦ discreteGrassmannVariation (genoCandidate Y tNodes (stencils p)) s) hQ)).2 q hq

/-- GENO-selected candidate index
$q_P^\ast = \arg\min_{q \in Q} \mathcal{V}_P(\widehat{\gamma}_q)$ minimizing the discrete
projection-matrix variation over a nonempty finite candidate set $Q$. -/
def genoProjMinStencil {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) {ι : Type*}
    (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) : ι :=
  Classical.choose
    (Q.exists_min_image
      (fun q ↦ discreteProjVariation (genoCandidate Y tNodes (stencils q)) s) hQ)

/-- The projection-variation GENO minimizer `genoProjMinStencil` belongs to $Q$. -/
theorem genoProjMinStencil_mem {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ)
    {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) :
    genoProjMinStencil Y tNodes Q hQ stencils s ∈ Q :=
  (Classical.choose_spec
    (Q.exists_min_image
      (fun q ↦ discreteProjVariation (genoCandidate Y tNodes (stencils q)) s) hQ)).1

/-- Minimality of `genoProjMinStencil`: its discrete projection-matrix variation is no larger than
that of every candidate $q \in Q$. -/
theorem discreteProjVariation_genoProjMinStencil_le {r m n : ℕ} (Y : ℕ → Grassmannian r m)
    (tNodes : ℕ → ℝ) {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty)
    (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ} (s : Fin (K + 1) → ℝ) {q : ι} (hq : q ∈ Q) :
    discreteProjVariation
        (genoCandidate Y tNodes (stencils (genoProjMinStencil Y tNodes Q hQ stencils s))) s ≤
      discreteProjVariation (genoCandidate Y tNodes (stencils q)) s :=
  (Classical.choose_spec
    (Q.exists_min_image
      (fun p ↦ discreteProjVariation (genoCandidate Y tNodes (stencils p)) s) hQ)).2 q hq

/-- GENO interpolant $\widehat{\gamma}_{\mathrm{GENO}}(t) = \widehat{\gamma}_{q^\ast}(t)$ selected
by minimizing the discrete Grassmann variation $\mathcal{V}$. -/
def genoInterp {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) {ι : Type*}
    (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) (t : ℝ) : Grassmannian r m :=
  genoCandidate Y tNodes (stencils (genoMinStencil Y tNodes Q hQ stencils s)) t

theorem genoInterp_def {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) {ι : Type*}
    (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) (t : ℝ) :
    genoInterp Y tNodes Q hQ stencils s t =
      genoCandidate Y tNodes (stencils (genoMinStencil Y tNodes Q hQ stencils s)) t := by
  rfl

/-- Projection-variation GENO interpolant $\widehat{\gamma}_{\mathrm{GENO}, P}(t) =
\widehat{\gamma}_{q_P^\ast}(t)$ selected by minimizing $\mathcal{V}_P$. -/
def genoProjInterp {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) {ι : Type*}
    (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) (t : ℝ) : Grassmannian r m :=
  genoCandidate Y tNodes (stencils (genoProjMinStencil Y tNodes Q hQ stencils s)) t

theorem genoProjInterp_def {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) {ι : Type*}
    (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) (t : ℝ) :
    genoProjInterp Y tNodes Q hQ stencils s t =
      genoCandidate Y tNodes (stencils (genoProjMinStencil Y tNodes Q hQ stencils s)) t := by
  rfl

/-! ### 3. Endpoint Interpolation and Smooth-Region Accuracy (Section 9) -/

private lemma genoCandidate_interp_of_mem {r m n : ℕ} (Y : ℕ → Grassmannian r m)
    (tNodes : ℕ → ℝ) {S : Fin (n + 1) → ℕ} {idx : ℕ} (hcov : ∃ j : Fin (n + 1), S j = idx)
    (hInj : Function.Injective (fun j ↦ tNodes (S j)))
    (hacute : ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (S j)) (extendSeq fun j ↦ tNodes (S j))
          (k' - 1) j' (tNodes idx))
        (giderIter (extendSeq fun j ↦ Y (S j)) (extendSeq fun j ↦ tNodes (S j))
          (k' - 1) (j' + 1) (tNodes idx)) a < Real.pi / 2) :
    genoCandidate Y tNodes S (tNodes idx) = Y idx := by
  obtain ⟨j, hj⟩ := hcov
  rw [genoCandidate_def, ← hj]
  exact gider_interpolation (fun l ↦ Y (S l)) hInj j (by simpa only [hj] using hacute)

/-- **Endpoint interpolation for `genoInterp`**: if every candidate stencil $q \in Q$ covers both
endpoints `idx₀` and `idx₁`, has injective nodes, and satisfies acute intermediate `GLERP` angles
at `tNodes idx₀` and `tNodes idx₁`, then `genoInterp` interpolates `Y idx₀` at `tNodes idx₀` and
`Y idx₁` at `tNodes idx₁`. -/
theorem geno_endpoint_interpolation {r m n : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ)
    {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty) (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ}
    (s : Fin (K + 1) → ℝ) (idx₀ idx₁ : ℕ)
    (hcov₀ : ∀ q ∈ Q, ∃ j : Fin (n + 1), stencils q j = idx₀)
    (hcov₁ : ∀ q ∈ Q, ∃ j : Fin (n + 1), stencils q j = idx₁)
    (hInj : ∀ q ∈ Q, Function.Injective (fun j ↦ tNodes (stencils q j)))
    (hacute₀ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) j' (tNodes idx₀))
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) (j' + 1) (tNodes idx₀))
        a < Real.pi / 2)
    (hacute₁ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) j' (tNodes idx₁))
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) (j' + 1) (tNodes idx₁))
        a < Real.pi / 2) :
    genoInterp Y tNodes Q hQ stencils s (tNodes idx₀) = Y idx₀ ∧
      genoInterp Y tNodes Q hQ stencils s (tNodes idx₁) = Y idx₁ := by
  have hmem := genoMinStencil_mem Y tNodes Q hQ stencils s
  exact ⟨genoCandidate_interp_of_mem Y tNodes (hcov₀ _ hmem) (hInj _ hmem) (hacute₀ _ hmem),
    genoCandidate_interp_of_mem Y tNodes (hcov₁ _ hmem) (hInj _ hmem) (hacute₁ _ hmem)⟩

/-- **Endpoint interpolation for `genoProjInterp`**: minimizing $\mathcal{V}_P$ over admissible
endpoint-covering stencils likewise interpolates `Y idx₀` and `Y idx₁`. -/
theorem genoProj_endpoint_interpolation {r m n : ℕ} (Y : ℕ → Grassmannian r m)
    (tNodes : ℕ → ℝ) {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty)
    (stencils : ι → Fin (n + 1) → ℕ) {K : ℕ} (s : Fin (K + 1) → ℝ) (idx₀ idx₁ : ℕ)
    (hcov₀ : ∀ q ∈ Q, ∃ j : Fin (n + 1), stencils q j = idx₀)
    (hcov₁ : ∀ q ∈ Q, ∃ j : Fin (n + 1), stencils q j = idx₁)
    (hInj : ∀ q ∈ Q, Function.Injective (fun j ↦ tNodes (stencils q j)))
    (hacute₀ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) j' (tNodes idx₀))
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) (j' + 1) (tNodes idx₀))
        a < Real.pi / 2)
    (hacute₁ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) j' (tNodes idx₁))
        (giderIter (extendSeq fun j ↦ Y (stencils q j))
          (extendSeq fun j ↦ tNodes (stencils q j)) (k' - 1) (j' + 1) (tNodes idx₁))
        a < Real.pi / 2) :
    genoProjInterp Y tNodes Q hQ stencils s (tNodes idx₀) = Y idx₀ ∧
      genoProjInterp Y tNodes Q hQ stencils s (tNodes idx₁) = Y idx₁ := by
  have hmem := genoProjMinStencil_mem Y tNodes Q hQ stencils s
  exact ⟨genoCandidate_interp_of_mem Y tNodes (hcov₀ _ hmem) (hInj _ hmem) (hacute₀ _ hmem),
    genoCandidate_interp_of_mem Y tNodes (hcov₁ _ hmem) (hInj _ hmem) (hacute₁ _ hmem)⟩

private lemma contiguousStencil_covers {N n i q : ℕ}
    (hq : q ∈ contiguousBracketStencils N n i) :
    (∃ j : Fin (n + 1), contiguousStencil n q j = i) ∧
      (∃ j : Fin (n + 1), contiguousStencil n q j = i + 1) := by
  obtain ⟨_, hqi, hi1⟩ := mem_contiguousBracketStencils.1 hq
  refine ⟨⟨⟨i - q, by omega⟩, ?_⟩, ⟨⟨i + 1 - q, by omega⟩, ?_⟩⟩
  · simp [contiguousStencil]; omega
  · simp [contiguousStencil]; omega

/-- Specialization of `geno_endpoint_interpolation` to contiguous bracketing stencils
`Q ⊆ contiguousBracketStencils N n i` at consecutive indices `i` and `i + 1`. -/
theorem geno_contiguous_endpoint_interpolation {r m n N i : ℕ} (Y : ℕ → Grassmannian r m)
    (tNodes : ℕ → ℝ) (Q : Finset ℕ) (hQ : Q.Nonempty)
    (hQsub : Q ⊆ contiguousBracketStencils N n i) {K : ℕ} (s : Fin (K + 1) → ℝ)
    (hInj : ∀ q ∈ Q, Function.Injective (fun j ↦ tNodes (contiguousStencil n q j)))
    (hacute₀ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) j' (tNodes i))
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) (j' + 1) (tNodes i))
        a < Real.pi / 2)
    (hacute₁ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) j' (tNodes (i + 1)))
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) (j' + 1)
          (tNodes (i + 1)))
        a < Real.pi / 2) :
    genoInterp Y tNodes Q hQ (contiguousStencil n) s (tNodes i) = Y i ∧
      genoInterp Y tNodes Q hQ (contiguousStencil n) s (tNodes (i + 1)) = Y (i + 1) :=
  geno_endpoint_interpolation Y tNodes Q hQ (contiguousStencil n) s i (i + 1)
    (fun _ hq ↦ (contiguousStencil_covers (hQsub hq)).1)
    (fun _ hq ↦ (contiguousStencil_covers (hQsub hq)).2) hInj hacute₀ hacute₁

/-- Specialization of `genoProj_endpoint_interpolation` to contiguous bracketing stencils
`Q ⊆ contiguousBracketStencils N n i` at consecutive indices `i` and `i + 1`. -/
theorem genoProj_contiguous_endpoint_interpolation {r m n N i : ℕ}
    (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) (Q : Finset ℕ) (hQ : Q.Nonempty)
    (hQsub : Q ⊆ contiguousBracketStencils N n i) {K : ℕ} (s : Fin (K + 1) → ℝ)
    (hInj : ∀ q ∈ Q, Function.Injective (fun j ↦ tNodes (contiguousStencil n q j)))
    (hacute₀ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) j' (tNodes i))
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) (j' + 1) (tNodes i))
        a < Real.pi / 2)
    (hacute₁ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) j' (tNodes (i + 1)))
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) (j' + 1)
          (tNodes (i + 1)))
        a < Real.pi / 2) :
    genoProjInterp Y tNodes Q hQ (contiguousStencil n) s (tNodes i) = Y i ∧
      genoProjInterp Y tNodes Q hQ (contiguousStencil n) s (tNodes (i + 1)) = Y (i + 1) :=
  genoProj_endpoint_interpolation Y tNodes Q hQ (contiguousStencil n) s i (i + 1)
    (fun _ hq ↦ (contiguousStencil_covers (hQsub hq)).1)
    (fun _ hq ↦ (contiguousStencil_covers (hQsub hq)).2) hInj hacute₀ hacute₁

private lemma genoCandidate_contiguous_eq {r m n : ℕ} (γ : ℝ → Grassmannian r m)
    (t₀ h : ℝ) (q : ℕ) (t : ℝ) :
    genoCandidate (fun idx ↦ γ (t₀ + (idx : ℝ) * h)) (fun idx ↦ t₀ + (idx : ℝ) * h)
        (contiguousStencil n q) t =
      gider (fun j : Fin (n + 1) ↦ γ ((t₀ + (q : ℝ) * h) + (j : ℝ) * h))
        (fun j : Fin (n + 1) ↦ (t₀ + (q : ℝ) * h) + (j : ℝ) * h) t := by
  rw [genoCandidate_def]
  congr 1
  · ext j
    simp only [contiguousStencil, Nat.cast_add]
    ring_nf
  · ext j
    simp only [contiguousStencil, Nat.cast_add]
    ring_nf

private lemma stencil_interval_subset_grid {N n i q : ℕ} (t₀ h : ℝ) (hh : 0 < h)
    (hq : q ∈ contiguousBracketStencils N n i) :
    Set.Icc (t₀ + (i : ℝ) * h) (t₀ + ((i + 1 : ℕ) : ℝ) * h) ⊆
        Set.Icc (t₀ + (q : ℝ) * h) (t₀ + (q : ℝ) * h + (n : ℝ) * h) ∧
      Set.Icc (t₀ + (q : ℝ) * h) (t₀ + (q : ℝ) * h + (n : ℝ) * h) ⊆
        Set.Icc t₀ (t₀ + (N : ℝ) * h) := by
  obtain ⟨hqN, hqi, hi1⟩ := mem_contiguousBracketStencils.1 hq
  have hqi' : (q : ℝ) ≤ i := by exact_mod_cast hqi
  have hi1' : ((i + 1 : ℕ) : ℝ) ≤ (q : ℝ) + n := by exact_mod_cast hi1
  have hqN' : (q : ℝ) + n ≤ N := by exact_mod_cast hqN
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨Set.Icc_subset_Icc ?_ ?_, Set.Icc_subset_Icc ?_ ?_⟩
  · nlinarith [hh.le]
  · nlinarith [hh.le]
  · nlinarith [hh.le]
  · nlinarith [hh.le]

/-- **GENO smooth-region accuracy, endpoint interpolation, and variation comparability**:
under `GiderNormalAssumption γ K U a b n h₀` for a $C^{n+1}$ curve
$\gamma : [a, b] \to \mathrm{Gr}(r, m)$, there exist $0 < h_{\lim} \le h_0$ and $C \ge 0$ such
that for every uniform grid $t_\ell = t_0 + \ell h$ inside $[a, b]$ with $0 < h \le h_{\lim}$,
every target cell $[t_i, t_{i+1}]$ ($i < N$), every nonempty subset $Q$ of bracketing contiguous
stencils, and every partition $s : \mathrm{Fin}(K_{\mathrm{part}} + 1) \to \mathbb{R}$:
1. Both `genoInterp` and `genoProjInterp` satisfy the $(n + 1)$-st order bound
   $d_{\mathrm{Gr}}(\gamma(t), \widehat{\gamma}(t)) \le C h^{n+1}$ on $[t_i, t_{i+1}]$.
2. Both `genoInterp` and `genoProjInterp` interpolate $\gamma(t_i)$ and $\gamma(t_{i+1})$.
3. Whenever $s$ ranges in $[t_i, t_{i+1}]$, every candidate variation
   $\mathcal{V}(\widehat{\gamma}_q)$ stays within $2 K_{\mathrm{part}} C h^{n+1}$ of
   $\mathcal{V}(\gamma)$ and within $4 K_{\mathrm{part}} C h^{n+1}$ of every other candidate
   $\mathcal{V}(\widehat{\gamma}_p)$. -/
theorem geno_accuracy_smooth {r m n : ℕ} {γ : ℝ → Grassmannian r m}
    {K U : Set (Grassmannian r m)} {a b h₀ : ℝ}
    (hAssump : GiderNormalAssumption γ K U a b n h₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ h_lim > 0, h_lim ≤ h₀ ∧ ∃ C ≥ 0,
      ∀ (N i K_part : ℕ), 1 ≤ n → n ≤ N → i < N →
        ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
          Set.Icc t₀ (t₀ + (N : ℝ) * h) ⊆ Set.Icc a b →
          ∀ (Q : Finset ℕ) (hQ : Q.Nonempty), Q ⊆ contiguousBracketStencils N n i →
            ∀ (s : Fin (K_part + 1) → ℝ),
              let Y : ℕ → Grassmannian r m := fun idx ↦ γ (t₀ + (idx : ℝ) * h)
              let tNodes : ℕ → ℝ := fun idx ↦ t₀ + (idx : ℝ) * h
              let gGeno := genoInterp Y tNodes Q hQ (contiguousStencil n) s
              let gProj := genoProjInterp Y tNodes Q hQ (contiguousStencil n) s
              (∀ t ∈ Set.Icc (tNodes i) (tNodes (i + 1)),
                dist (γ t) (gGeno t) ≤ C * h ^ (n + 1) ∧
                dist (γ t) (gProj t) ≤ C * h ^ (n + 1)) ∧
              (gGeno (tNodes i) = Y i ∧ gGeno (tNodes (i + 1)) = Y (i + 1)) ∧
              (gProj (tNodes i) = Y i ∧ gProj (tNodes (i + 1)) = Y (i + 1)) ∧
              ((∀ j : Fin (K_part + 1), s j ∈ Set.Icc (tNodes i) (tNodes (i + 1))) →
                (∀ q ∈ Q,
                  |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q)) s -
                    discreteGrassmannVariation γ s| ≤ 2 * (K_part : ℝ) * C * h ^ (n + 1)) ∧
                (∀ p ∈ Q, ∀ q ∈ Q,
                  |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n p)) s -
                    discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q))
                      s| ≤
                    4 * (K_part : ℝ) * C * h ^ (n + 1))) := by
  obtain ⟨h_lim, hh_lim, hh_lim_le, C, hC_nn, hacc⟩ := gider_accuracy hAssump hγ
  refine ⟨h_lim, hh_lim, hh_lim_le, C, hC_nn, ?_⟩
  intro N i K_part _hn1 _hnN _hi t₀ h hh hh_le hgrid Q hQ hQsub s
  let Y : ℕ → Grassmannian r m := fun idx ↦ γ (t₀ + (idx : ℝ) * h)
  let tNodes : ℕ → ℝ := fun idx ↦ t₀ + (idx : ℝ) * h
  have hcand_acc : ∀ q ∈ Q, ∀ t ∈ Set.Icc (tNodes i) (tNodes (i + 1)),
      dist (γ t) (genoCandidate Y tNodes (contiguousStencil n q) t) ≤ C * h ^ (n + 1) := by
    intro q hq t ht
    obtain ⟨hcell_sub, hsten_sub⟩ := stencil_interval_subset_grid t₀ h hh (hQsub hq)
    have ht_cell : t ∈ Set.Icc (t₀ + (i : ℝ) * h) (t₀ + ((i + 1 : ℕ) : ℝ) * h) := by
      simpa [tNodes] using ht
    rw [genoCandidate_contiguous_eq]
    exact hacc (t₀ + (q : ℝ) * h) h hh hh_le (hsten_sub.trans hgrid) t (hcell_sub ht_cell)
  have hInj : ∀ q ∈ Q, Function.Injective (fun j ↦ tNodes (contiguousStencil n q j)) := by
    intro q _ a b hab
    dsimp only [tNodes, contiguousStencil] at hab
    have hmul : (((q + a.1 : ℕ) : ℝ) - ((q + b.1 : ℕ) : ℝ)) * h = 0 := by linarith
    have hcast : ((q + a.1 : ℕ) : ℝ) = ((q + b.1 : ℕ) : ℝ) :=
      sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hh.ne')
    have hnat : q + a.1 = q + b.1 := Nat.cast_injective hcast
    exact Fin.ext (by omega)
  have hacute_pt : ∀ idx ∈ ({i, i + 1} : Finset ℕ), ∀ q ∈ Q,
      ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
        principalAnglesVec
          (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
            (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) j' (tNodes idx))
          (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
            (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) (j' + 1) (tNodes idx))
          a < Real.pi / 2 := by
    intro idx hidx q hq k' j' hk1 hkn hjk' a
    obtain ⟨hcell_sub, hsten_sub⟩ := stencil_interval_subset_grid t₀ h hh (hQsub hq)
    have hidx_cell : tNodes idx ∈ Set.Icc (t₀ + (i : ℝ) * h) (t₀ + ((i + 1 : ℕ) : ℝ) * h) := by
      rcases Finset.mem_insert.1 hidx with rfl | hidx1
      · refine ⟨le_rfl, ?_⟩
        dsimp only [tNodes]
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith [hh.le]
      · have hidx_eq : idx = i + 1 := Finset.mem_singleton.1 hidx1
        subst hidx_eq
        refine ⟨?_, le_rfl⟩
        dsimp only [tNodes]
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith [hh.le]
    have hidx_sten : tNodes idx ∈
        Set.Icc (t₀ + (q : ℝ) * h) (t₀ + (q : ℝ) * h + (n : ℝ) * h) :=
      hcell_sub hidx_cell
    have hY_eq : ∀ l : Fin (n + 1), Y (contiguousStencil n q l) =
        γ ((t₀ + (q : ℝ) * h) + (l : ℝ) * h) := fun l ↦ by
      simp only [Y, contiguousStencil, Nat.cast_add]; ring_nf
    have ht_eq : ∀ l : Fin (n + 1), tNodes (contiguousStencil n q l) =
        (t₀ + (q : ℝ) * h) + (l : ℝ) * h := fun l ↦ by
      simp only [tNodes, contiguousStencil, Nat.cast_add]; ring_nf
    have hl := giderIter_extendSeq_eq (fun l ↦ Y (contiguousStencil n q l))
      (fun l ↦ tNodes (contiguousStencil n q l))
      (fun l ↦ γ ((t₀ + (q : ℝ) * h) + (l : ℝ) * h))
      (fun l ↦ (t₀ + (q : ℝ) * h) + (l : ℝ) * h) hY_eq ht_eq (k' - 1) j' (by omega)
      (tNodes idx)
    have hr := giderIter_extendSeq_eq (fun l ↦ Y (contiguousStencil n q l))
      (fun l ↦ tNodes (contiguousStencil n q l))
      (fun l ↦ γ ((t₀ + (q : ℝ) * h) + (l : ℝ) * h))
      (fun l ↦ (t₀ + (q : ℝ) * h) + (l : ℝ) * h) hY_eq ht_eq (k' - 1) (j' + 1) (by omega)
      (tNodes idx)
    rw [hl, hr]
    exact hAssump.giderIter_acute (t₀ + (q : ℝ) * h) h hh (hh_le.trans hh_lim_le)
      (hsten_sub.trans hgrid) k' hk1 hkn j' hjk' (tNodes idx) hidx_sten a
  have hacute₀ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) j' (tNodes i))
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) (j' + 1) (tNodes i))
        a < Real.pi / 2 :=
    hacute_pt i (Finset.mem_insert_self i _)
  have hacute₁ : ∀ q ∈ Q, ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n → ∀ a : Fin r,
      principalAnglesVec
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) j' (tNodes (i + 1)))
        (giderIter (extendSeq fun j ↦ Y (contiguousStencil n q j))
          (extendSeq fun j ↦ tNodes (contiguousStencil n q j)) (k' - 1) (j' + 1)
          (tNodes (i + 1)))
        a < Real.pi / 2 :=
    hacute_pt (i + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · exact hcand_acc _ (genoMinStencil_mem Y tNodes Q hQ (contiguousStencil n) s) t ht
    · exact hcand_acc _ (genoProjMinStencil_mem Y tNodes Q hQ (contiguousStencil n) s) t ht
  · exact geno_contiguous_endpoint_interpolation Y tNodes Q hQ hQsub s hInj hacute₀ hacute₁
  · exact genoProj_contiguous_endpoint_interpolation Y tNodes Q hQ hQsub s hInj hacute₀ hacute₁
  · intro hs
    have hvar : ∀ q ∈ Q,
        |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q)) s -
          discreteGrassmannVariation γ s| ≤ 2 * (K_part : ℝ) * C * h ^ (n + 1) := by
      intro q hq
      have hdist_q : ∀ j : Fin (K_part + 1),
          dist (genoCandidate Y tNodes (contiguousStencil n q) (s j)) (γ (s j)) ≤
            C * h ^ (n + 1) := fun j ↦ by
        rw [dist_comm]
        exact hcand_acc q hq (s j) (hs j)
      simpa only [mul_assoc] using abs_discreteGrassmannVariation_sub_le hdist_q
    refine ⟨hvar, fun p hp q hq ↦ ?_⟩
    have hp_bnd := hvar p hp
    have hq_bnd := hvar q hq
    calc |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n p)) s -
          discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q)) s|
        = |(discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n p)) s -
              discreteGrassmannVariation γ s) -
            (discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q)) s -
              discreteGrassmannVariation γ s)| := by ring_nf
      _ ≤ |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n p)) s -
              discreteGrassmannVariation γ s| +
            |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q)) s -
              discreteGrassmannVariation γ s| := abs_sub _ _
      _ ≤ 2 * (K_part : ℝ) * C * h ^ (n + 1) + 2 * (K_part : ℝ) * C * h ^ (n + 1) :=
          add_le_add hp_bnd hq_bnd
      _ = 4 * (K_part : ℝ) * C * h ^ (n + 1) := by ring

/-- **Local GENO smooth accuracy and endpoint interpolation around an interior point**:
around any interior point $t_\ast \in (a, b)$ of a $C^{n+1}$ Grassmann curve $\gamma$, there
exist a neighborhood $[a', b'] \subseteq [a, b]$ containing $t_\ast$ in $(a', b')$, a step
bound $h_{\lim} > 0$, and a constant $C \ge 0$ satisfying all GENO smooth-region accuracy,
endpoint interpolation, and variation comparability conclusions without a separate
`GiderNormalAssumption` hypothesis. -/
theorem geno_accuracy_around_point {r m n : ℕ} {γ : ℝ → Grassmannian r m}
    {a b t_star : ℝ} (ht_star : t_star ∈ Set.Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ (a' b' h_lim C : ℝ), t_star ∈ Set.Ioo a' b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
      0 < h_lim ∧ 0 ≤ C ∧
      ∀ (N i K_part : ℕ), 1 ≤ n → n ≤ N → i < N →
        ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
          Set.Icc t₀ (t₀ + (N : ℝ) * h) ⊆ Set.Icc a' b' →
          ∀ (Q : Finset ℕ) (hQ : Q.Nonempty), Q ⊆ contiguousBracketStencils N n i →
            ∀ (s : Fin (K_part + 1) → ℝ),
              let Y : ℕ → Grassmannian r m := fun idx ↦ γ (t₀ + (idx : ℝ) * h)
              let tNodes : ℕ → ℝ := fun idx ↦ t₀ + (idx : ℝ) * h
              let gGeno := genoInterp Y tNodes Q hQ (contiguousStencil n) s
              let gProj := genoProjInterp Y tNodes Q hQ (contiguousStencil n) s
              (∀ t ∈ Set.Icc (tNodes i) (tNodes (i + 1)),
                dist (γ t) (gGeno t) ≤ C * h ^ (n + 1) ∧
                dist (γ t) (gProj t) ≤ C * h ^ (n + 1)) ∧
              (gGeno (tNodes i) = Y i ∧ gGeno (tNodes (i + 1)) = Y (i + 1)) ∧
              (gProj (tNodes i) = Y i ∧ gProj (tNodes (i + 1)) = Y (i + 1)) ∧
              ((∀ j : Fin (K_part + 1), s j ∈ Set.Icc (tNodes i) (tNodes (i + 1))) →
                (∀ q ∈ Q,
                  |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q)) s -
                    discreteGrassmannVariation γ s| ≤ 2 * (K_part : ℝ) * C * h ^ (n + 1)) ∧
                (∀ p ∈ Q, ∀ q ∈ Q,
                  |discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n p)) s -
                    discreteGrassmannVariation (genoCandidate Y tNodes (contiguousStencil n q))
                      s| ≤
                    4 * (K_part : ℝ) * C * h ^ (n + 1))) := by
  have hcont : ContinuousAt γ t_star :=
    hγ.continuousOn.continuousAt (Icc_mem_nhds ht_star.1 ht_star.2)
  obtain ⟨K, U, a₀, b₀, h₀, ht₀, hAssump₀⟩ :=
    exists_giderNormalAssumption_of_continuous γ t_star hcont n
  let a' : ℝ := max a a₀
  let b' : ℝ := min b b₀
  have ht' : t_star ∈ Set.Ioo a' b' :=
    ⟨max_lt ht_star.1 ht₀.1, lt_min ht_star.2 ht₀.2⟩
  have ha'b' : a' < b' := ht'.1.trans ht'.2
  have hsub_ab : Set.Icc a' b' ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub_a₀b₀ : Set.Icc a' b' ⊆ Set.Icc a₀ b₀ :=
    Set.Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have hAssump' := hAssump₀.mono_interval ha'b' hsub_a₀b₀
  obtain ⟨h_lim, hh_lim, _, C, hC_nn, hacc⟩ := geno_accuracy_smooth hAssump' (hγ.mono hsub_ab)
  exact ⟨a', b', h_lim, C, ht', hsub_ab, hh_lim, hC_nn, hacc⟩

end Papers.arxiv_2606_16463
