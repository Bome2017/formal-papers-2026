module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Bačić, Carsten Hartmann, Philipp C.
   Böttcher, David Gross, Andrea Benigni, Dirk Witthaut, "Linear Approximations Provide Rigorous
   Conditions for Phase Locking in Oscillator Networks and Power Grids", arXiv:2610.24595 (v1),
   https://arxiv.org/abs/2610.24595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Algebraic Graph Theory of Network Flows and Cycle Projections

Formalizes the algebraic graph-theoretic setup of Sections 2 and 3 of
*Linear Approximations Provide Rigorous Conditions for Phase Locking in Oscillator Networks
and Power Grids* (`arXiv:2610.24595v1`):

- Signed node-edge incidence matrix `incidenceMatrix` ($\boldsymbol{E}$), diagonal edge-coupling
  matrix `couplingMatrix` ($\boldsymbol{K}$), and weighted graph Laplacian `weightedLaplacian`
  ($\boldsymbol{L} = \boldsymbol{E}\boldsymbol{K}\boldsymbol{E}^\top$).
- Moore–Penrose pseudoinverse `laplacianPinv` ($\boldsymbol{L}^+$), DC phase angles `dcAngles`
  ($\boldsymbol{\theta}^{\mathrm{DC}} = \boldsymbol{L}^+\boldsymbol{p}$), and DC flows
  `dcFlow` ($\boldsymbol{f}^{\mathrm{DC}} =
  \boldsymbol{K}\boldsymbol{E}^\top\boldsymbol{L}^+\boldsymbol{p}$).

## Main declarations
- `incidenceMatrix`, `couplingMatrix`, `invCouplingMatrix`, `weightedLaplacian`, `src_ne_tgt`:
  network matrices and edge endpoint distinctness.
- `weightedLaplacian_mulVec_eq_zero_iff_const`: kernel characterization $\ker(\boldsymbol{L}) =
  \mathrm{span}\{\mathds{1}\}$ on connected graphs.
- `laplacianPinv`, `dcAngles`, `dcFlow`, `incidenceMatrix_mulVec_dcFlow`: pseudoinverse and DC
  flow conservation $\boldsymbol{E}\boldsymbol{f}^{\mathrm{DC}} = \boldsymbol{p}$.

## Source correspondence
Compiled TeX `main.tex` (`arXiv:2610.24595v1`):
- `\label{eq:fixed-point}`, `\label{eq:realpower-intro}`, `\label{eq:def-flow-background}`,
  `\label{eq:power-balance}`, `\label{eq:RP_flow}`, `\label{eq:DC_flow}`: network flow equations.
- `\label{sec:graph-theory}`: weighted Laplacian $\boldsymbol{L}$, Moore–Penrose pseudoinverse
  $\boldsymbol{L}^+$, and DC solution $\boldsymbol{\theta}^{\mathrm{DC}},
  \boldsymbol{f}^{\mathrm{DC}}$.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2610_24595

open scoped BigOperators Matrix InnerProductSpace

section BasicMatrices

variable {V : Type*}

/-- Signed node-edge incidence matrix
$\boldsymbol{E} \in \mathbb{R}^{\mathcal{V} \times \mathcal{E}}$ of a simple graph `G`
equipped with edge orientation `(src, tgt)`: `E n e = 1` if `n = src e`, `-1` if `n = tgt e`,
and `0` otherwise. -/
noncomputable def incidenceMatrix (G : SimpleGraph V) (src tgt : G.edgeSet → V) :
    Matrix V G.edgeSet ℝ := by
  classical
  exact Matrix.of fun n e ↦ if n = src e then 1 else if n = tgt e then -1 else 0

/-- Definitional unfolding of `incidenceMatrix`. -/
lemma incidenceMatrix_def (G : SimpleGraph V) (src tgt : G.edgeSet → V) :
    incidenceMatrix G src tgt = by
      classical
      exact Matrix.of fun n e ↦ if n = src e then 1 else if n = tgt e then -1 else 0 := rfl

/-- Entrywise evaluation of `incidenceMatrix`. -/
@[simp]
theorem incidenceMatrix_apply (G : SimpleGraph V) (src tgt : G.edgeSet → V)
    (n : V) (e : G.edgeSet) :
    incidenceMatrix G src tgt n e = by
      classical
      exact if n = src e then 1 else if n = tgt e then -1 else 0 := rfl

/-- Diagonal coupling strength matrix $\boldsymbol{K} = \mathrm{diag}(K_e)$. -/
noncomputable def couplingMatrix {G : SimpleGraph V} (K : G.edgeSet → ℝ) :
    Matrix G.edgeSet G.edgeSet ℝ := by
  classical
  exact Matrix.diagonal K

/-- Definitional unfolding of `couplingMatrix`. -/
lemma couplingMatrix_def {G : SimpleGraph V} (K : G.edgeSet → ℝ) :
    couplingMatrix K = by classical exact Matrix.diagonal K := rfl

/-- Inverse coupling matrix $\boldsymbol{K}^{-1} = \mathrm{diag}(K_e^{-1})$. -/
noncomputable def invCouplingMatrix {G : SimpleGraph V} (K : G.edgeSet → ℝ) :
    Matrix G.edgeSet G.edgeSet ℝ := by
  classical
  exact Matrix.diagonal fun e ↦ (K e)⁻¹

/-- Definitional unfolding of `invCouplingMatrix`. -/
lemma invCouplingMatrix_def {G : SimpleGraph V} (K : G.edgeSet → ℝ) :
    invCouplingMatrix K = by classical exact Matrix.diagonal fun e ↦ (K e)⁻¹ := rfl

/-- Every edge orientation satisfying `s(src e, tgt e) = e.1` has adjacent endpoints in `G`. -/
theorem adj_src_tgt {G : SimpleGraph V} {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1) (e : G.edgeSet) :
    G.Adj (src e) (tgt e) := by
  have he : s(src e, tgt e) ∈ G.edgeSet := (h_edge e).symm ▸ e.2
  exact G.mem_edgeSet.mp he

/-- Distinctness of endpoints of each oriented edge. -/
theorem src_ne_tgt {G : SimpleGraph V} {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1) (e : G.edgeSet) :
    src e ≠ tgt e :=
  G.ne_of_adj (adj_src_tgt h_edge e)

end BasicMatrices

section FiniteIncidence

variable {V : Type*} [Fintype V]

/-- Weighted graph Laplacian $\boldsymbol{L} = \boldsymbol{E}\boldsymbol{K}\boldsymbol{E}^\top$. -/
noncomputable def weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) : Matrix V V ℝ :=
  incidenceMatrix G src tgt * couplingMatrix K * (incidenceMatrix G src tgt)ᵀ

/-- Definitional unfolding of `weightedLaplacian`. -/
lemma weightedLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    weightedLaplacian G src tgt K =
      incidenceMatrix G src tgt * couplingMatrix K * (incidenceMatrix G src tgt)ᵀ := rfl

/-- Action of $\boldsymbol{E}^\top$ on nodal phases $\boldsymbol{\theta}$:
$(\boldsymbol{E}^\top\boldsymbol{\theta})_e =
\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}$. -/
@[simp]
theorem incidenceMatrix_transpose_mulVec_apply {G : SimpleGraph V}
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (θ : V → ℝ) (e : G.edgeSet) :
    ((incidenceMatrix G src tgt)ᵀ *ᵥ θ) e = θ (src e) - θ (tgt e) := by
  classical
  have hne : src e ≠ tgt e := src_ne_tgt h_edge e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (src e)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (tgt e)⟩),
    Finset.sum_eq_zero]
  · simp [hne.symm, sub_eq_add_neg]
  · intro n hn
    rcases Finset.mem_erase.mp hn with ⟨hn1, hn'⟩
    simp [hn1, (Finset.mem_erase.mp hn').1]

/-- Column sum of `incidenceMatrix` vanishes on every oriented edge. -/
theorem sum_incidenceMatrix_col {G : SimpleGraph V} {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1) (e : G.edgeSet) :
    ∑ n : V, incidenceMatrix G src tgt n e = 0 := by
  classical
  have hne : src e ≠ tgt e := src_ne_tgt h_edge e
  simp only [incidenceMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (src e)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (tgt e)⟩),
    Finset.sum_eq_zero]
  · simp [hne.symm]
  · intro n hn
    rcases Finset.mem_erase.mp hn with ⟨hn1, hn'⟩
    simp [hn1, (Finset.mem_erase.mp hn').1]

/-- Any flow balance vector $\boldsymbol{E}\boldsymbol{f}$ has zero total sum across nodes. -/
theorem sum_incidenceMatrix_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (f : G.edgeSet → ℝ) :
    ∑ n : V, (incidenceMatrix G src tgt *ᵥ f) n = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_mul, sum_incidenceMatrix_col h_edge e, zero_mul]

/-- Node-edge flow conservation $\boldsymbol{p} = \boldsymbol{E}\boldsymbol{f}$ with
$f_e = K_e \sin(\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)})$ expands to the
node-wise Kuramoto / lossless real-power balance equation
$(\boldsymbol{E}\boldsymbol{f})_n = \sum_{m \sim n} K_{\{n,m\}} \sin(\theta_n - \theta_m)$. -/
theorem incidenceMatrix_mulVec_sin_eq_sum_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (K : G.edgeSet → ℝ) (θ : V → ℝ) (n : V) :
    (incidenceMatrix G src tgt *ᵥ
        fun e ↦ K e * Real.sin (θ (src e) - θ (tgt e))) n =
      ∑ m ∈ (G.neighborFinset n).attach,
        K ⟨s(n, m.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩ *
          Real.sin (θ n - θ m.1) := by
  classical
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply]
  have hterm (e : G.edgeSet) :
      (if n = src e then (1 : ℝ) else if n = tgt e then -1 else 0) *
          (K e * Real.sin (θ (src e) - θ (tgt e))) =
        if n = src e ∨ n = tgt e then
          K e * Real.sin (θ n - θ (if n = src e then tgt e else src e))
        else 0 := by
    have hne : src e ≠ tgt e := src_ne_tgt h_edge e
    by_cases h1 : n = src e
    · simp only [h1, ↓reduceIte, true_or, one_mul]
    · by_cases h2 : n = tgt e
      · have h1' : tgt e ≠ src e := hne.symm
        simp only [h2, h1', ↓reduceIte, or_true, neg_one_mul]
        rw [← mul_neg, ← Real.sin_neg, neg_sub]
      · simp [h1, h2]
  have hs_eq (e : G.edgeSet) (he : n = src e ∨ n = tgt e) :
      s(n, if n = src e then tgt e else src e) = e.1 := by
    rw [← h_edge e]
    rcases he with rfl | rfl
    · simp
    · simp [(src_ne_tgt h_edge e).symm, Sym2.eq_swap]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (e : G.edgeSet) (he : e ∈ Finset.univ.filter fun e ↦ n = src e ∨ n = tgt e) ↦
      (⟨if n = src e then tgt e else src e, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [SimpleGraph.mem_neighborFinset]
        rcases he with rfl | rfl
        · simp [adj_src_tgt h_edge e]
        · simp [(src_ne_tgt h_edge e).symm, (adj_src_tgt h_edge e).symm]⟩ :
        {m // m ∈ G.neighborFinset n}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    (fun m _ ↦ ?_)
    (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have hv := congrArg Subtype.val heq
    dsimp only at hv
    apply Subtype.ext
    rw [← hs_eq e₁ he₁, ← hs_eq e₂ he₂, hv]
  · have hm : G.Adj n m.1 := (G.mem_neighborFinset n m.1).mp m.2
    let e : G.edgeSet := ⟨s(n, m.1), G.mem_edgeSet.mpr hm⟩
    have hs := h_edge e
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm⟩, ?_⟩
      apply Subtype.ext; simp [h1.symm, h2.symm]
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2.symm⟩, ?_⟩
      apply Subtype.ext
      simp [h1.symm, h2.symm]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have he' : (⟨s(n, if n = src e then tgt e else src e),
        G.mem_edgeSet.mpr (by
          rw [← SimpleGraph.mem_neighborFinset]
          rcases he with rfl | rfl
          · simp [adj_src_tgt h_edge e]
          · simp [(src_ne_tgt h_edge e).symm, (adj_src_tgt h_edge e).symm])⟩ :
        G.edgeSet) = e :=
      Subtype.ext (hs_eq e he)
    rw [he']

/-- Symmetry of the weighted graph Laplacian $\boldsymbol{L}^\top = \boldsymbol{L}$. -/
theorem isSymm_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    (weightedLaplacian G src tgt K).IsSymm := by
  classical
  rw [Matrix.IsSymm, weightedLaplacian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, couplingMatrix_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Quadratic form of the weighted Laplacian:
$\boldsymbol{\theta}^\top \boldsymbol{L}\boldsymbol{\theta} =
\sum_e K_e (\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)})^2$. -/
theorem dotProduct_weightedLaplacian_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (K : G.edgeSet → ℝ) (θ : V → ℝ) :
    θ ⬝ᵥ (weightedLaplacian G src tgt K *ᵥ θ) =
      ∑ e : G.edgeSet, K e * (θ (src e) - θ (tgt e)) ^ 2 := by
  classical
  rw [weightedLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  have hv : θ ᵥ* incidenceMatrix G src tgt = (incidenceMatrix G src tgt)ᵀ *ᵥ θ := by
    ext e; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hv]
  simp only [dotProduct, couplingMatrix_def, Matrix.mulVec_diagonal,
    incidenceMatrix_transpose_mulVec_apply h_edge]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Constant phase vectors lie in $\ker(\boldsymbol{L})$. -/
theorem weightedLaplacian_mulVec_const {G : SimpleGraph V} [DecidableRel G.Adj]
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (K : G.edgeSet → ℝ) (c : ℝ) :
    weightedLaplacian G src tgt K *ᵥ (fun _ ↦ c) = 0 := by
  rw [weightedLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h0 : (incidenceMatrix G src tgt)ᵀ *ᵥ (fun _ : V ↦ c) = 0 := by
    ext e
    simp [incidenceMatrix_transpose_mulVec_apply h_edge]
  rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- On a connected graph with strictly positive edge couplings $K_e > 0$,
$\ker(\boldsymbol{L})$ consists precisely of the constant nodal vectors. -/
theorem weightedLaplacian_mulVec_eq_zero_iff_const {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) (θ : V → ℝ) :
    weightedLaplacian G src tgt K *ᵥ θ = 0 ↔ ∀ u v : V, θ u = θ v := by
  constructor
  · intro hL
    have hq : ∑ e : G.edgeSet, K e * (θ (src e) - θ (tgt e)) ^ 2 = 0 := by
      rw [← dotProduct_weightedLaplacian_mulVec h_edge K θ, hL, dotProduct_zero]
    have hedge_eq : ∀ e : G.edgeSet, θ (src e) = θ (tgt e) := by
      rw [Finset.sum_eq_zero_iff_of_nonneg] at hq
      · intro e
        have h0 := hq e (Finset.mem_univ e)
        rcases mul_eq_zero.mp h0 with hKe | hsq
        · exact False.elim ((ne_of_gt (hK e)) hKe)
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · intro e _
        exact mul_nonneg (le_of_lt (hK e)) (sq_nonneg _)
    have hadj_eq : ∀ u v : V, G.Adj u v → θ u = θ v := by
      intro u v hadj
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      have he := hedge_eq e
      have hs := h_edge e
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact he
      · rw [← h1, ← h2]; exact he.symm
    intro u v
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj_eq a b hab).trans ih
  · intro hconst
    cases isEmpty_or_nonempty V with
    | inl _ => ext v; exact IsEmpty.elim ‹IsEmpty V› v
    | inr _ =>
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hθ : θ = fun _ ↦ θ v₀ := funext fun v ↦ hconst v v₀
      rw [hθ]
      exact weightedLaplacian_mulVec_const h_edge K (θ v₀)

end FiniteIncidence

section MoorePenroseDC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Moore–Penrose pseudoinverse $\boldsymbol{L}^+ \in \mathbb{R}^{\mathcal{V} \times \mathcal{V}}$
of the weighted graph Laplacian, constructed via `TauCeti`'s `LinearMap.moorePenroseInverse`. -/
noncomputable def laplacianPinv (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) : Matrix V V ℝ :=
  LinearMap.toMatrix'
    ((WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap ∘ₗ
      (Matrix.toEuclideanLin (weightedLaplacian G src tgt K)).moorePenroseInverse ∘ₗ
      (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap)

/-- DC approximation of nodal phase angles
$\boldsymbol{\theta}^{\mathrm{DC}} = \boldsymbol{L}^+\boldsymbol{p}$. -/
noncomputable def dcAngles (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (p : V → ℝ) : V → ℝ :=
  laplacianPinv G src tgt K *ᵥ p

/-- Definitional unfolding of `dcAngles`. -/
lemma dcAngles_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (p : V → ℝ) :
    dcAngles G src tgt K p = laplacianPinv G src tgt K *ᵥ p := rfl

/-- DC approximation of branch flows
$\boldsymbol{f}^{\mathrm{DC}} = \boldsymbol{K}\boldsymbol{E}^\top\boldsymbol{L}^+\boldsymbol{p}$. -/
noncomputable def dcFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (p : V → ℝ) : G.edgeSet → ℝ :=
  couplingMatrix K *ᵥ ((incidenceMatrix G src tgt)ᵀ *ᵥ dcAngles G src tgt K p)

/-- Definitional unfolding of `dcFlow`. -/
lemma dcFlow_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (p : V → ℝ) :
    dcFlow G src tgt K p =
      couplingMatrix K *ᵥ ((incidenceMatrix G src tgt)ᵀ *ᵥ dcAngles G src tgt K p) := rfl

private lemma mulVec_laplacianPinv (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (p : V → ℝ) :
    laplacianPinv G src tgt K *ᵥ p =
      ((Matrix.toEuclideanLin (weightedLaplacian G src tgt K)).moorePenroseInverse
        (WithLp.toLp 2 p)).ofLp := by
  rw [laplacianPinv]
  have h := LinearMap.toMatrix'.symm_apply_apply
    ((WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap ∘ₗ
      (Matrix.toEuclideanLin (weightedLaplacian G src tgt K)).moorePenroseInverse ∘ₗ
      (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap)
  exact congrFun (congrArg DFunLike.coe h) p

private lemma toEuclideanLin_laplacianPinv (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    Matrix.toEuclideanLin (laplacianPinv G src tgt K) =
      (Matrix.toEuclideanLin (weightedLaplacian G src tgt K)).moorePenroseInverse := by
  ext x i
  exact congrFun (mulVec_laplacianPinv G src tgt K x.ofLp) i

private lemma toEuclideanLin_mul_eq_comp (A B : Matrix V V ℝ) :
    Matrix.toEuclideanLin (A * B) =
      Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext x i
  exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm i

private lemma isSymm_toEuclideanLin {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (Matrix.toEuclideanLin A).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = (A *ᵥ y.ofLp) ⬝ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

private lemma isSymm_of_toEuclideanLin {A : Matrix V V ℝ}
    (hA : (Matrix.toEuclideanLin A).IsSymmetric) : A.IsSymm := by
  ext i j
  have h := hA (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hL : ⟪Matrix.toEuclideanLin A (EuclideanSpace.single j 1),
      EuclideanSpace.single i 1⟫_ℝ = A i j := by
    simp [EuclideanSpace.inner_single_right, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hR : ⟪EuclideanSpace.single j 1,
      Matrix.toEuclideanLin A (EuclideanSpace.single i 1)⟫_ℝ = A j i := by
    simp [EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hL, hR] at h
  exact h.symm

/-- First Penrose identity $\boldsymbol{L}\boldsymbol{L}^+\boldsymbol{L} = \boldsymbol{L}$. -/
theorem weightedLaplacian_mul_pinv_mul_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    weightedLaplacian G src tgt K * laplacianPinv G src tgt K *
        weightedLaplacian G src tgt K =
      weightedLaplacian G src tgt K := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul_eq_comp, toEuclideanLin_mul_eq_comp, toEuclideanLin_laplacianPinv]
  exact (Matrix.toEuclideanLin
    (weightedLaplacian G src tgt K)).isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Second Penrose identity $\boldsymbol{L}^+\boldsymbol{L}\boldsymbol{L}^+ = \boldsymbol{L}^+$. -/
theorem laplacianPinv_mul_weightedLaplacian_mul_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    laplacianPinv G src tgt K * weightedLaplacian G src tgt K *
        laplacianPinv G src tgt K =
      laplacianPinv G src tgt K := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul_eq_comp, toEuclideanLin_mul_eq_comp, toEuclideanLin_laplacianPinv]
  exact (Matrix.toEuclideanLin
    (weightedLaplacian G src tgt K)).isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Third Penrose identity: $\boldsymbol{L}\boldsymbol{L}^+$ is symmetric. -/
theorem isSymm_weightedLaplacian_mul_pinv (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    (weightedLaplacian G src tgt K * laplacianPinv G src tgt K).IsSymm := by
  apply isSymm_of_toEuclideanLin
  rw [toEuclideanLin_mul_eq_comp, toEuclideanLin_laplacianPinv]
  exact (Matrix.toEuclideanLin
    (weightedLaplacian G src tgt K)).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp

/-- Symmetry of the pseudoinverse $(\boldsymbol{L}^+)^\top = \boldsymbol{L}^+$. -/
theorem isSymm_laplacianPinv (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    (laplacianPinv G src tgt K).IsSymm := by
  apply isSymm_of_toEuclideanLin
  rw [toEuclideanLin_laplacianPinv]
  let T := Matrix.toEuclideanLin (weightedLaplacian G src tgt K)
  have hsym : T.IsSymmetric := isSymm_toEuclideanLin (isSymm_weightedLaplacian G src tgt K)
  intro u v
  rw [← T.moorePenroseInverse.adjoint_inner_right, ← LinearMap.moorePenroseInverse_adjoint,
    hsym.adjoint_eq]

/-- On a connected network with positive couplings, $\boldsymbol{L}\boldsymbol{L}^+\boldsymbol{p}
= \boldsymbol{p}$ for every balanced nodal injection $\sum_n p_n = 0$. -/
theorem weightedLaplacian_mulVec_laplacianPinv_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} (hp : ∑ n : V, p n = 0) :
    weightedLaplacian G src tgt K *ᵥ (laplacianPinv G src tgt K *ᵥ p) = p := by
  let T := Matrix.toEuclideanLin (weightedLaplacian G src tgt K)
  have hsym : T.IsSymmetric := isSymm_toEuclideanLin (isSymm_weightedLaplacian G src tgt K)
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 p
  have hy_orth : y ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hLx : weightedLaplacian G src tgt K *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
    have hconst := (weightedLaplacian_mulVec_eq_zero_iff_const hG h_edge hK x.ofLp).mp hLx
    cases isEmpty_or_nonempty V with
    | inl _ =>
      have hy0 : y = 0 := by ext v; exact IsEmpty.elim ‹IsEmpty V› v
      rw [hy0, inner_zero_right]
    | inr _ =>
      obtain ⟨v₀⟩ := ‹Nonempty V›
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, y]
      have hsum : ∑ i : V, p i * x.ofLp i = (∑ i : V, p i) * x.ofLp v₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hconst i v₀]
      rw [hsum, hp, zero_mul]
  have hy_range : y ∈ T.range := by
    have hker : T.rangeᗮ = T.ker := by
      ext x
      simp only [Submodule.mem_orthogonal, LinearMap.mem_ker]
      constructor
      · intro hx
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        have h0 := hx (T (T x)) ⟨T x, rfl⟩
        rwa [hsym (T x) x] at h0
      · intro hx z hz
        rcases hz with ⟨w, rfl⟩
        rw [hsym w x, hx, inner_zero_right]
    rw [← Submodule.orthogonal_orthogonal T.range, hker]
    exact hy_orth
  rcases hy_range with ⟨x, hx⟩
  have hmp : T (T.moorePenroseInverse y) = y := by
    rw [← hx]
    exact DFunLike.congr_fun T.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self x
  have hmp' : weightedLaplacian G src tgt K *ᵥ
      ((Matrix.toEuclideanLin (weightedLaplacian G src tgt K)).moorePenroseInverse y).ofLp = p :=
    congrArg WithLp.ofLp hmp
  rwa [mulVec_laplacianPinv]

/-- The DC flow $\boldsymbol{f}^{\mathrm{DC}} = \boldsymbol{K}\boldsymbol{E}^\top\boldsymbol{L}^+
\boldsymbol{p}$ satisfies the flow conservation constraint
$\boldsymbol{E}\boldsymbol{f}^{\mathrm{DC}} = \boldsymbol{p}$ whenever $\sum_n p_n = 0$. -/
theorem incidenceMatrix_mulVec_dcFlow {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} (hp : ∑ n : V, p n = 0) :
    incidenceMatrix G src tgt *ᵥ dcFlow G src tgt K p = p := by
  rw [dcFlow, dcAngles, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← weightedLaplacian_def]
  exact weightedLaplacian_mulVec_laplacianPinv_mulVec hG h_edge hK hp

end MoorePenroseDC

end Papers.arxiv_2610_24595
