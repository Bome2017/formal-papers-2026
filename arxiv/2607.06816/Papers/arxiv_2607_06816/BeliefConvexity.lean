module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06816.Bellman

import Mathlib.Tactic.Ring

/-!
# Belief-Space Sondik PWLC Structure and Convexity

Belief-space piecewise-linear-convex (PWLC) regularity of the finite-horizon quick-commerce
staffing POMDP from Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe
Martins, and Matteo Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability
of a Partially Observed Markov Decision Process* (`main.tex`,
`arXiv:2607.06816v1`, Section 3.3).

For every fixed period, backlog, and shadow price, the finite-horizon Bellman value function and
action-value functions on `Convexity.StdSimplex ℝ (Fin K)` are pointwise maxima of nonempty finite
families of linear `α`-vector functionals (`simplexEval`), because the marginal observation
likelihood `beliefDenom` in the Bayesian belief update cancels against the outer expectation
weights. Consequently, `valueFunPrice` and `valueFun` are convex with respect to convex mixtures
(`simplexMix`) on the belief simplex. All declarations reside in
`namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Simplex linear evaluation and convex mixing**:
  - `Papers.arxiv_2607_06816.simplexEval`, `Papers.arxiv_2607_06816.simplexEval_def`,
    `Papers.arxiv_2607_06816.simplexEval_apply`.
  - `Papers.arxiv_2607_06816.simplexMix`, `Papers.arxiv_2607_06816.simplexMix_def`,
    `Papers.arxiv_2607_06816.simplexMix_weights`.
- **Belief-space Sondik PWLC structure and convexity**:
  - `Papers.arxiv_2607_06816.valueAtRem_pwlc_alpha`,
    `Papers.arxiv_2607_06816.valueFunPrice_pwlc_alpha`,
    `Papers.arxiv_2607_06816.valueFun_pwlc_alpha`,
    `Papers.arxiv_2607_06816.qFunPrice_pwlc_alpha`,
    `Papers.arxiv_2607_06816.qFun_pwlc_alpha`.
  - `Papers.arxiv_2607_06816.valueFunPrice_convex_combo`,
    `Papers.arxiv_2607_06816.valueFun_convex_combo`.
- **Concrete intended-domain SuperGlovo witness**:
  - `Papers.arxiv_2607_06816.superGlovo_pwlc_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Section 3.3 (`\label{sec:bellman}`, lines 282–312,
  Sondik PWLC `α`-vector representation and belief convexity): `simplexEval`, `simplexMix`,
  `valueAtRem_pwlc_alpha`, `valueFunPrice_pwlc_alpha`, `valueFun_pwlc_alpha`,
  `qFunPrice_pwlc_alpha`, `qFun_pwlc_alpha`, `valueFunPrice_convex_combo`,
  `valueFun_convex_combo`.
- Sections 3.3, 4.1 & 5.1: `superGlovo_pwlc_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Belief-space linear evaluation, convex mixing, and Sondik PWLC structure -/

section BeliefPWLC

/-- Linear evaluation `∑ k, b.weights k * α k` of an `α`-vector against a belief
`b ∈ Convexity.StdSimplex ℝ (Fin K)`. -/
def simplexEval {K : ℕ} (b : Convexity.StdSimplex ℝ (Fin K)) (α : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, b.weights k * α k

/-- Definitional equality for `simplexEval`. -/
theorem simplexEval_def {K : ℕ} (b : Convexity.StdSimplex ℝ (Fin K)) (α : Fin K → ℝ) :
    simplexEval b α = ∑ k : Fin K, b.weights k * α k := rfl

/-- Coordinate-sum evaluation rule for `simplexEval`. -/
@[simp, grind =]
theorem simplexEval_apply {K : ℕ} (b : Convexity.StdSimplex ℝ (Fin K)) (α : Fin K → ℝ) :
    simplexEval b α = ∑ k : Fin K, b.weights k * α k := rfl

/-- Convex combination `θ₁ • b₁ + θ₂ • b₂` of two beliefs on `Convexity.StdSimplex ℝ (Fin K)`. -/
noncomputable def simplexMix {K : ℕ} (b₁ b₂ : Convexity.StdSimplex ℝ (Fin K)) {θ₁ θ₂ : ℝ}
    (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ = 1) : Convexity.StdSimplex ℝ (Fin K) :=
  mkBelief (fun k ↦ θ₁ * b₁.weights k + θ₂ * b₂.weights k)
    (fun k ↦ add_nonneg (mul_nonneg h₁ (b₁.weights_nonneg k))
      (mul_nonneg h₂ (b₂.weights_nonneg k)))
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        b₁.total_of_fintype, b₂.total_of_fintype, mul_one, mul_one, hsum])

/-- Definitional equality for `simplexMix`. -/
theorem simplexMix_def {K : ℕ} (b₁ b₂ : Convexity.StdSimplex ℝ (Fin K)) {θ₁ θ₂ : ℝ}
    (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ = 1) :
    simplexMix b₁ b₂ h₁ h₂ hsum =
      mkBelief (fun k ↦ θ₁ * b₁.weights k + θ₂ * b₂.weights k)
        (fun k ↦ add_nonneg (mul_nonneg h₁ (b₁.weights_nonneg k))
          (mul_nonneg h₂ (b₂.weights_nonneg k)))
        (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            b₁.total_of_fintype, b₂.total_of_fintype, mul_one, mul_one, hsum]) := rfl

/-- Coordinate evaluation of `simplexMix`. -/
@[simp, grind =]
theorem simplexMix_weights {K : ℕ} (b₁ b₂ : Convexity.StdSimplex ℝ (Fin K)) {θ₁ θ₂ : ℝ}
    (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ = 1) (k : Fin K) :
    (simplexMix b₁ b₂ h₁ h₂ hsum).weights k = θ₁ * b₁.weights k + θ₂ * b₂.weights k := rfl

private lemma simplexEval_simplexMix {K : ℕ} (b₁ b₂ : Convexity.StdSimplex ℝ (Fin K))
    {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ = 1) (α : Fin K → ℝ) :
    simplexEval (simplexMix b₁ b₂ h₁ h₂ hsum) α =
      θ₁ * simplexEval b₁ α + θ₂ * simplexEval b₂ α := by
  simp only [simplexEval_apply, simplexMix_weights]
  calc
    ∑ k : Fin K, (θ₁ * b₁.weights k + θ₂ * b₂.weights k) * α k
      = ∑ k : Fin K, (θ₁ * (b₁.weights k * α k) + θ₂ * (b₂.weights k * α k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = θ₁ * (∑ k : Fin K, b₁.weights k * α k) + θ₂ * (∑ k : Fin K, b₂.weights k * α k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma mul_sup'_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    c * s.sup' hs f = s.sup' hs fun i ↦ c * f i := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hfi]
    exact Finset.le_sup' (f := fun j ↦ c * f j) hi
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) hi) hc

private lemma pwlc_const {K : ℕ} (c : ℝ) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K), c = S.sup' hSne (simplexEval b) := by
  refine ⟨{fun _ ↦ c}, Finset.singleton_nonempty _, fun b ↦ ?_⟩
  rw [Finset.sup'_singleton, simplexEval_apply, ← Finset.sum_mul, b.total_of_fintype, one_mul]

private lemma pwlc_linear {K : ℕ} (α : Fin K → ℝ) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K), simplexEval b α = S.sup' hSne (simplexEval b) :=
  ⟨{α}, Finset.singleton_nonempty α, fun _ ↦ (Finset.sup'_singleton (f := _)).symm⟩

private lemma pwlc_add {K : ℕ} {f g : Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (hf : ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, f b = S.sup' hSne (simplexEval b))
    (hg : ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, g b = S.sup' hSne (simplexEval b)) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, f b + g b = S.sup' hSne (simplexEval b) := by
  classical
  obtain ⟨S₁, h₁, hf⟩ := hf
  obtain ⟨S₂, h₂, hg⟩ := hg
  let U : Finset (Fin K → ℝ) := (S₁ ×ˢ S₂).image fun p k ↦ p.1 k + p.2 k
  have hU : U.Nonempty := (h₁.product h₂).image _
  refine ⟨U, hU, fun b ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨α, hα, hfα⟩ := Finset.exists_mem_eq_sup' h₁ (simplexEval b)
    obtain ⟨β, hβ, hgβ⟩ := Finset.exists_mem_eq_sup' h₂ (simplexEval b)
    have hmem : (fun k ↦ α k + β k) ∈ U :=
      Finset.mem_image.2 ⟨(α, β), Finset.mem_product.2 ⟨hα, hβ⟩, rfl⟩
    calc
      f b + g b = simplexEval b α + simplexEval b β := by rw [hf b, hg b, hfα, hgβ]
      _ = simplexEval b (fun k ↦ α k + β k) := by
        simp only [simplexEval_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (mul_add _ _ _).symm
      _ ≤ U.sup' hU (simplexEval b) := Finset.le_sup' (f := simplexEval b) hmem
  · refine Finset.sup'_le hU _ fun γ hγ ↦ ?_
    rcases Finset.mem_image.1 hγ with ⟨⟨α, β⟩, hαβ, rfl⟩
    rcases Finset.mem_product.1 hαβ with ⟨hα, hβ⟩
    calc
      simplexEval b (fun k ↦ α k + β k) = simplexEval b α + simplexEval b β := by
        simp only [simplexEval_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _
      _ ≤ S₁.sup' h₁ (simplexEval b) + S₂.sup' h₂ (simplexEval b) :=
        add_le_add (Finset.le_sup' (f := simplexEval b) hα)
          (Finset.le_sup' (f := simplexEval b) hβ)
      _ = f b + g b := by rw [hf b, hg b]

private lemma pwlc_sum {ι : Type*} {K : ℕ} (s : Finset ι)
    {f : ι → Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (hf : ∀ i ∈ s, ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, f i b = S.sup' hSne (simplexEval b)) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, ∑ i ∈ s, f i b = S.sup' hSne (simplexEval b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using pwlc_const (K := K) 0
  | @insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨S, hSne, hS⟩ := pwlc_add hfa hft
    exact ⟨S, hSne, fun b ↦ by rw [Finset.sum_insert ha, hS b]⟩

private lemma pwlc_max {K : ℕ} {f g : Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (hf : ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, f b = S.sup' hSne (simplexEval b))
    (hg : ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, g b = S.sup' hSne (simplexEval b)) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, max (f b) (g b) = S.sup' hSne (simplexEval b) := by
  classical
  obtain ⟨S₁, h₁, hf⟩ := hf
  obtain ⟨S₂, h₂, hg⟩ := hg
  refine ⟨S₁ ∪ S₂, h₁.mono Finset.subset_union_left, fun b ↦ ?_⟩
  rw [Finset.sup'_union h₁ h₂, ← hf b, ← hg b]

private lemma pwlc_sup' {ι : Type*} {K : ℕ} {s : Finset ι} (hne : s.Nonempty)
    {f : ι → Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (hf : ∀ i ∈ s, ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, f i b = S.sup' hSne (simplexEval b)) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, s.sup' hne (fun i ↦ f i b) = S.sup' hSne (simplexEval b) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    obtain ⟨S, hSne, hS⟩ := hf a (Finset.mem_singleton_self a)
    exact ⟨S, hSne, fun b ↦ by simpa only [Finset.sup'_singleton] using hS b⟩
  | cons a t ha ht ih =>
    have hfa := hf a (Finset.mem_cons_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    obtain ⟨S, hSne, hS⟩ := pwlc_max hfa hft
    exact ⟨S, hSne, fun b ↦ by rw [Finset.sup'_cons ht, hS b]⟩

private lemma beliefDenom_mul_simplexEval_bayesUpdate {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K)) {x : ℕ} (hx : x ≤ m.xMax)
    (α : Fin K → ℝ) :
    beliefDenom m t b x * simplexEval (bayesUpdate m t ht b x hx) α =
      simplexEval b (fun i ↦ m.emission t i x * ∑ j : Fin K, m.trans i j * α j) := by
  simp only [simplexEval_apply]
  rw [Finset.mul_sum]
  calc
    ∑ j : Fin K, beliefDenom m t b x * ((bayesUpdate m t ht b x hx).weights j * α j)
      = ∑ j : Fin K, (beliefDenom m t b x * (bayesUpdate m t ht b x hx).weights j) * α j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ j : Fin K, (∑ i : Fin K, m.trans i j * (b.weights i * m.emission t i x)) * α j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [beliefDenom_mul_bayesUpdate_eq m ht b hx j]
    _ = ∑ j : Fin K, ∑ i : Fin K, b.weights i * (m.emission t i x * (m.trans i j * α j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ∑ i : Fin K, ∑ j : Fin K, b.weights i * (m.emission t i x * (m.trans i j * α j)) :=
        Finset.sum_comm
    _ = ∑ i : Fin K, b.weights i * (m.emission t i x * ∑ j : Fin K, m.trans i j * α j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]

private lemma pwlc_bayesUpdate_step {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    {x : ℕ} (hx : x ≤ m.xMax) {v : Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (hv : ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, v b = S.sup' hSne (simplexEval b)) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, beliefDenom m t b x * v (bayesUpdate m t ht b x hx) = S.sup' hSne (simplexEval b) := by
  classical
  obtain ⟨S, hSne, hS⟩ := hv
  let lift : (Fin K → ℝ) → (Fin K → ℝ) :=
    fun α i ↦ m.emission t i x * ∑ j : Fin K, m.trans i j * α j
  let T : Finset (Fin K → ℝ) := S.image lift
  have hTne : T.Nonempty := hSne.image lift
  refine ⟨T, hTne, fun b ↦ ?_⟩
  rw [hS (bayesUpdate m t ht b x hx), mul_sup'_of_nonneg hSne (beliefDenom_nonneg m ht b hx),
    Finset.sup'_image (hs := hTne)]
  refine Finset.sup'_congr hSne rfl fun α _ ↦ ?_
  exact beliefDenom_mul_simplexEval_bayesUpdate m ht b hx α

private lemma doubleSum_eq_sum_reward_add_denom {K : ℕ} (m : StaffingModel K) (lam : ℝ)
    {t : ℕ} (ht : t < m.T) (s a : ℕ) (v : ℕ → Convexity.StdSimplex ℝ (Fin K) → ℝ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    (∑ k : Fin K, b.weights k *
      ∑ x ∈ Finset.Iic m.xMax,
        (if hx : x ≤ m.xMax then
          periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
            v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
        else 0) * m.emission t k x) =
      ∑ x ∈ Finset.Iic m.xMax,
        if hx : x ≤ m.xMax then
          simplexEval b
            (fun k ↦ periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x * m.emission t k x) +
          beliefDenom m t b x * v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
        else 0 := by
  calc
    ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
              v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x
      = ∑ k : Fin K, ∑ x ∈ Finset.Iic m.xMax,
          b.weights k *
            ((if hx : x ≤ m.xMax then
              periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
                v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ x ∈ Finset.Iic m.xMax, ∑ k : Fin K,
          b.weights k *
            ((if hx : x ≤ m.xMax then
              periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
                v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x) := Finset.sum_comm
    _ = ∑ x ∈ Finset.Iic m.xMax,
          if hx : x ≤ m.xMax then
            simplexEval b
              (fun k ↦ periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x *
                m.emission t k x) +
            beliefDenom m t b x * v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
          else 0 := by
        refine Finset.sum_congr rfl fun x hx_mem ↦ ?_
        have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
        rw [dite_eq_left hx]
        simp only [dite_eq_left hx, simplexEval_apply, beliefDenom_def, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring

private lemma pwlc_bellman_branch {K : ℕ} (m : StaffingModel K) (lam : ℝ)
    {t : ℕ} (ht : t < m.T) (s a : ℕ) {v : ℕ → Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (hv : ∀ s', ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b, v s' b = S.sup' hSne (simplexEval b)) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K),
        (∑ k : Fin K, b.weights k *
          ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
                v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x) =
          S.sup' hSne (simplexEval b) := by
  have hterm :
      ∀ x ∈ Finset.Iic m.xMax,
        ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
          ∀ b : Convexity.StdSimplex ℝ (Fin K),
            (if hx : x ≤ m.xMax then
              simplexEval b
                (fun k ↦ periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x *
                  m.emission t k x) +
              beliefDenom m t b x * v (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
            else 0) = S.sup' hSne (simplexEval b) := by
    intro x hx_mem
    have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
    have hrew := pwlc_linear (K := K)
      (fun k ↦ periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x * m.emission t k x)
    have hcont := pwlc_bayesUpdate_step m ht hx (hv (nextBacklog m.v s x a))
    obtain ⟨S, hSne, hS⟩ := pwlc_add hrew hcont
    exact ⟨S, hSne, fun b ↦ by rw [dite_eq_left hx, hS b]⟩
  obtain ⟨S, hSne, hS⟩ := pwlc_sum (Finset.Iic m.xMax) hterm
  exact ⟨S, hSne, fun b ↦ by rw [doubleSum_eq_sum_reward_add_denom, hS b]⟩

/-- Sondik piecewise-linear-convex (PWLC) `α`-vector representation of `valueAtRem` in the belief
vector `b ∈ Convexity.StdSimplex ℝ (Fin K)`. -/
theorem valueAtRem_pwlc_alpha {K : ℕ} (m : StaffingModel K) (lam : ℝ) (rem s : ℕ) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K),
        valueAtRem m lam rem s b = S.sup' hSne (simplexEval b) := by
  induction rem generalizing s with
  | zero =>
    obtain ⟨S, hSne, hS⟩ := pwlc_const (K := K) (-m.cLost * (s : ℝ))
    exact ⟨S, hSne, fun b ↦ by rw [valueAtRem_zero, hS b]⟩
  | succ rem ih =>
    have ht : m.T - (rem + 1) < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    have hbranch :
        ∀ a ∈ m.actionSet,
          ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
            ∀ b : Convexity.StdSimplex ℝ (Fin K),
              (∑ k : Fin K, b.weights k *
                ∑ x ∈ Finset.Iic m.xMax,
                  (if hx : x ≤ m.xMax then
                    periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
                      valueAtRem m lam rem (nextBacklog m.v s x a)
                        (bayesUpdate m (m.T - (rem + 1)) ht b x hx)
                  else 0) * m.emission (m.T - (rem + 1)) k x) =
                S.sup' hSne (simplexEval b) :=
      fun a _ ↦ pwlc_bellman_branch m lam ht s a ih
    obtain ⟨S, hSne, hS⟩ := pwlc_sup' m.nonempty_actionSet hbranch
    exact ⟨S, hSne, fun b ↦ by rw [valueAtRem_succ, hS b]⟩

/-- Sondik PWLC `α`-vector representation of the price-parameterized value function
`valueFunPrice m lam t s` on `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem valueFunPrice_pwlc_alpha {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K),
        valueFunPrice m lam t s b = S.sup' hSne (simplexEval b) := by
  simpa only [valueFunPrice_def] using valueAtRem_pwlc_alpha m lam (m.T - t) s

/-- Sondik PWLC `α`-vector representation of the unpriced value function `valueFun m t s` on
`Convexity.StdSimplex ℝ (Fin K)`. -/
theorem valueFun_pwlc_alpha {K : ℕ} (m : StaffingModel K) (t s : ℕ) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K),
        valueFun m t s b = S.sup' hSne (simplexEval b) := by
  simpa only [valueFun_def] using valueFunPrice_pwlc_alpha m 0 t s

/-- Sondik PWLC `α`-vector representation of the price-parameterized action-value function
`qFunPrice m lam t s · a` on `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem qFunPrice_pwlc_alpha {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s a : ℕ) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K),
        qFunPrice m lam t s b a = S.sup' hSne (simplexEval b) := by
  by_cases ht : t < m.T
  · obtain ⟨S, hSne, hS⟩ :=
      pwlc_bellman_branch m lam ht s a (fun s' ↦ valueFunPrice_pwlc_alpha m lam (t + 1) s')
    exact ⟨S, hSne, fun b ↦ by rw [qFunPrice_eq_of_lt m lam ht s b a, hS b]⟩
  · obtain ⟨S, hSne, hS⟩ := pwlc_const (K := K) 0
    exact ⟨S, hSne, fun b ↦ by rw [qFunPrice_of_le m lam (le_of_not_gt ht) s b a, hS b]⟩

/-- Sondik PWLC `α`-vector representation of the unpriced action-value function `qFun m t s · a`
on `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem qFun_pwlc_alpha {K : ℕ} (m : StaffingModel K) (t s a : ℕ) :
    ∃ (S : Finset (Fin K → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin K),
        qFun m t s b a = S.sup' hSne (simplexEval b) := by
  simpa only [qFun_def] using qFunPrice_pwlc_alpha m 0 t s a

/-- Belief-space convexity of `valueFunPrice`: evaluating at a convex combination `simplexMix` of
two beliefs is at most the corresponding convex combination of values. -/
theorem valueFunPrice_convex_combo {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b₁ b₂ : Convexity.StdSimplex ℝ (Fin K)) {θ₁ θ₂ : ℝ}
    (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ = 1) :
    valueFunPrice m lam t s (simplexMix b₁ b₂ h₁ h₂ hsum) ≤
      θ₁ * valueFunPrice m lam t s b₁ + θ₂ * valueFunPrice m lam t s b₂ := by
  obtain ⟨S, hSne, hS⟩ := valueFunPrice_pwlc_alpha m lam t s
  rw [hS (simplexMix b₁ b₂ h₁ h₂ hsum), hS b₁, hS b₂]
  refine Finset.sup'_le hSne _ fun α hα ↦ ?_
  rw [simplexEval_simplexMix b₁ b₂ h₁ h₂ hsum α]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := simplexEval b₁) hα) h₁)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := simplexEval b₂) hα) h₂)

/-- Belief-space convexity of the unpriced value function `valueFun`. -/
theorem valueFun_convex_combo {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b₁ b₂ : Convexity.StdSimplex ℝ (Fin K)) {θ₁ θ₂ : ℝ}
    (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ = 1) :
    valueFun m t s (simplexMix b₁ b₂ h₁ h₂ hsum) ≤
      θ₁ * valueFun m t s b₁ + θ₂ * valueFun m t s b₂ :=
  valueFunPrice_convex_combo m 0 t s b₁ b₂ h₁ h₂ hsum

end BeliefPWLC

/-! ### Concrete SuperGlovo belief-space PWLC witness -/

section ConcreteWitness

/-- Concrete intended-domain witness instantiating the Sondik PWLC `α`-vector representations of
`valueFun` and `qFun` and belief-space convexity along mixtures with `superGlovoPrior` on
`superGlovoBaseModel`. -/
theorem superGlovo_pwlc_witness (t s a : ℕ) :
    (∃ (S : Finset (Fin 3 → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin 3),
        valueFun superGlovoBaseModel t s b = S.sup' hSne (simplexEval b)) ∧
    (∃ (S : Finset (Fin 3 → ℝ)) (hSne : S.Nonempty),
      ∀ b : Convexity.StdSimplex ℝ (Fin 3),
        qFun superGlovoBaseModel t s b a = S.sup' hSne (simplexEval b)) ∧
    ∀ (b : Convexity.StdSimplex ℝ (Fin 3)) {θ₁ θ₂ : ℝ}
      (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ = 1),
      valueFun superGlovoBaseModel t s (simplexMix superGlovoPrior b h₁ h₂ hsum) ≤
        θ₁ * valueFun superGlovoBaseModel t s superGlovoPrior +
          θ₂ * valueFun superGlovoBaseModel t s b :=
  ⟨valueFun_pwlc_alpha superGlovoBaseModel t s,
   qFun_pwlc_alpha superGlovoBaseModel t s a,
   fun b _ _ h₁ h₂ hsum ↦
     valueFun_convex_combo superGlovoBaseModel t s superGlovoPrior b h₁ h₂ hsum⟩

end ConcreteWitness

end Papers.arxiv_2607_06816
