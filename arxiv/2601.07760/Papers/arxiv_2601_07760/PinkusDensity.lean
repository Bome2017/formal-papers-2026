module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Ting Chiu, Siu Wun Cheung, Ulisses
   Braga-Neto, Chak Shing Lee, Rui Peng Li, "Free-RBF-KAN: Kolmogorov-Arnold Networks with
   Adaptive Radial Basis Functions for Efficient Function Learning", arXiv:2601.07760 (v3),
   https://arxiv.org/abs/2601.07760. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.NumericalAnalysis.NeuralNetwork.PinkusUniversal
import Mathlib.Topology.TietzeExtension

/-!
# Pinkus Ridge-Function Density Theorem

This module formalizes Section 4.3 Theorem 4.2 (`\label{theo:pinkus}`, Pinkus 1999) of Chiu et al.
(`arXiv:2601.07760v3`, `arxiv.tex:321-330`) under standard Lean axioms, building on
`PaperLib.Analysis.Approximation.ShallowNetwork.Basic` and
`PaperLib.NumericalAnalysis.NeuralNetwork.PinkusUniversal`:

* `Papers.arxiv_2601_07760.ridgeSpan`: the multivariate ridge-function linear span
  $\mathcal{M}(\sigma) = \mathrm{span}\{\sigma(\mathbf{w} \cdot \mathbf{x} - \theta) :
  \theta \in \mathbb{R}, \mathbf{w} \in \mathbb{R}^n\}$.
* `Papers.arxiv_2601_07760.pinkus_ridgeSpan_dense_of_not_polynomial`: sufficiency direction — if
  $\sigma \in C(\mathbb{R})$ is not a polynomial, then $\mathcal{M}(\sigma)$ is uniformly dense in
  $C(K)$ on every compact subset $K \subset \mathbb{R}^n$.
* `Papers.arxiv_2601_07760.not_dense_Icc_of_polynomial`: 1D necessity obstruction via $(m+1)$-node
  Lagrange interpolation on $[a, b]$ ($a < b$).
* `Papers.arxiv_2601_07760.pinkus_ridgeSpan_dense_iff_not_polynomial`: full bidirectional
  equivalence of Theorem 4.2 for $n \ge 1$ and $\sigma \in C(\mathbb{R})$.
-/

public section

open Set

namespace Papers.arxiv_2601_07760

/-- The multivariate ridge-function linear span (`arxiv.tex` Section 4.3 Theorem 4.2, Eq. (6)):
$\mathcal{M}(\sigma) = \mathrm{span}\{\sigma(\mathbf{w} \cdot \mathbf{x} - \theta) :
\theta \in \mathbb{R}, \mathbf{w} \in \mathbb{R}^n\}$. -/
def ridgeSpan (n : ℕ) (σ : ℝ → ℝ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ
    {g : (Fin n → ℝ) → ℝ |
      ∃ (w : Fin n → ℝ) (θ : ℝ), g = fun x ↦ σ ((∑ i : Fin n, w i * x i) - θ)}

lemma ridgeSpan_def (n : ℕ) (σ : ℝ → ℝ) :
    ridgeSpan n σ =
      Submodule.span ℝ
        {g : (Fin n → ℝ) → ℝ |
          ∃ (w : Fin n → ℝ) (θ : ℝ), g = fun x ↦ σ ((∑ i : Fin n, w i * x i) - θ)} := by
  rfl

/-- Every individual ridge generator $x \mapsto \sigma(\mathbf{w} \cdot \mathbf{x} - \theta)$
belongs to `ridgeSpan n σ`. -/
theorem ridge_mem_ridgeSpan {n : ℕ} (σ : ℝ → ℝ) (w : Fin n → ℝ) (θ : ℝ) :
    (fun x : Fin n → ℝ ↦ σ ((∑ i : Fin n, w i * x i) - θ)) ∈ ridgeSpan n σ :=
  Submodule.subset_span ⟨w, θ, rfl⟩

/-- Linear pullback map transporting functions on `EuclideanSpace ℝ (Fin n)` to functions on
`Fin n → ℝ` via `WithLp.toLp 2`. -/
def ofEuclideanFun (n : ℕ) : (EuclideanSpace ℝ (Fin n) → ℝ) →ₗ[ℝ] ((Fin n → ℝ) → ℝ) where
  toFun u x := u (WithLp.toLp 2 x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma ofEuclideanFun_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : Fin n → ℝ) :
    ofEuclideanFun n u x = u (WithLp.toLp 2 x) := by
  rfl

/-- Every function in `ShallowNetwork.hypothesisSpace n σ` pulls back via `WithLp.toLp 2` to an
element of `ridgeSpan n σ`. -/
theorem ofEuclideanFun_mem_ridgeSpan {n : ℕ} {σ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ ShallowNetwork.hypothesisSpace n σ) :
    ofEuclideanFun n u ∈ ridgeSpan n σ := by
  rw [ShallowNetwork.hypothesisSpace_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨w, b, rfl⟩
    have heq : ofEuclideanFun n (ShallowNetwork.ridgeAtom σ w b) =
        fun x : Fin n → ℝ ↦ σ ((∑ i : Fin n, w.ofLp i * x i) - (-b)) := by
      ext x
      simp only [ofEuclideanFun_apply, ShallowNetwork.ridgeAtom_def,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, sub_neg_eq_add]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (w.ofLp i)
    rw [heq]
    exact ridge_mem_ridgeSpan σ w.ofLp (-b)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 =>
    rw [map_add]
    exact Submodule.add_mem _ h1 h2
  | smul c _ _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

private lemma continuous_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t ↦ ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Sufficiency direction of Pinkus's Theorem** (`arxiv.tex` Section 4.3 Theorem 4.2,
`arxiv.tex:321-330`):
if $\sigma \in C(\mathbb{R})$ is not a polynomial, then
$\mathcal{M}(\sigma) = \mathrm{ridgeSpan}(n, \sigma)$ is uniformly dense in $C(K)$ on every
compact subset $K \subset \mathbb{R}^n$. -/
theorem pinkus_ridgeSpan_dense_of_not_polynomial {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ridgeSpan n σ, ∀ x ∈ K, |f x - g x| < ε := by
  let K_L2 : Set (EuclideanSpace ℝ (Fin n)) := (WithLp.toLp 2) '' K
  have hK_L2 : IsCompact K_L2 := hK.image (PiLp.continuous_toLp 2 _)
  have hf_L2 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) K_L2 := by
    refine hf.comp (PiLp.continuous_ofLp 2 _).continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_approx_compact hσ hnp hK_L2 hf_L2 hε
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, σ t₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hnp ⟨0, fun t ↦ by simp [h t]⟩
  have hb₂_mem : (fun _ : Fin n → ℝ ↦ b₂) ∈ ridgeSpan n σ := by
    have hconst : (fun _ : Fin n → ℝ ↦ b₂) =
        (b₂ / σ t₀) • (fun x : Fin n → ℝ ↦ σ ((∑ i : Fin n, (0 : ℝ) * x i) - (-t₀))) := by
      ext x
      simp [div_mul_cancel₀ _ ht₀]
    rw [hconst]
    exact Submodule.smul_mem _ _ (ridge_mem_ridgeSpan σ 0 (-t₀))
  have hterm_mem (k : Fin N) :
      (fun x : Fin n → ℝ ↦ w₂ k * σ ((W₁.mulVec x) k + b₁ k)) ∈ ridgeSpan n σ := by
    have hterm : (fun x : Fin n → ℝ ↦ w₂ k * σ ((W₁.mulVec x) k + b₁ k)) =
        w₂ k • (fun x : Fin n → ℝ ↦ σ ((∑ i : Fin n, W₁ k i * x i) - (-b₁ k))) := by
      ext x
      simp [Matrix.mulVec, dotProduct, sub_neg_eq_add]
    rw [hterm]
    exact Submodule.smul_mem _ _ (ridge_mem_ridgeSpan σ (W₁ k) (-b₁ k))
  let g : (Fin n → ℝ) → ℝ :=
    (∑ k : Fin N, fun x : Fin n → ℝ ↦ w₂ k * σ ((W₁.mulVec x) k + b₁ k)) + fun _ ↦ b₂
  have hg_mem : g ∈ ridgeSpan n σ :=
    Submodule.add_mem _ (Submodule.sum_mem _ fun k _ ↦ hterm_mem k) hb₂_mem
  refine ⟨g, hg_mem, fun x hx ↦ ?_⟩
  have hg_eval : g x =
      (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
        σ rfl rfl (WithLp.toLp 2 x) := by
    have h := NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer
      W₁ b₁ w₂ b₂ σ (WithLp.toLp 2 x)
    simpa [g, Pi.add_apply, Finset.sum_apply] using h.symm
  rw [hg_eval, abs_sub_comm]
  exact happrox (WithLp.toLp 2 x) (mem_image_of_mem _ hx)

/-- **1D Polynomial Non-Density Obstruction**: if $\sigma : \mathbb{R} \to \mathbb{R}$ coincides
with a polynomial $P \in \mathbb{R}[X]$ of degree $\le m$, then every function in the 1D affine
span $\mathrm{span}\{t \mapsto \sigma(w t - \theta)\}$ is a polynomial of degree $< m + 1$ and
therefore satisfies the $(m + 1)$-node Lagrange interpolation relation on any non-degenerate
interval $[a, b]$ with $a < b$, preventing uniform approximation of the degree-$(m + 1)$ nodal
polynomial $\prod_{i=0}^m (t - v_i)$ on $[a, b]$. -/
theorem not_dense_Icc_of_polynomial {σ : ℝ → ℝ}
    (hP : ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t) {a b : ℝ} (hab : a < b) :
    ¬ ∀ (f : ℝ → ℝ), ContinuousOn f (Icc a b) → ∀ ε > 0,
      ∃ g ∈ Submodule.span ℝ {g : ℝ → ℝ | ∃ w θ : ℝ, g = fun t ↦ σ (w * t - θ)},
        ∀ t ∈ Icc a b, |f t - g t| < ε := by
  rcases hP with ⟨P, hP⟩
  let m := P.natDegree
  let s : Finset ℕ := Finset.range (m + 1)
  let step : ℝ := (b - a) / ((m : ℝ) + 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) hm1_pos
  let v (i : ℕ) : ℝ := a + (i : ℝ) * step
  have hv_strictMono : StrictMono v := fun i j hij ↦ by
    dsimp [v]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep_pos]
  have hvs : Set.InjOn v s := hv_strictMono.injective.injOn
  have hv_mem (i : ℕ) (hi : i ≤ m + 1) : v i ∈ Icc a b := by
    have hi_le : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hi
    refine ⟨?_, ?_⟩
    · dsimp [v]
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    · dsimp [v, step]
      have hmul : (i : ℝ) * ((b - a) / ((m : ℝ) + 1)) ≤
          ((m : ℝ) + 1) * ((b - a) / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hi_le hstep_pos.le
      rw [mul_div_cancel₀ (b - a) hm1_pos.ne'] at hmul
      linarith
  let t₀ : ℝ := v (m + 1)
  have ht₀_mem : t₀ ∈ Icc a b := hv_mem (m + 1) le_rfl
  let evalLM : Polynomial ℝ →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun Q t ↦ Q.eval t
      map_add' := fun Q₁ Q₂ ↦ funext fun _ ↦ Polynomial.eval_add
      map_smul' := fun c Q ↦ funext fun _ ↦ by simp }
  have hspan_le : Submodule.span ℝ {g : ℝ → ℝ | ∃ w θ : ℝ, g = fun t ↦ σ (w * t - θ)} ≤
      (Polynomial.degreeLT ℝ (m + 1)).map evalLM := by
    rw [Submodule.span_le]
    rintro _ ⟨w, θ, rfl⟩
    let A : Polynomial ℝ := Polynomial.C w * Polynomial.X - Polynomial.C θ
    have hA_deg : A.natDegree ≤ 1 := by
      dsimp [A]
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      refine max_le ?_ (by simp)
      exact (Polynomial.natDegree_C_mul_le w Polynomial.X).trans (by simp)
    let Q : Polynomial ℝ := P.comp A
    have hQ_nat : Q.natDegree < m + 1 := by
      dsimp [Q]
      rw [Polynomial.natDegree_comp]
      have hle : P.natDegree * A.natDegree ≤ m * 1 :=
        Nat.mul_le_mul_left P.natDegree hA_deg
      omega
    have hQ_deg : Q ∈ Polynomial.degreeLT ℝ (m + 1) := by
      rw [Polynomial.mem_degreeLT]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hQ_nat)
    refine ⟨Q, hQ_deg, funext fun t ↦ ?_⟩
    simp [evalLM, Q, A, hP (w * t - θ)]
  have hg_interp : ∀ g ∈ Submodule.span ℝ {g : ℝ → ℝ | ∃ w θ : ℝ, g = fun t ↦ σ (w * t - θ)},
      g t₀ = ∑ i ∈ s, g (v i) * (Lagrange.basis s v i).eval t₀ := by
    intro g hg
    obtain ⟨Q, hQ_deg, rfl⟩ := Submodule.mem_map.mp (hspan_le hg)
    rw [Polynomial.mem_degreeLT] at hQ_deg
    have hdeg_s : Q.degree < s.card := by simpa [s] using hQ_deg
    have hQ_eq := Lagrange.eq_interpolate hvs hdeg_s
    have hev := congrArg (Polynomial.eval t₀) hQ_eq
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hev
    simpa [evalLM, Polynomial.eval_mul, Polynomial.eval_C] using hev
  let f : ℝ → ℝ := fun t ↦ ∏ i ∈ s, (t - v i)
  have hf_cont : Continuous f :=
    continuous_finset_prod_real s fun i _ ↦ continuous_id.sub continuous_const
  have hf_node (i : ℕ) (hi : i ∈ s) : f (v i) = 0 :=
    Finset.prod_eq_zero hi (sub_self _)
  have hf_t₀_pos : 0 < f t₀ :=
    Finset.prod_pos fun i hi ↦ sub_pos.mpr (hv_strictMono (Finset.mem_range.mp hi))
  let C : ℝ := 1 + ∑ i ∈ s, |(Lagrange.basis s v i).eval t₀|
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let ε : ℝ := f t₀ / (2 * C)
  have hε_pos : 0 < ε := div_pos hf_t₀_pos (by positivity)
  intro hdense
  obtain ⟨g, hg, happrox⟩ := hdense f hf_cont.continuousOn ε hε_pos
  have h0 : |f t₀ - g t₀| < ε := happrox t₀ ht₀_mem
  have hi_lt (i : ℕ) (hi : i ∈ s) : |g (v i)| < ε := by
    have h1 := happrox (v i) (hv_mem i (Nat.le_of_lt (Finset.mem_range.mp hi)))
    simpa [hf_node i hi, abs_sub_comm] using h1
  have hsum_le : |g t₀| ≤ ∑ i ∈ s, ε * |(Lagrange.basis s v i).eval t₀| := by
    rw [hg_interp g hg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hi_lt i hi).le (abs_nonneg _)
  have hft₀_le : f t₀ ≤ |f t₀ - g t₀| + |g t₀| := by
    calc
      f t₀ = |f t₀| := (abs_of_pos hf_t₀_pos).symm
      _ = |(f t₀ - g t₀) + g t₀| := by ring_nf
      _ ≤ |f t₀ - g t₀| + |g t₀| := abs_add_le _ _
  have hft₀_lt : f t₀ < ε * C := by
    calc
      f t₀ ≤ |f t₀ - g t₀| + |g t₀| := hft₀_le
      _ < ε + ∑ i ∈ s, ε * |(Lagrange.basis s v i).eval t₀| := add_lt_add_of_lt_of_le h0 hsum_le
      _ = ε * C := by
        dsimp [C]
        rw [← Finset.mul_sum]
        ring
  have hεC : ε * C = f t₀ / 2 := by
    dsimp [ε]
    field_simp [hC_pos.ne']
  linarith

/-- **Pinkus's Theorem** (`arxiv.tex` Section 4.3 Theorem 4.2,
`arxiv.tex:321-330`; Pinkus 1999, *Acta Numerica* **8**, 143–195, Theorem 3.1):
for any ambient dimension $n \ge 1$ and any continuous activation function
$\sigma \in C(\mathbb{R})$, the ridge-function span
$\mathcal{M}(\sigma) = \mathrm{span}\{\sigma(\mathbf{w} \cdot \mathbf{x} - \theta) :
\theta \in \mathbb{R}, \mathbf{w} \in \mathbb{R}^n\}$
is uniformly dense in $C(K)$ on every compact set $K \subset \mathbb{R}^n$ if and only if
$\sigma$ is not a polynomial. -/
theorem pinkus_ridgeSpan_dense_iff_not_polynomial {n : ℕ} (hn : 0 < n) {σ : ℝ → ℝ}
    (hσ : Continuous σ) :
    (∀ (K : Set (Fin n → ℝ)), IsCompact K → ∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f K →
      ∀ ε > 0, ∃ g ∈ ridgeSpan n σ, ∀ x ∈ K, |f x - g x| < ε) ↔
      ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t := by
  refine ⟨fun hdense hP ↦ ?_, fun hnp K hK f hf ε hε ↦
    pinkus_ridgeSpan_dense_of_not_polynomial hσ hnp hK hf hε⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let ι : ℝ → (Fin n → ℝ) := fun t i ↦ if i = i₀ then t else 0
  have hι_cont : Continuous ι :=
    continuous_pi fun i ↦ by
      by_cases h : i = i₀
      · simp only [ι, h, ↓reduceIte]
        exact continuous_id
      · simp only [ι, h, ↓reduceIte]
        exact continuous_const
  let pull : ((Fin n → ℝ) → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun g t ↦ g (ι t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpull_mem : ∀ g ∈ ridgeSpan n σ,
      pull g ∈ Submodule.span ℝ {h : ℝ → ℝ | ∃ w θ : ℝ, h = fun t ↦ σ (w * t - θ)} := by
    intro g hg
    rw [ridgeSpan_def] at hg
    induction hg using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨w, θ, rfl⟩
      refine Submodule.subset_span ⟨w i₀, θ, funext fun t ↦ ?_⟩
      simp [pull, ι]
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 =>
      rw [map_add]
      exact Submodule.add_mem _ h1 h2
    | smul c _ _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ih
  refine not_dense_Icc_of_polynomial hP zero_lt_one fun f hf ε hε ↦ ?_
  let f_proj : (Fin n → ℝ) → ℝ := fun x ↦ f (x i₀)
  have hf_proj : ContinuousOn f_proj (ι '' Icc 0 1) := by
    refine hf.comp (continuous_apply i₀).continuousOn ?_
    rintro _ ⟨t, ht, rfl⟩
    simpa [ι] using ht
  obtain ⟨g, hg, happrox⟩ :=
    hdense (ι '' Icc 0 1) (isCompact_Icc.image hι_cont) f_proj hf_proj ε hε
  refine ⟨pull g, hpull_mem g hg, fun t ht ↦ ?_⟩
  have h1 := happrox (ι t) (mem_image_of_mem ι ht)
  simpa [f_proj, pull, ι] using h1

/-- Linear pullback map transporting functions on `Fin n → ℝ` to `EuclideanSpace ℝ (Fin n)` via
`WithLp.ofLp`. -/
def toEuclideanFun (n : ℕ) : ((Fin n → ℝ) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) where
  toFun g y := g y.ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every function in `ridgeSpan n σ` pushes forward via `WithLp.ofLp` into the canonical
`ShallowNetwork.hypothesisSpace n σ` submodule on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanFun_mem_hypothesisSpace {n : ℕ} {σ : ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ} (hg : g ∈ ridgeSpan n σ) :
    toEuclideanFun n g ∈ ShallowNetwork.hypothesisSpace n σ := by
  rw [ridgeSpan_def] at hg
  induction hg using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨w, θ, rfl⟩
    have heq : toEuclideanFun n (fun x : Fin n → ℝ ↦ σ ((∑ i : Fin n, w i * x i) - θ)) =
        ShallowNetwork.ridgeAtom σ (WithLp.toLp 2 w) (-θ) := by
      ext y
      simp only [toEuclideanFun, LinearMap.coe_mk, AddHom.coe_mk, ShallowNetwork.ridgeAtom_def,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      congr 1
      rw [sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm (w i) (y.ofLp i)
    rw [heq]
    exact ShallowNetwork.ridgeAtom_mem_hypothesisSpace σ (WithLp.toLp 2 w) (-θ)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- **Pinkus's Theorem on `EuclideanSpace ℝ (Fin n)` and `ShallowNetwork.hypothesisSpace`**
(`arxiv.tex` Section 4.3 Theorem 4.2, `arxiv.tex:321-330`):
for $n \ge 1$ and $\sigma \in C(\mathbb{R})$, `ShallowNetwork.hypothesisSpace n σ` is uniformly
dense on every compact set $K \subset \mathbb{R}^n$ if and only if $\sigma$ is not a polynomial. -/
theorem pinkus_hypothesisSpace_dense_iff_not_polynomial {n : ℕ} (hn : 0 < n) {σ : ℝ → ℝ}
    (hσ : Continuous σ) :
    (∀ (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn f K →
      ∀ ε > 0, ∃ g ∈ ShallowNetwork.hypothesisSpace n σ, ∀ y ∈ K, |f y - g y| < ε) ↔
      ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t := by
  rw [← pinkus_ridgeSpan_dense_iff_not_polynomial hn hσ]
  refine ⟨fun hdense K hK f hf ε hε ↦ ?_, fun hdense K hK f hf ε hε ↦ ?_⟩
  · have hK2 : IsCompact ((WithLp.toLp 2) '' K) := hK.image (PiLp.continuous_toLp 2 _)
    have hf2 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp)
        ((WithLp.toLp 2) '' K) := by
      refine hf.comp (PiLp.continuous_ofLp 2 _).continuousOn ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    obtain ⟨u, hu, happrox⟩ := hdense _ hK2 _ hf2 ε hε
    exact ⟨ofEuclideanFun n u, ofEuclideanFun_mem_ridgeSpan hu,
      fun x hx ↦ happrox (WithLp.toLp 2 x) (mem_image_of_mem _ hx)⟩
  · have hK1 : IsCompact (WithLp.ofLp '' K) := hK.image (PiLp.continuous_ofLp 2 _)
    have hf1 : ContinuousOn (fun x : Fin n → ℝ ↦ f (WithLp.toLp 2 x)) (WithLp.ofLp '' K) := by
      refine hf.comp (PiLp.continuous_toLp 2 _).continuousOn ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    obtain ⟨g, hg, happrox⟩ := hdense _ hK1 _ hf1 ε hε
    exact ⟨toEuclideanFun n g, toEuclideanFun_mem_hypothesisSpace hg,
      fun y hy ↦ happrox y.ofLp (mem_image_of_mem _ hy)⟩

/-- **Pinkus's Theorem in $C(\mathbb{R}^n)$ with the topology of uniform convergence on compact
sets** (`arxiv.tex` Section 4.3 Theorem 4.2, `arxiv.tex:321-330`):
for $n \ge 1$ and $\sigma \in C(\mathbb{R})$, `ridgeSpan n σ` is dense in `C(Fin n → ℝ, ℝ)` on
every compact set $K \subset \mathbb{R}^n$ if and only if $\sigma$ is not a polynomial. -/
theorem pinkus_ridgeSpan_dense_continuousMap_iff_not_polynomial {n : ℕ} (hn : 0 < n) {σ : ℝ → ℝ}
    (hσ : Continuous σ) :
    (∀ (K : Set (Fin n → ℝ)), IsCompact K → ∀ f : C(Fin n → ℝ, ℝ), ∀ ε > 0,
      ∃ g ∈ ridgeSpan n σ, ∀ x ∈ K, |f x - g x| < ε) ↔
      ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t := by
  rw [← pinkus_ridgeSpan_dense_iff_not_polynomial hn hσ]
  refine ⟨fun hdense K hK f hf ε hε ↦ ?_,
    fun hdense K hK f ε hε ↦ hdense K hK f f.continuous.continuousOn ε hε⟩
  let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨F, hFK⟩ := fK.exists_restrict_eq hK.isClosed
  obtain ⟨g, hg, happrox⟩ := hdense K hK F ε hε
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  have hFx : F x = f x := congrArg (fun h : C(K, ℝ) ↦ h ⟨x, hx⟩) hFK
  simpa [hFx] using happrox x hx

end Papers.arxiv_2601_07760
