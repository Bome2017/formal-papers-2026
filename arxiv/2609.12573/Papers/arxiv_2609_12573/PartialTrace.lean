module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Haoran Zhu, "Quantum entropy
   and the Bannai--Ito multiplicity conjecture", arXiv:2609.12573,
   https://arxiv.org/abs/2609.12573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12573.Projections

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Traces, Telescoping Projection Relations, and Density Matrix Marginals

This module formalizes Section 3.2 (`Partial traces`) and Lemma 3.5
(`\label{lem:partial-trace-basic}`) of Gary Greaves and Haoran Zhu, *"Quantum entropy and the
Bannai--Ito multiplicity conjecture"*, `arXiv:2609.12573`.

Specifically, we establish:
1. Block-matrix partial trace over the second factor (`Matrix.partialTraceRight`,
   `\label{eq:partial-trace-general}`), subset partial trace `partialTraceSubset J K`
   ($\mathrm{Tr}_J(K)$ over $\mathfrak{X}_J := \prod_{i \in J} \mathfrak{X}_i$), and tail partial
   trace `partialTraceTail s K` ($\mathrm{Tr}_s(K)$ over the last $s$ coordinates of
   $\mathfrak{X}^t$, `\label{eq:partial-trace}`).
2. Boundary identities ($\mathrm{Tr}_0 = \mathrm{id}$, $\mathrm{Tr}_t$ recovers $\mathrm{Tr}$) and
   the iterated partial trace law $\mathrm{Tr}_a(\mathrm{Tr}_b(K)) = \mathrm{Tr}_{a + b}(K)$
   (`\label{eq:successive-partial-traces}`), together with subset-complement partial trace
   reduction for coordinate-invariant matrices.
3. **Theorem 3.4 (`\label{thm:compatible-projections}`)**: for all $0 \le r \le t \le d$,
   $\mathrm{Tr}_{t - r}(\mathsf{P}_t) = \frac{m_t}{m_r}\,\mathsf{P}_r$, proved via the one-step
   identity $\mathrm{Tr}_1(F_t F_t^{\mathsf{T}}) = G_r (E_1 \circ E_t) G_r^{\mathsf{T}}$, Delsarte's
   triangle property, $G_r E_k = 0$ for $k > r$, and Krein reciprocity.
4. **Lemma 3.5 (`\label{lem:partial-trace-basic}`)**: for any $K \in
   \mathrm{Mat}_{\mathfrak{X} \times \mathfrak{Y}}(\mathbb{R})$, positive semidefiniteness of $K$
   implies positive semidefiniteness of $\mathrm{Tr}_{\mathfrak{Y}}(K)$, and
   $\mathrm{Tr}(\mathrm{Tr}_{\mathfrak{Y}}(K)) = \mathrm{Tr}(K)$ (hence partial trace preserves
   density matrices).

## Main declarations

* `Papers.arxiv_2609_12573.partialTraceSubset`, `Papers.arxiv_2609_12573.partialTraceTail`:
  subset partial trace $\mathrm{Tr}_J(K)$ and tail partial trace $\mathrm{Tr}_s(K)$
  (`\label{eq:partial-trace}`).
* `Papers.arxiv_2609_12573.partialTraceTail_zero`,
  `Papers.arxiv_2609_12573.partialTraceTail_self_apply`,
  `Papers.arxiv_2609_12573.partialTraceTail_partialTraceTail`:
  boundary and successive partial trace identities (`\label{eq:successive-partial-traces}`).
* `Papers.arxiv_2609_12573.partialTraceTail_one_projFactorF_mul_transpose`,
  `Papers.arxiv_2609_12573.partialTraceTail_one_projMatrix`,
  `Papers.arxiv_2609_12573.partialTraceTail_projMatrix`:
  Theorem 3.4 (`\label{thm:compatible-projections}`).
* `Papers.arxiv_2609_12573.partialTraceRight_posSemidef_and_trace`,
  `Papers.arxiv_2609_12573.isDensityMatrix_partialTraceRight`:
  Lemma 3.5 (`\label{lem:partial-trace-basic}`).

## Source correspondence

`arxiv.tex` (`arXiv:2609.12573`):
* `\label{eq:partial-trace-general}` and `\label{eq:partial-trace}` (lines 437–474):
  `partialTraceSubset`, `partialTraceTail`, `partialTraceTail_apply`, `partialTraceTail_zero`,
  `partialTraceTail_self_apply`.
* `\label{eq:successive-partial-traces}` (lines 475–490): `partialTraceTail_partialTraceTail`.
* `\label{thm:compatible-projections}` (Theorem 3.4, lines 494–550):
  `partialTraceTail_one_projMatrix`, `partialTraceTail_projMatrix`.
* `\label{lem:partial-trace-basic}` (Lemma 3.5, lines 557–586):
  `partialTraceRight_posSemidef_and_trace`, `isDensityMatrix_partialTraceRight`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_12573

open scoped Matrix BigOperators
open AssociationScheme

/-! ### Section 3.2: Multi-Factor Partial Traces -/

section PartialTraces

/-- Equivalence splitting a multipartite tuple $\prod_{i \in [n]} \mathfrak{X}_i$ into coordinates
outside $J$ and coordinates inside $J$:
$\bigl(\prod_{i} \mathfrak{X}_i\bigr) \simeq \bigl(\prod_{i \notin J} \mathfrak{X}_i\bigr) \times
\bigl(\prod_{i \in J} \mathfrak{X}_i\bigr)$. -/
def subsetSplitEquiv {n : ℕ} (𝒳 : Fin n → Type*) (J : Finset (Fin n)) :
    ((i : Fin n) → 𝒳 i) ≃
      ((i : {i : Fin n // i ∉ J}) → 𝒳 i.1) × ((i : {i : Fin n // i ∈ J}) → 𝒳 i.1) where
  toFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  invFun p i := if h : i ∈ J then p.2 ⟨i, h⟩ else p.1 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases h : i ∈ J <;> simp [h]
  right_inv := fun ⟨u, v⟩ ↦ by
    ext i
    · simp [i.2]
    · simp [i.2]

@[simp] lemma subsetSplitEquiv_apply {n : ℕ} (𝒳 : Fin n → Type*) (J : Finset (Fin n))
    (x : (i : Fin n) → 𝒳 i) :
    subsetSplitEquiv 𝒳 J x =
      (fun i : {i : Fin n // i ∉ J} ↦ x i.1, fun i : {i : Fin n // i ∈ J} ↦ x i.1) := by rfl

@[simp] lemma subsetSplitEquiv_symm_apply {n : ℕ} (𝒳 : Fin n → Type*) (J : Finset (Fin n))
    (p : ((i : {i : Fin n // i ∉ J}) → 𝒳 i.1) × ((i : {i : Fin n // i ∈ J}) → 𝒳 i.1))
    (i : Fin n) :
    (subsetSplitEquiv 𝒳 J).symm p i =
      if h : i ∈ J then p.2 ⟨i, h⟩ else p.1 ⟨i, h⟩ := by rfl

/-- Partial trace $\mathrm{Tr}_J(K)$ over $\mathfrak{X}_J := \prod_{i \in J} \mathfrak{X}_i$,
defined by viewing $K \in \mathrm{Mat}_{\mathfrak{X}_{[n]}}(\mathbb{R})$ as a block matrix on
$\mathfrak{X}_{[n] \setminus J} \times \mathfrak{X}_J$ and applying `Matrix.partialTraceRight`
(`\label{eq:partial-trace-general}`). -/
def partialTraceSubset {n : ℕ} {𝒳 : Fin n → Type*} [∀ i, Fintype (𝒳 i)]
    (J : Finset (Fin n)) (K : Matrix ((i : Fin n) → 𝒳 i) ((i : Fin n) → 𝒳 i) ℝ) :
    Matrix ((i : {i : Fin n // i ∉ J}) → 𝒳 i.1) ((i : {i : Fin n // i ∉ J}) → 𝒳 i.1) ℝ :=
  (K.submatrix (subsetSplitEquiv 𝒳 J).symm (subsetSplitEquiv 𝒳 J).symm).partialTraceRight

/-- Definitional unfolding of `partialTraceSubset`. -/
lemma partialTraceSubset_def {n : ℕ} {𝒳 : Fin n → Type*} [∀ i, Fintype (𝒳 i)]
    (J : Finset (Fin n)) (K : Matrix ((i : Fin n) → 𝒳 i) ((i : Fin n) → 𝒳 i) ℝ) :
    partialTraceSubset J K =
      (K.submatrix (subsetSplitEquiv 𝒳 J).symm (subsetSplitEquiv 𝒳 J).symm).partialTraceRight := by
  rfl

@[simp, grind =] lemma partialTraceSubset_apply {n : ℕ} {𝒳 : Fin n → Type*} [∀ i, Fintype (𝒳 i)]
    (J : Finset (Fin n)) (K : Matrix ((i : Fin n) → 𝒳 i) ((i : Fin n) → 𝒳 i) ℝ)
    (u v : (i : {i : Fin n // i ∉ J}) → 𝒳 i.1) :
    partialTraceSubset J K u v =
      ∑ w : (i : {i : Fin n // i ∈ J}) → 𝒳 i.1,
        K ((subsetSplitEquiv 𝒳 J).symm (u, w)) ((subsetSplitEquiv 𝒳 J).symm (v, w)) := by
  simp [partialTraceSubset, Matrix.partialTraceRight_apply]

/-- Concatenation equivalence $(\mathfrak{X}^r \times \mathfrak{X}^s) \simeq \mathfrak{X}^{r + s}$
via `Fin.append` and `Fin.addCases`. -/
def tupleAppendEquiv (X : Type*) (r s : ℕ) :
    ((Fin r → X) × (Fin s → X)) ≃ (Fin (r + s) → X) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i ↦ f (Fin.castAdd s i), fun j ↦ f (Fin.natAdd r j))
  left_inv := fun ⟨x, z⟩ ↦ by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv f := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

@[simp] lemma tupleAppendEquiv_apply {X : Type*} {r s : ℕ} (x : Fin r → X) (z : Fin s → X) :
    tupleAppendEquiv X r s (x, z) = Fin.append x z := by rfl

/-- Tail partial trace $\mathrm{Tr}_s(K) \in \mathrm{Mat}_{\mathfrak{X}^{t - s}}(\mathbb{R})$ of
$K \in \mathrm{Mat}_{\mathfrak{X}^t}(\mathbb{R})$ over the last $s$ coordinates ($s \le t$,
`\label{eq:partial-trace}`), defined via `Matrix.partialTraceRight` along the splitting
$\mathfrak{X}^{t - s} \times \mathfrak{X}^s \simeq \mathfrak{X}^t$. For $s > t$, defaults to $0$. -/
def partialTraceTail {X : Type*} [Fintype X] {t : ℕ} (s : ℕ)
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) :
    Matrix (Fin (t - s) → X) (Fin (t - s) → X) ℝ :=
  if hs : s ≤ t then
    let e : ((Fin (t - s) → X) × (Fin s → X)) ≃ (Fin t → X) :=
      (tupleAppendEquiv X (t - s) s).trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl X))
    (K.submatrix e e).partialTraceRight
  else 0

/-- Explicit summation formula `\label{eq:partial-trace}` for $\mathrm{Tr}_s(K)$ when $s \le t$:
$[\mathrm{Tr}_s(K)]_{\mathbf{x}, \mathbf{y}} = \sum_{\mathbf{z} \in \mathfrak{X}^s}
K_{(\mathbf{x}, \mathbf{z}), (\mathbf{y}, \mathbf{z})}$. -/
theorem partialTraceTail_apply {X : Type*} [Fintype X] {t s : ℕ} (hs : s ≤ t)
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) (x y : Fin (t - s) → X) :
    partialTraceTail s K x y =
      ∑ z : Fin s → X,
        K (Fin.append x z ∘ Fin.cast (by omega)) (Fin.append y z ∘ Fin.cast (by omega)) := by
  simp only [partialTraceTail, hs, ↓reduceDIte, Matrix.partialTraceRight_apply,
    Matrix.submatrix_apply, Equiv.trans_apply, tupleAppendEquiv_apply]
  rfl

/-- Scalar-multiplication linearity $\mathrm{Tr}_s(c \cdot K) = c \cdot \mathrm{Tr}_s(K)$. -/
@[simp] lemma partialTraceTail_smul {X : Type*} [Fintype X] {t : ℕ} (s : ℕ) (c : ℝ)
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) :
    partialTraceTail s (c • K) = c • partialTraceTail s K := by
  unfold partialTraceTail
  split_ifs with hs
  · simp [Matrix.submatrix_smul, Matrix.partialTraceRight_smul]
  · simp

/-- Reindexing along `finCongr` commutes with `partialTraceTail`. -/
lemma partialTraceTail_submatrix_finCongr {X : Type*} [Fintype X] {t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (s : ℕ) (K : Matrix (Fin t₂ → X) (Fin t₂ → X) ℝ) :
    partialTraceTail s
        (K.submatrix (Equiv.arrowCongr (finCongr ht) (Equiv.refl X))
          (Equiv.arrowCongr (finCongr ht) (Equiv.refl X))) =
      (partialTraceTail s K).submatrix
        (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl X))
        (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl X)) := by
  subst ht
  have hid₁ : (⇑(Equiv.arrowCongr (finCongr (rfl : t₁ = t₁)) (Equiv.refl X)) :
      (Fin t₁ → X) → (Fin t₁ → X)) = id := by ext f i; rfl
  have hid₂ : (⇑(Equiv.arrowCongr (finCongr (rfl : t₁ - s = t₁ - s)) (Equiv.refl X)) :
      (Fin (t₁ - s) → X) → (Fin (t₁ - s) → X)) = id := by ext f i; rfl
  rw [hid₁, hid₂, Matrix.submatrix_id_id, Matrix.submatrix_id_id]

/-- Zero-step partial trace $\mathrm{Tr}_0(K) = K$ (up to `t - 0 = t`). -/
@[simp] theorem partialTraceTail_zero {X : Type*} [Fintype X] {t : ℕ}
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) :
    partialTraceTail 0 K = K := by
  ext x y
  rw [partialTraceTail_apply (Nat.zero_le t), Fintype.sum_unique]
  have hx : ∀ u : Fin (t - 0) → X,
      (Fin.append u (default : Fin 0 → X) ∘ Fin.cast (by omega : t = (t - 0) + 0)) = u :=
    fun u ↦ by
      ext i
      change Fin.append u default (Fin.castAdd 0 i) = u i
      exact Fin.append_left u default i
  rw [hx x, hx y]

private lemma partialTraceTail_of_eq_zero {X : Type*} [Fintype X] {t s : ℕ} (hs : s = 0)
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) :
    partialTraceTail s K =
      K.submatrix (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl X))
        (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl X)) := by
  subst hs
  have hid : (⇑(Equiv.arrowCongr (finCongr (rfl : t - 0 = t)) (Equiv.refl X)) :
      (Fin (t - 0) → X) → (Fin t → X)) = id := by ext f i; rfl
  rw [partialTraceTail_zero, hid, Matrix.submatrix_id_id]

private lemma partialTraceTail_congr_step {X : Type*} [Fintype X] {t s₁ s₂ : ℕ} (hs : s₁ = s₂)
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) (x y : Fin (t - s₂) → X) :
    partialTraceTail s₁ K (x ∘ Fin.cast (by omega)) (y ∘ Fin.cast (by omega)) =
      partialTraceTail s₂ K x y := by
  subst hs
  rfl

/-- Full-length partial trace $\mathrm{Tr}_t(K)$ on $\mathrm{Mat}_{\mathfrak{X}^t}(\mathbb{R})$ has
its unique entry equal to the ordinary matrix trace $\mathrm{Tr}(K)$. -/
theorem partialTraceTail_self_apply {X : Type*} [Fintype X] {t : ℕ}
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) (x y : Fin (t - t) → X) :
    partialTraceTail t K x y = K.trace := by
  rw [partialTraceTail_apply le_rfl]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz : ∀ u : Fin (t - t) → X,
      (Fin.append u z ∘ Fin.cast (by omega : t = (t - t) + t)) = z := fun u ↦ by
    ext i
    have hidx : (Fin.cast (by omega : t = (t - t) + t) i) =
        Fin.natAdd (t - t) i := by
      ext; simp
    rw [Function.comp_apply, hidx, Fin.append_right]
  rw [hz x, hz y, Matrix.diag_apply]

/-- **Successive partial traces (`\label{eq:successive-partial-traces}`)**: for $a + b \le t$ and
$K \in \mathrm{Mat}_{\mathfrak{X}^t}(\mathbb{R})$,
$\mathrm{Tr}_a(\mathrm{Tr}_b(K)) = \mathrm{Tr}_{a + b}(K)$ (under the index identification
`(t - b) - a = t - (a + b)`). -/
theorem partialTraceTail_partialTraceTail {X : Type*} [Fintype X] {t a b : ℕ} (hab : a + b ≤ t)
    (K : Matrix (Fin t → X) (Fin t → X) ℝ) (x y : Fin (t - b - a) → X) :
    partialTraceTail a (partialTraceTail b K) x y =
      partialTraceTail (a + b) K (x ∘ Fin.cast (by omega)) (y ∘ Fin.cast (by omega)) := by
  rw [partialTraceTail_apply (by omega), partialTraceTail_apply (by omega)]
  simp_rw [partialTraceTail_apply (by omega : b ≤ t)]
  let e := tupleAppendEquiv X a b
  rw [← e.sum_comp (fun w : Fin (a + b) → X ↦
    K (Fin.append (x ∘ Fin.cast (by omega)) w ∘ Fin.cast (by omega))
      (Fin.append (y ∘ Fin.cast (by omega)) w ∘ Fin.cast (by omega)))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  let c₁ : Fin (t - b) → Fin ((t - b - a) + a) := Fin.cast (by omega)
  let c₂ : Fin t → Fin ((t - b) + b) := Fin.cast (by omega)
  let c₃ : Fin (t - (a + b)) → Fin (t - b - a) := Fin.cast (by omega)
  let c₄ : Fin t → Fin ((t - (a + b)) + (a + b)) := Fin.cast (by omega)
  have hcat : ∀ v : Fin (t - b - a) → X,
      (Fin.append (Fin.append v u ∘ c₁) z ∘ c₂) =
        (Fin.append (v ∘ c₃) (Fin.append u z) ∘ c₄) := fun v ↦ by
    ext k
    by_cases hk1 : k.val < t - b - a
    · have hL : Fin.append (Fin.append v u ∘ c₁) z (c₂ k) = v ⟨k.val, hk1⟩ := by
        have h1 : c₂ k = Fin.castAdd b ⟨k.val, by omega⟩ := Fin.ext rfl
        rw [h1, Fin.append_left]
        have h2 : c₁ ⟨k.val, by omega⟩ = Fin.castAdd a ⟨k.val, hk1⟩ := Fin.ext rfl
        rw [Function.comp_apply, h2, Fin.append_left]
      have hR : Fin.append (v ∘ c₃) (Fin.append u z) (c₄ k) = v ⟨k.val, hk1⟩ := by
        have h1 : c₄ k = Fin.castAdd (a + b) ⟨k.val, by omega⟩ := Fin.ext rfl
        rw [h1, Fin.append_left, Function.comp_apply]
        rfl
      exact hL.trans hR.symm
    · by_cases hk2 : k.val < t - b
      · have hL : Fin.append (Fin.append v u ∘ c₁) z (c₂ k) =
            u ⟨k.val - (t - b - a), by omega⟩ := by
          have h1 : c₂ k = Fin.castAdd b ⟨k.val, hk2⟩ := Fin.ext rfl
          rw [h1, Fin.append_left]
          have h2 : c₁ ⟨k.val, hk2⟩ =
              Fin.natAdd (t - b - a) ⟨k.val - (t - b - a), by omega⟩ := by
            ext; simp [c₁]; omega
          rw [Function.comp_apply, h2, Fin.append_right]
        have hR : Fin.append (v ∘ c₃) (Fin.append u z) (c₄ k) =
            u ⟨k.val - (t - b - a), by omega⟩ := by
          have h1 : c₄ k = Fin.natAdd (t - (a + b)) ⟨k.val - (t - (a + b)), by omega⟩ := by
            ext; simp [c₄]; omega
          rw [h1, Fin.append_right]
          have h2 : (⟨k.val - (t - (a + b)), by omega⟩ : Fin (a + b)) =
              Fin.castAdd b ⟨k.val - (t - b - a), by omega⟩ := by
            ext; simp; omega
          rw [h2, Fin.append_left]
        exact hL.trans hR.symm
      · have hL : Fin.append (Fin.append v u ∘ c₁) z (c₂ k) =
            z ⟨k.val - (t - b), by omega⟩ := by
          have h1 : c₂ k = Fin.natAdd (t - b) ⟨k.val - (t - b), by omega⟩ := by
            ext; simp [c₂]; omega
          rw [h1, Fin.append_right]
        have hR : Fin.append (v ∘ c₃) (Fin.append u z) (c₄ k) =
            z ⟨k.val - (t - b), by omega⟩ := by
          have h1 : c₄ k = Fin.natAdd (t - (a + b)) ⟨k.val - (t - (a + b)), by omega⟩ := by
            ext; simp [c₄]; omega
          rw [h1, Fin.append_right]
          have h2 : (⟨k.val - (t - (a + b)), by omega⟩ : Fin (a + b)) =
              Fin.natAdd a ⟨k.val - (t - b), by omega⟩ := by
            ext; simp; omega
          rw [h2, Fin.append_right]
        exact hL.trans hR.symm
  dsimp only [e, tupleAppendEquiv_apply]
  exact congrArg₂ K (hcat x) (hcat y)

end PartialTraces

/-! ### Section 3.2: Compatible Projections (`thm:compatible-projections`) -/

section CompatibleProjections

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- Key algebraic step in Theorem 3.4 (lines 521–530): for $r \ge 1$ and $r + 1 \le d$,
$\mathrm{Tr}_1(F_{r+1} F_{r+1}^{\mathsf{T}}) = G_r (E_1 \circ E_{r+1}) G_r^{\mathsf{T}}$
(up to `(r + 1) - 1 = r`). -/
theorem partialTraceTail_one_projFactorF_mul_transpose {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) (x y : Fin r → X) :
    partialTraceTail 1 (projFactorF E (r + 1) * (projFactorF E (r + 1))ᵀ)
        (x ∘ Fin.cast (Nat.add_sub_cancel r 1)) (y ∘ Fin.cast (Nat.add_sub_cancel r 1)) =
      (projFactorG E r *
        (realIdempotent E ⟨1, by omega⟩ ⊙ realIdempotent E ⟨r + 1, by omega⟩) *
        (projFactorG E r)ᵀ) x y := by
  have hd : 0 < d := by omega
  let one : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  let tIdx : Fin (d + 1) := ⟨r + 1, by omega⟩
  have hE1_idem := realIdempotent_mul_self hsym hE one
  have hE1_symm := isSymm_realIdempotent hsym hE one
  have hEt_idem := realIdempotent_mul_self hsym hE tIdx
  have hEt_symm := isSymm_realIdempotent hsym hE tIdx
  rw [partialTraceTail_apply (by omega : 1 ≤ r + 1)]
  have hsplit : ∀ (v : Fin r → X) (z : Fin 1 → X) (u : X),
      (∏ s : Fin (r + 1),
          realIdempotent E one
            (Fin.append (v ∘ Fin.cast (Nat.add_sub_cancel r 1)) z
              (Fin.cast (by omega : r + 1 = (r + 1 - 1) + 1) s)) u) =
        projFactorG E r v u * realIdempotent E one (z 0) u := fun v z u ↦ by
    rw [projFactorG_apply E hd r v u]
    have hcast : ∀ s : Fin (r + 1),
        Fin.append (v ∘ Fin.cast (Nat.add_sub_cancel r 1)) z
          (Fin.cast (by omega : r + 1 = (r + 1 - 1) + 1) s) =
          Fin.append v z s := fun s ↦ by
      by_cases hs : s.val < r
      · have h1 : (Fin.cast (by omega : r + 1 = (r + 1 - 1) + 1) s) =
            Fin.castAdd 1 ⟨s.val, by omega⟩ := Fin.ext rfl
        have h2 : s = Fin.castAdd 1 ⟨s.val, hs⟩ := Fin.ext rfl
        rw [h1, Fin.append_left]
        conv_rhs => rw [h2, Fin.append_left]
        rfl
      · have hs_eq : s.val = r := by omega
        have h1 : (Fin.cast (by omega : r + 1 = (r + 1 - 1) + 1) s) =
            Fin.natAdd (r + 1 - 1) ⟨0, by omega⟩ := by ext; simp [hs_eq]
        have h2 : s = Fin.natAdd r ⟨0, by omega⟩ := by ext; simp [hs_eq]
        rw [h1, Fin.append_right]
        conv_rhs => rw [h2, Fin.append_right]
    simp_rw [hcast]
    rw [Fin.prod_univ_add, Fin.prod_univ_one]
    simp only [Fin.append_left, Fin.append_right]
    rfl
  have hF_prod : ∀ (v w : Fin r → X) (z : Fin 1 → X),
      (projFactorF E (r + 1) * (projFactorF E (r + 1))ᵀ)
          (Fin.append (v ∘ Fin.cast (Nat.add_sub_cancel r 1)) z ∘ Fin.cast (by omega))
          (Fin.append (w ∘ Fin.cast (Nat.add_sub_cancel r 1)) z ∘ Fin.cast (by omega)) =
        ∑ u : X, ∑ u' : X,
          projFactorG E r v u * projFactorG E r w u' * realIdempotent E tIdx u u' *
            (realIdempotent E one (z 0) u * realIdempotent E one (z 0) u') := fun v w z ↦ by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, projFactorF_apply E (by omega : 1 ≤ r + 1) hrd,
      Function.comp_apply]
    have hsplit' : ∀ (q : Fin r → X) (u : X),
        (∏ s : Fin (r + 1),
            realIdempotent E ⟨1, by omega⟩
              (Fin.append (q ∘ Fin.cast (Nat.add_sub_cancel r 1)) z
                (Fin.cast (by omega : r + 1 = (r + 1 - 1) + 1) s)) u) =
          projFactorG E r q u * realIdempotent E one (z 0) u :=
      fun q u ↦ hsplit q z u
    simp_rw [hsplit']
    have hsum1 : ∀ a : X,
        (∑ u : X, (projFactorG E r v u * realIdempotent E one (z 0) u) *
            realIdempotent E tIdx u a) *
          (∑ u' : X, (projFactorG E r w u' * realIdempotent E one (z 0) u') *
            realIdempotent E tIdx u' a) =
        ∑ u : X, ∑ u' : X,
          projFactorG E r v u * projFactorG E r w u' *
            (realIdempotent E one (z 0) u * realIdempotent E one (z 0) u') *
            (realIdempotent E tIdx u a * realIdempotent E tIdx a u') := fun a ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      have hsym_t : realIdempotent E tIdx u' a = realIdempotent E tIdx a u' :=
        congr_fun₂ hEt_symm a u'
      rw [hsym_t]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ hsum1 a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [← Finset.mul_sum]
    have het : ∑ a : X, realIdempotent E tIdx u a * realIdempotent E tIdx a u' =
        realIdempotent E tIdx u u' := by
      simpa [Matrix.mul_apply] using congr_fun₂ hEt_idem u u'
    rw [het]
    ring
  simp_rw [hF_prod]
  rw [Finset.sum_comm]
  have hswap :
      (∑ u : X, ∑ z : Fin 1 → X, ∑ u' : X,
          projFactorG E r x u * projFactorG E r y u' * realIdempotent E tIdx u u' *
            (realIdempotent E one (z 0) u * realIdempotent E one (z 0) u')) =
        ∑ u : X, ∑ u' : X,
          projFactorG E r x u * projFactorG E r y u' * realIdempotent E tIdx u u' *
            realIdempotent E one u u' := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hbij : ∑ z : Fin 1 → X,
        realIdempotent E one (z 0) u * realIdempotent E one (z 0) u' =
        ∑ a : X, realIdempotent E one u a * realIdempotent E one a u' := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ fun z ↦ ?_
      have hs : realIdempotent E one (z 0) u = realIdempotent E one u (z 0) :=
        congr_fun₂ hE1_symm u (z 0)
      have hz0 : (Equiv.funUnique (Fin 1) X) z = z 0 := rfl
      rw [hz0, hs]
    rw [hbij]
    simpa [Matrix.mul_apply] using congr_fun₂ hE1_idem u u'
  rw [hswap]
  have hrhs : (projFactorG E r * (realIdempotent E one ⊙ realIdempotent E tIdx) *
      (projFactorG E r)ᵀ) x y =
      ∑ u : X, ∑ u' : X,
        projFactorG E r x u * projFactorG E r y u' * realIdempotent E tIdx u u' *
          realIdempotent E one u u' := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.hadamard_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
    ring
  exact hrhs.symm

/-- One-step telescoping identity (lines 504–549): for $1 \le r$ and $r + 1 \le d$,
$\mathrm{Tr}_1(\mathsf{P}_{r + 1}) = \frac{m_{r + 1}}{m_r}\,\mathsf{P}_r$. -/
theorem partialTraceTail_one_projMatrix {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) :
    partialTraceTail 1 (projMatrix E (r + 1)) =
      ((AssociationScheme.multiplicity (E ⟨r + 1, by omega⟩) : ℝ) /
        (AssociationScheme.multiplicity (E ⟨r, by omega⟩) : ℝ)) •
        (projMatrix E r).submatrix
          (Equiv.arrowCongr (finCongr (Nat.add_sub_cancel r 1)) (Equiv.refl X))
          (Equiv.arrowCongr (finCongr (Nat.add_sub_cancel r 1)) (Equiv.refl X)) := by
  have hd : 0 < d := by omega
  let one : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  let rIdx : Fin (d + 1) := ⟨r, by omega⟩
  let tIdx : Fin (d + 1) := ⟨r + 1, by omega⟩
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hsym.1.nonempty_vertex).ne'
  have hαr_pos : 0 < projNorm E r := projNorm_pos hQ (by omega)
  have hαt_pos : 0 < projNorm E (r + 1) := projNorm_pos hQ hrd
  have hmr_pos : (0 : ℝ) < AssociationScheme.multiplicity (E rIdx) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos rIdx)
  have hG_had :
      projFactorG E r * (realIdempotent E one ⊙ realIdempotent E tIdx) * (projFactorG E r)ᵀ =
        (projNorm E r * realKreinParam E one tIdx rIdx / Fintype.card X) • projMatrix E r := by
    rw [realIdempotent_hadamard_eq hsym hE one tIdx, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    have hsum_single :
        ∑ k : Fin (d + 1),
            projFactorG E r * (realKreinParam E one tIdx k • realIdempotent E k) *
              (projFactorG E r)ᵀ =
          realKreinParam E one tIdx rIdx •
            (projFactorG E r * realIdempotent E rIdx * (projFactorG E r)ᵀ) := by
      rw [Finset.sum_eq_single rIdx]
      · simp [Matrix.mul_smul, Matrix.smul_mul]
      · intro k _ hkr
        by_cases hlt : k.val < r
        · have hdist : 1 < Nat.dist tIdx.val k.val := by
            rw [Nat.dist_eq_max_sub_min]; simp [tIdx]; omega
          have hq0 : kreinParam E one tIdx k = 0 :=
            hQ.kreinParam_one_eq_zero_of_one_lt_dist hd hdist
          simp [realKreinParam_def, hq0]
        · have hgt : r < k.val := by
            have hne : k.val ≠ r := fun heq ↦ hkr (Fin.ext heq)
            omega
          have hG0 := projFactorG_mul_realIdempotent_eq_zero_of_lt hsym hQ hr1 (by omega) hgt
          rw [Matrix.mul_smul, Matrix.smul_mul, hG0, Matrix.zero_mul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hGG_eq : projFactorG E r * realIdempotent E rIdx * (projFactorG E r)ᵀ =
        projFactorF E r * (projFactorF E r)ᵀ := by
      calc projFactorG E r * realIdempotent E rIdx * (projFactorG E r)ᵀ
          = projFactorG E r * (realIdempotent E rIdx * (realIdempotent E rIdx)ᵀ) *
              (projFactorG E r)ᵀ := by
            rw [(isSymm_realIdempotent hsym hE rIdx).eq, realIdempotent_mul_self hsym hE rIdx]
        _ = (projFactorG E r * realIdempotent E rIdx) *
              (projFactorG E r * realIdempotent E rIdx)ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = projFactorF E r * (projFactorF E r)ᵀ := by
            rw [projFactorF_of_mem E hr1 (by omega)]
    have hFF : projFactorF E r * (projFactorF E r)ᵀ = projNorm E r • projMatrix E r := by
      rw [projMatrix_of_pos E hr1 (by omega), smul_smul, mul_inv_cancel₀ hαr_pos.ne', one_smul]
    rw [hsum_single, hGG_eq, hFF, smul_smul, smul_smul]
    congr 1
    ring
  have hrec := (krein_symm_and_reciprocity hsym hE one tIdx rIdx).2
  have hα_rec := projNorm_succ hQ hr1 hrd
  have hq_pos : 0 < realKreinParam E one rIdx tIdx := by
    rw [realKreinParam_def]
    exact hQ.re_kreinParam_one_succ_pos hd r hrd
  have hscalar :
      (projNorm E (r + 1))⁻¹ *
        (projNorm E r * realKreinParam E one tIdx rIdx / Fintype.card X) =
      (AssociationScheme.multiplicity (E tIdx) : ℝ) /
        (AssociationScheme.multiplicity (E rIdx) : ℝ) := by
    dsimp only [one, rIdx, tIdx] at hrec hα_rec hq_pos ⊢
    rw [hα_rec]
    have h1 : realKreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨r + 1, by omega⟩ ⟨r, by omega⟩ =
        realKreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩ *
          (AssociationScheme.multiplicity (E ⟨r + 1, by omega⟩) : ℝ) /
          (AssociationScheme.multiplicity (E ⟨r, by omega⟩) : ℝ) := by
      apply eq_div_of_mul_eq hmr_pos.ne'
      linarith
    rw [h1]
    have hαr_ne := hαr_pos.ne'
    have hmr_ne := hmr_pos.ne'
    have hq_ne := hq_pos.ne'
    field_simp
  ext x y
  rw [projMatrix_of_pos E (by omega : 1 ≤ r + 1) hrd, partialTraceTail_smul]
  have hx : x =
      (x ∘ Fin.cast (Nat.add_sub_cancel r 1).symm) ∘ Fin.cast (Nat.add_sub_cancel r 1) := by
    ext i; simp
  have hy : y =
      (y ∘ Fin.cast (Nat.add_sub_cancel r 1).symm) ∘ Fin.cast (Nat.add_sub_cancel r 1) := by
    ext i; simp
  conv_lhs => rw [hx, hy]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
  have hstep := partialTraceTail_one_projFactorF_mul_transpose hsym hE hr1 hrd
    (x ∘ Fin.cast (Nat.add_sub_cancel r 1).symm)
    (y ∘ Fin.cast (Nat.add_sub_cancel r 1).symm)
  change (projNorm E (r + 1))⁻¹ *
      partialTraceTail 1 (projFactorF E (r + 1) * (projFactorF E (r + 1))ᵀ)
        ((x ∘ Fin.cast (Nat.add_sub_cancel r 1).symm) ∘ Fin.cast (Nat.add_sub_cancel r 1))
        ((y ∘ Fin.cast (Nat.add_sub_cancel r 1).symm) ∘ Fin.cast (Nat.add_sub_cancel r 1)) = _
  rw [hstep, hG_had]
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hscalar]
  rfl

/-- **Theorem 3.4 (`\label{thm:compatible-projections}`)**: for all integers $r$ and $t$ with
$0 \le r \le t \le d$,
$\mathrm{Tr}_{t - r}(\mathsf{P}_t) = \frac{m_t}{m_r}\,\mathsf{P}_r$. -/
theorem partialTraceTail_projMatrix {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r t : ℕ} (hrt : r ≤ t) (htd : t ≤ d) :
    partialTraceTail (t - r) (projMatrix E t) =
      ((AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) : ℝ) /
        (AssociationScheme.multiplicity (E ⟨r, by omega⟩) : ℝ)) •
        (projMatrix E r).submatrix
          (Equiv.arrowCongr (finCongr (Nat.sub_sub_self hrt)) (Equiv.refl X))
          (Equiv.arrowCongr (finCongr (Nat.sub_sub_self hrt)) (Equiv.refl X)) := by
  induction t with
  | zero =>
    obtain rfl : r = 0 := by omega
    ext x y
    have hm0 : AssociationScheme.multiplicity (E 0) = 1 := hE.multiplicity_j₀
    simp [hm0, Equiv.arrowCongr]
  | succ u ih =>
    rcases eq_or_lt_of_le hrt with rfl | hru_lt
    · have hm_ne : (AssociationScheme.multiplicity (E ⟨u + 1, by omega⟩) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hE.multiplicity_pos ⟨u + 1, by omega⟩).ne'
      rw [div_self hm_ne, one_smul]
      exact partialTraceTail_of_eq_zero (Nat.sub_self (u + 1)) (projMatrix E (u + 1))
    · have hru : r ≤ u := Nat.lt_succ_iff.mp hru_lt
      rcases Nat.eq_zero_or_pos u with rfl | hu1
      · obtain rfl : r = 0 := by omega
        ext x y
        have htr := partialTraceTail_self_apply (projMatrix E 1) x y
        have hm0 : AssociationScheme.multiplicity (E 0) = 1 := hE.multiplicity_j₀
        have htr1 := trace_projMatrix_eq_multiplicity hsym hQ htd
        let x' : Fin 0 → X := Equiv.arrowCongr (finCongr (Nat.sub_sub_self hrt)) (Equiv.refl X) x
        let y' : Fin 0 → X := Equiv.arrowCongr (finCongr (Nat.sub_sub_self hrt)) (Equiv.refl X) y
        have hxy : x' = y' := Subsingleton.elim _ _
        change partialTraceTail 1 (projMatrix E 1) x y =
          ((AssociationScheme.multiplicity (E ⟨1, by omega⟩) : ℝ) /
            (AssociationScheme.multiplicity (E 0) : ℝ)) * projMatrix E 0 x' y'
        rw [htr, htr1, hm0, projMatrix_zero, hxy, Matrix.one_apply_eq]
        norm_num
      · have hstep1 := partialTraceTail_one_projMatrix hsym hQ hu1 htd
        have hstep_ih := ih hru (by omega)
        ext x y
        let c0 : Fin (u + 1 - 1 - (u - r)) → Fin (u + 1 - (u + 1 - r)) :=
          Fin.cast (by omega)
        have hsub_eq : u + 1 - r = (u - r) + 1 := by omega
        have hiter := partialTraceTail_partialTraceTail (a := u - r) (b := 1) (t := u + 1)
          (by omega) (projMatrix E (u + 1)) (x ∘ c0) (y ∘ c0)
        have hiter_lhs :
            partialTraceTail ((u - r) + 1) (projMatrix E (u + 1))
              ((x ∘ c0) ∘ Fin.cast (by omega : u + 1 - ((u - r) + 1) = u + 1 - 1 - (u - r)))
              ((y ∘ c0) ∘ Fin.cast (by omega : u + 1 - ((u - r) + 1) = u + 1 - 1 - (u - r))) =
            partialTraceTail (u + 1 - r) (projMatrix E (u + 1)) x y := by
          have hc : ((x ∘ c0) ∘ Fin.cast
              (by omega : u + 1 - ((u - r) + 1) = u + 1 - 1 - (u - r))) =
              x ∘ Fin.cast (by omega : u + 1 - ((u - r) + 1) = u + 1 - (u + 1 - r)) := by
            ext i; rfl
          have hc' : ((y ∘ c0) ∘ Fin.cast
              (by omega : u + 1 - ((u - r) + 1) = u + 1 - 1 - (u - r))) =
              y ∘ Fin.cast (by omega : u + 1 - ((u - r) + 1) = u + 1 - (u + 1 - r)) := by
            ext i; rfl
          rw [hc, hc']
          exact partialTraceTail_congr_step hsub_eq.symm (projMatrix E (u + 1)) x y
        rw [← hiter_lhs, ← hiter, hstep1, partialTraceTail_smul,
          partialTraceTail_submatrix_finCongr]
        simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
        let c1 : Fin (u - (u - r)) → Fin (u + 1 - 1 - (u - r)) := Fin.cast (by omega)
        change ((AssociationScheme.multiplicity (E ⟨u + 1, by omega⟩) : ℝ) /
            (AssociationScheme.multiplicity (E ⟨u, by omega⟩) : ℝ)) *
            partialTraceTail (u - r) (projMatrix E u) ((x ∘ c0) ∘ c1) ((y ∘ c0) ∘ c1) = _
        rw [hstep_ih]
        simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
        have hmu_ne : (AssociationScheme.multiplicity (E ⟨u, by omega⟩) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hE.multiplicity_pos ⟨u, by omega⟩).ne'
        let c2 : Fin r → Fin (u - (u - r)) := Fin.cast (Nat.sub_sub_self hru).symm
        let c3 : Fin r → Fin (u + 1 - (u + 1 - r)) := Fin.cast (Nat.sub_sub_self hrt).symm
        have harg_x : ((x ∘ c0) ∘ c1) ∘ c2 = x ∘ c3 := by ext i; rfl
        have harg_y : ((y ∘ c0) ∘ c1) ∘ c2 = y ∘ c3 := by ext i; rfl
        change ((AssociationScheme.multiplicity (E ⟨u + 1, by omega⟩) : ℝ) /
            (AssociationScheme.multiplicity (E ⟨u, by omega⟩) : ℝ)) *
            (((AssociationScheme.multiplicity (E ⟨u, by omega⟩) : ℝ) /
              (AssociationScheme.multiplicity (E ⟨r, by omega⟩) : ℝ)) *
              projMatrix E r (((x ∘ c0) ∘ c1) ∘ c2) (((y ∘ c0) ∘ c1) ∘ c2)) =
          ((AssociationScheme.multiplicity (E ⟨u + 1, by omega⟩) : ℝ) /
            (AssociationScheme.multiplicity (E ⟨r, by omega⟩) : ℝ)) *
            projMatrix E r (x ∘ c3) (y ∘ c3)
        rw [harg_x, harg_y]
        field_simp [hmu_ne]

end CompatibleProjections

/-! ### Section 3.3: Lemma 3.5 (`lem:partial-trace-basic`) -/

section DensityMatrixMarginals

/-- **Lemma 3.5 (`\label{lem:partial-trace-basic}`)**: for finite sets $\mathfrak{X}, \mathfrak{Y}$
and $K \in \mathrm{Mat}_{\mathfrak{X} \times \mathfrak{Y}}(\mathbb{R})$, if $K$ is positive
semidefinite then $\mathrm{Tr}_{\mathfrak{Y}}(K)$ is positive semidefinite, and
$\mathrm{Tr}(\mathrm{Tr}_{\mathfrak{Y}}(K)) = \mathrm{Tr}(K)$. -/
theorem partialTraceRight_posSemidef_and_trace {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Matrix (X × Y) (X × Y) ℝ) :
    (K.PosSemidef → K.partialTraceRight.PosSemidef) ∧
      K.partialTraceRight.trace = K.trace :=
  ⟨fun hK ↦ hK.partialTraceRight, Matrix.trace_partialTraceRight K⟩

/-- Consequently, the partial trace of any density matrix is again a density matrix (line 555). -/
theorem isDensityMatrix_partialTraceRight {X Y : Type*} [Fintype X] [Fintype Y]
    {K : Matrix (X × Y) (X × Y) ℝ} (hK : K.IsDensityMatrix) :
    K.partialTraceRight.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨hK.posSemidef.partialTraceRight, (Matrix.trace_partialTraceRight K).trans hK.trace⟩

end DensityMatrixMarginals

end Papers.arxiv_2609_12573
