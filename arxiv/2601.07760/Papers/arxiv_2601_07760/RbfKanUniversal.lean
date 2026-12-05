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

public import Papers.arxiv_2601_07760.Architecture
public import Papers.arxiv_2601_07760.UniversalApproximation

import Mathlib.Topology.Order.ProjIcc

/-!
# Universal Approximation of RBF-KAN and Free-RBF-KAN Networks

This module formalizes Section 4.3 Corollary 4.6 (`\label{cor:rbf-kan}`, `arxiv.tex:391-400`)
of Chiu et al. (`arXiv:2601.07760v3`) across all layer and multilayer network architectures of
the paper:

* **Explicit Layer & Free-RBF-KAN Realization**: converting finite spans in `posShiftScaleSpan K`
  into shared-grid `RbfKanLayer`, multilayer `RbfKanNetwork` (with `posSmoothness`), per-edge
  `GeneralRbfKanNetwork`, Eq. (4) `ResidualRbfKanLayer`, unconstrained shared-grid
  `FreeRbfKanLayer`, and unconstrained per-edge `PerEdgeFreeRbfKanLayer` (`tanhCentroid`).
* **Corollary 4.6**: universal approximation on $[0, 1]^d$ (both pointwise
  and in the Banach-space supremum norm `‖f - g‖ < ε` on `C(Fin d → unitInterval, ℝ)`) for
  `gaussianKernel`, `genGaussianKernel a` ($a \neq 0$), and `matern52Kernel`.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2601_07760

/-! ### 1. Realization of `posShiftScaleSpan` by RBF-KAN and Free-RBF-KAN Layers -/

/-- Every function $g \in \mathrm{posShiftScaleSpan}(K)$ can be realized explicitly as a 1D RBF
expansion `rbf1D K w c σ` of some finite grid size $G \ge 1$ with strictly positive smoothness
parameters $\sigma_m > 0$. -/
theorem exists_rbf1D_of_mem_posShiftScaleSpan {K : ℝ → ℝ} {g : ℝ → ℝ}
    (hg : g ∈ posShiftScaleSpan K) :
    ∃ (G : ℕ) (w c σ' : Fin G → ℝ), 0 < G ∧ (∀ m, 0 < σ' m) ∧ g = rbf1D K w c σ' := by
  rw [posShiftScaleSpan_def] at hg
  induction hg using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨c₀, σ₀, hσ₀, rfl⟩
    refine ⟨1, fun _ ↦ 1, fun _ ↦ c₀, fun _ ↦ σ₀, Nat.one_pos, fun _ ↦ hσ₀, ?_⟩
    ext x
    simp [rbf1D_apply]
  | zero =>
    refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, Nat.one_pos, fun _ ↦ one_pos, ?_⟩
    ext x
    simp [rbf1D_apply]
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨G₁, w₁, c₁, σ₁, hG₁, hσ₁, rfl⟩
    rcases ih₂ with ⟨G₂, w₂, c₂, σ₂, _, hσ₂, rfl⟩
    refine ⟨G₁ + G₂, Fin.append w₁ w₂, Fin.append c₁ c₂, Fin.append σ₁ σ₂,
      Nat.add_pos_left hG₁ G₂, ?_, ?_⟩
    · intro m
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
      · simpa using hσ₁ i
      · simpa using hσ₂ j
    · ext x
      simp [rbf1D_apply, Pi.add_apply, Fin.sum_univ_add]
  | smul a g₀ _ ih =>
    rcases ih with ⟨G, w, c, σ₀, hG, hσ₀, rfl⟩
    refine ⟨G, fun m ↦ a * w m, c, σ₀, hG, hσ₀, ?_⟩
    ext x
    simp [rbf1D_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Zero-padding `rbf1D K w c σ` from width $G$ to width $N \ge G$ with default smoothness $1 > 0$
preserves pointwise evaluation and strict positivity of smoothness parameters. -/
private lemma exists_padded_rbf1D (K : ℝ → ℝ) {G N : ℕ} (hGN : G ≤ N)
    (w c σ : Fin G → ℝ) (hσ : ∀ m, 0 < σ m) :
    ∃ (w' c' σ' : Fin N → ℝ), (∀ n, 0 < σ' n) ∧ rbf1D K w' c' σ' = rbf1D K w c σ := by
  let w' : Fin N → ℝ := fun n ↦ if h : n.1 < G then w ⟨n.1, h⟩ else 0
  let c' : Fin N → ℝ := fun n ↦ if h : n.1 < G then c ⟨n.1, h⟩ else 0
  let σ' : Fin N → ℝ := fun n ↦ if h : n.1 < G then σ ⟨n.1, h⟩ else 1
  have hσ' (n : Fin N) : 0 < σ' n := by
    dsimp [σ']
    split_ifs with h
    · exact hσ ⟨n.1, h⟩
    · exact one_pos
  refine ⟨w', c', σ', hσ', ?_⟩
  ext x
  simp only [rbf1D_apply]
  have hsub :
      ∑ n ∈ Finset.univ.map (Fin.castLEEmb hGN),
        w' n * K ((x - c' n) / σ' n) =
      ∑ n : Fin N, w' n * K ((x - c' n) / σ' n) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_
    have hge : G ≤ n.1 := by
      by_contra hlt
      push Not at hlt
      exact hn (Finset.mem_map.mpr ⟨⟨n.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    have hnot : ¬ n.1 < G := not_lt.mpr hge
    simp [w', hnot]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change w' (Fin.castLE hGN m) * K ((x - c' (Fin.castLE hGN m)) / σ' (Fin.castLE hGN m)) = _
  simp [w', c', σ', m.2]

/-- Zero-padding an `RbfKanLayer` from grid width $G$ to width $N \ge G$. -/
private lemma exists_padded_rbfKanLayer (K : ℝ → ℝ) {d_in d_out G N : ℕ} (hGN : G ≤ N)
    (L : RbfKanLayer d_in d_out G) (hσ : ∀ m, 0 < L.σ m) :
    ∃ L' : RbfKanLayer d_in d_out N,
      (∀ n, 0 < L'.σ n) ∧ L'.eval K = L.eval K := by
  let L' : RbfKanLayer d_in d_out N :=
    { w := fun j i n ↦ if h : n.1 < G then L.w j i ⟨n.1, h⟩ else 0
      c := fun n ↦ if h : n.1 < G then L.c ⟨n.1, h⟩ else 0
      σ := fun n ↦ if h : n.1 < G then L.σ ⟨n.1, h⟩ else 1 }
  refine ⟨L', fun n ↦ ?_, ?_⟩
  · dsimp [L']
    split_ifs with h
    · exact hσ ⟨n.1, h⟩
    · exact one_pos
  · ext x j
    simp only [RbfKanLayer.eval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub :
        ∑ n ∈ Finset.univ.map (Fin.castLEEmb hGN),
          L'.w j i n * K ((x i - L'.c n) / L'.σ n) =
        ∑ n : Fin N, L'.w j i n * K ((x i - L'.c n) / L'.σ n) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_
      have hge : G ≤ n.1 := by
        by_contra hlt
        push Not at hlt
        exact hn (Finset.mem_map.mpr ⟨⟨n.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      have hnot : ¬ n.1 < G := not_lt.mpr hge
      simp [L', hnot]
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change L'.w j i (Fin.castLE hGN m) *
      K ((x i - L'.c (Fin.castLE hGN m)) / L'.σ (Fin.castLE hGN m)) = _
    simp [L', m.2]

/-- Any matrix of per-edge 1D RBF functions $h_{j, i} \in \mathrm{posShiftScaleSpan}(K)$ can be
realized simultaneously by a single shared-centroid, shared-smoothness `RbfKanLayer d_in d_out N`
with $N \ge 1$ and strictly positive smoothness parameters $\sigma_n > 0$. -/
theorem exists_rbfKanLayer_of_mem_posShiftScaleSpan {d_in d_out : ℕ} {K : ℝ → ℝ}
    {h : Fin d_out → Fin d_in → ℝ → ℝ}
    (hh : ∀ j i, h j i ∈ posShiftScaleSpan K) :
    ∃ (N : ℕ) (L : RbfKanLayer d_in d_out N),
      0 < N ∧ (∀ n, 0 < L.σ n) ∧
      ∀ (x : Fin d_in → ℝ) (j : Fin d_out),
        L.eval K x j = ∑ i : Fin d_in, h j i (x i) := by
  choose G w c σ hG hσ heq using fun (p : Fin d_out × Fin d_in) ↦
    exists_rbf1D_of_mem_posShiftScaleSpan (hh p.1 p.2)
  let G_max : ℕ := ∑ p : Fin d_out × Fin d_in, G p + 1
  have hG_le (p : Fin d_out × Fin d_in) : G p ≤ G_max :=
    (Finset.single_le_sum (fun q _ ↦ Nat.zero_le (G q)) (Finset.mem_univ p)).trans
      (Nat.le_add_right _ 1)
  choose w' c' σ' hσ' heq' using fun (p : Fin d_out × Fin d_in) ↦
    exists_padded_rbf1D K (hG_le p) (w p) (c p) (σ p) (hσ p)
  let E := (Fin d_out × Fin d_in) × Fin G_max
  let e : E ≃ Fin ((d_out * d_in) * G_max) :=
    (Equiv.prodCongrLeft fun _ ↦ finProdFinEquiv).trans finProdFinEquiv
  let N : ℕ := (d_out * d_in) * G_max + 1
  let L : RbfKanLayer d_in d_out N :=
    { w := fun j i n ↦
        if hn : n.1 < (d_out * d_in) * G_max then
          let p := e.symm ⟨n.1, hn⟩
          if p.1 = (j, i) then w' (j, i) p.2 else 0
        else 0
      c := fun n ↦
        if hn : n.1 < (d_out * d_in) * G_max then
          let p := e.symm ⟨n.1, hn⟩
          c' p.1 p.2
        else 0
      σ := fun n ↦
        if hn : n.1 < (d_out * d_in) * G_max then
          let p := e.symm ⟨n.1, hn⟩
          σ' p.1 p.2
        else 1 }
  refine ⟨N, L, Nat.succ_pos _, fun n ↦ ?_, fun x j ↦ ?_⟩
  · dsimp [L]
    split_ifs with hn
    · exact hσ' _ _
    · exact one_pos
  · simp only [RbfKanLayer.eval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heq (j, i), ← heq' (j, i), rbf1D_apply]
    let emb : Fin G_max ↪ Fin N :=
      { toFun := fun m ↦ Fin.castLT (e ((j, i), m))
          (Nat.lt_succ_of_lt (e ((j, i), m)).2)
        inj' := fun m₁ m₂ hm ↦ by
          have hval : (e ((j, i), m₁)).1 = (e ((j, i), m₂)).1 :=
            congrArg (fun z : Fin N ↦ z.1) hm
          exact (Prod.mk.inj (e.injective (Fin.ext hval))).2 }
    have hsub :
        ∑ n ∈ Finset.univ.map emb,
          L.w j i n * K ((x i - L.c n) / L.σ n) =
        ∑ n : Fin N, L.w j i n * K ((x i - L.c n) / L.σ n) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_
      dsimp [L]
      split_ifs with hlt heq_p
      · exfalso
        apply hn
        rw [Finset.mem_map]
        refine ⟨(e.symm ⟨n.1, hlt⟩).2, Finset.mem_univ _, Fin.ext ?_⟩
        change (e ((j, i), (e.symm ⟨n.1, hlt⟩).2)).1 = n.1
        have happly : e (e.symm ⟨n.1, hlt⟩) = ⟨n.1, hlt⟩ := e.apply_symm_apply _
        have hpair : ((j, i), (e.symm ⟨n.1, hlt⟩).2) = e.symm ⟨n.1, hlt⟩ := by
          ext <;> simp [heq_p]
        rw [hpair, happly]
      · simp
      · simp
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlt : (emb m).1 < (d_out * d_in) * G_max := (e ((j, i), m)).2
    have hsymm : e.symm ⟨(emb m).1, hlt⟩ = ((j, i), m) := by
      have : (⟨(emb m).1, hlt⟩ : Fin ((d_out * d_in) * G_max)) = e ((j, i), m) := rfl
      rw [this, e.symm_apply_apply]
    dsimp [L]
    simp [hlt, hsymm]

/-- Every `RbfKanLayer d_in d_out N` with strictly positive smoothness parameters $\sigma_n > 0$
can be realized as `F.toRbfKanLayer` for an unconstrained `FreeRbfKanLayer d_in d_out N` with
symmetric domain bounds $x_l = -r < r = x_r$ ($r > 0$). -/
theorem exists_freeRbfKanLayer_of_rbfKanLayer {d_in d_out N : ℕ}
    (L : RbfKanLayer d_in d_out N) (hσ : ∀ n, 0 < L.σ n) :
    ∃ (r : ℝ) (F : FreeRbfKanLayer d_in d_out N),
      0 < r ∧ F.x_l = -r ∧ F.x_r = r ∧ F.toRbfKanLayer = L ∧ F.eval = L.eval := by
  let r : ℝ := (∑ n : Fin N, |L.c n|) + 1
  have hr_pos : 0 < r :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  have hc_mem (n : Fin N) : L.c n ∈ Ioo (-r) r := by
    have hle : |L.c n| ≤ ∑ m : Fin N, |L.c m| :=
      Finset.single_le_sum (fun m _ ↦ abs_nonneg (L.c m)) (Finset.mem_univ n)
    have hlt : |L.c n| < r := by dsimp [r]; linarith
    exact abs_lt.mp hlt
  let F : FreeRbfKanLayer d_in d_out N := L.toFreeRbfKanLayer (-r) r
  have hto : F.toRbfKanLayer = L := L.toRbfKanLayer_toFreeRbfKanLayer hc_mem hσ
  refine ⟨r, F, hr_pos, by simp [F], by simp [F], hto, ?_⟩
  ext K x j
  rw [FreeRbfKanLayer.eval_def, hto]

/-- Every per-edge `GeneralRbfKanLayer` with $\sigma_{j,i,n} > 0$ can be realized as
`F.toGeneralRbfKanLayer` for an unconstrained `PerEdgeFreeRbfKanLayer` (`\rho = \tanh`) with
symmetric bounds $x_l = -r < r = x_r$ ($r > 0$). -/
theorem exists_perEdgeFreeRbfKanLayer_of_generalRbfKanLayer {d_in d_out N : ℕ}
    (M : GeneralRbfKanLayer d_in d_out N) (hσ : ∀ j i n, 0 < M.σ j i n) :
    ∃ (r : ℝ) (F : PerEdgeFreeRbfKanLayer d_in d_out N),
      0 < r ∧ F.x_l = -r ∧ F.x_r = r ∧ F.toGeneralRbfKanLayer = M ∧ F.eval = M.eval := by
  let r : ℝ := (∑ j : Fin d_out, ∑ i : Fin d_in, ∑ n : Fin N, |M.c j i n|) + 1
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  have hc_mem (j : Fin d_out) (i : Fin d_in) (n : Fin N) : M.c j i n ∈ Ioo (-r) r := by
    have h1 : |M.c j i n| ≤ ∑ m : Fin N, |M.c j i m| :=
      Finset.single_le_sum (fun m _ ↦ abs_nonneg (M.c j i m)) (Finset.mem_univ n)
    have h2 : ∑ m : Fin N, |M.c j i m| ≤ ∑ i' : Fin d_in, ∑ m : Fin N, |M.c j i' m| :=
      Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg (M.c j i' m)) (Finset.mem_univ i)
    have h3 : ∑ i' : Fin d_in, ∑ m : Fin N, |M.c j i' m| ≤
        ∑ j' : Fin d_out, ∑ i' : Fin d_in, ∑ m : Fin N, |M.c j' i' m| :=
      Finset.single_le_sum
        (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦
          Finset.sum_nonneg fun m _ ↦ abs_nonneg (M.c j' i' m))
        (Finset.mem_univ j)
    have hlt : |M.c j i n| < r := by dsimp [r]; linarith
    exact abs_lt.mp hlt
  obtain ⟨F, ⟨hxl, hxr, hto⟩, _⟩ :=
    exists_perEdgeFreeRbfKanLayer_eq_of_mem_Ioo_of_pos (by linarith : -r < r) M hc_mem hσ
  refine ⟨r, F, hr_pos, hxl, hxr, hto, ?_⟩
  ext K x j
  rw [PerEdgeFreeRbfKanLayer.eval_def, hto]

/-! ### 2. General Even Non-Polynomial RBF-KAN and Free-RBF-KAN Universal Approximation -/

/-- **Universal Approximation Theorem for Two-Layer Shared-Grid RBF-KAN Layers**:
for any continuous, even, non-polynomial kernel $K : \mathbb{R} \to \mathbb{R}$, any continuous
target function $f : [0, 1]^d \to \mathbb{R}$, and any $\varepsilon > 0$, there exist grid sizes
$G_1, G_2 \ge 1$ and two shared-grid `RbfKanLayer` layers with strictly positive smoothness
parameters uniformly approximating $f$ on $[0, 1]^d$ within $\varepsilon$. -/
theorem exists_rbfKanLayer_uniform_approx_of_even_of_not_polynomial {d : ℕ} {K : ℝ → ℝ}
    (hK : Continuous K) (heven : ∀ t : ℝ, K (-t) = K t)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (L₁ : RbfKanLayer d (2 * d + 1) G₁)
      (L₂ : RbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ (∀ n, 0 < L₁.σ n) ∧ (∀ n, 0 < L₂.σ n) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - L₂.eval K (L₁.eval K x) 0| < ε := by
  obtain ⟨Φ_hat, φ_hat, hΦ_hat, hφ_hat, happrox⟩ :=
    exists_npKan_uniform_approx hK hnp hf hε
  have hΦ_pos (q : Fin (2 * d + 1)) : Φ_hat q ∈ posShiftScaleSpan K := by
    rw [posShiftScaleSpan_eq_shiftScaleSpan_of_even heven]; exact hΦ_hat q
  have hφ_pos (q : Fin (2 * d + 1)) (p : Fin d) : φ_hat q p ∈ posShiftScaleSpan K := by
    rw [posShiftScaleSpan_eq_shiftScaleSpan_of_even heven]; exact hφ_hat q p
  obtain ⟨G₁, L₁, hG₁, hσ₁, hL₁⟩ := exists_rbfKanLayer_of_mem_posShiftScaleSpan hφ_pos
  obtain ⟨G₂, L₂, hG₂, hσ₂, hL₂⟩ :=
    exists_rbfKanLayer_of_mem_posShiftScaleSpan (d_out := 1) (d_in := 2 * d + 1)
      (h := fun _ q ↦ Φ_hat q) (fun _ q ↦ hΦ_pos q)
  refine ⟨G₁, G₂, L₁, L₂, hG₁, hG₂, hσ₁, hσ₂, fun x hx ↦ ?_⟩
  have heval : L₂.eval K (L₁.eval K x) 0 =
      ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (x p)) := by
    rw [hL₂ (L₁.eval K x) 0]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hL₁ x q]
  rw [heval]
  exact happrox x hx

/-- **Universal Approximation Theorem for Two-Layer Free-RBF-KAN Layers**:
for any continuous, even, non-polynomial kernel $K : \mathbb{R} \to \mathbb{R}$, any continuous
target function $f : [0, 1]^d \to \mathbb{R}$, and any $\varepsilon > 0$, there exist grid sizes
$G_1, G_2 \ge 1$ and two unconstrained `FreeRbfKanLayer` layers uniformly approximating $f$ on
$[0, 1]^d$ within $\varepsilon$. -/
theorem exists_freeRbfKanLayer_uniform_approx_of_even_of_not_polynomial {d : ℕ} {K : ℝ → ℝ}
    (hK : Continuous K) (heven : ∀ t : ℝ, K (-t) = K t)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : FreeRbfKanLayer d (2 * d + 1) G₁)
      (F₂ : FreeRbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - F₂.eval K (F₁.eval K x) 0| < ε := by
  obtain ⟨G₁, G₂, L₁, L₂, hG₁, hG₂, hσ₁, hσ₂, happrox⟩ :=
    exists_rbfKanLayer_uniform_approx_of_even_of_not_polynomial hK heven hnp hf hε
  obtain ⟨r₁, F₁, hr₁, hxl₁, hxr₁, _, hev₁⟩ := exists_freeRbfKanLayer_of_rbfKanLayer L₁ hσ₁
  obtain ⟨r₂, F₂, hr₂, hxl₂, hxr₂, _, hev₂⟩ := exists_freeRbfKanLayer_of_rbfKanLayer L₂ hσ₂
  refine ⟨G₁, G₂, F₁, F₂, hG₁, hG₂, by linarith, by linarith, fun x hx ↦ ?_⟩
  rw [hev₁, hev₂]
  exact happrox x hx

/-! ### 3. Section 4.3 Corollary 4.6 -/

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Superposition Form)**:
for the Gaussian RBF kernel `gaussianKernel`, every continuous function $f : [0, 1]^d \to
\mathbb{R}$ can be uniformly approximated on $[0, 1]^d$ within $\varepsilon > 0$ by a
Kolmogorov–Arnold superposition over `posShiftScaleSpan gaussianKernel`. -/
theorem exists_gaussian_npKan_uniform_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ posShiftScaleSpan gaussianKernel) ∧
      (∀ q p, φ_hat q p ∈ posShiftScaleSpan gaussianKernel) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (x p))| < ε := by
  rw [posShiftScaleSpan_eq_shiftScaleSpan_of_even gaussianKernel_even]
  exact exists_npKan_uniform_approx continuous_gaussianKernel
    not_exists_polynomial_eq_gaussianKernel hf hε

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Shared-Grid Layer Form)**:
universal approximation of any continuous function on $[0, 1]^d$ by a two-layer Gaussian
`RbfKanLayer` composition with strictly positive smoothness parameters. -/
theorem exists_gaussian_rbfKanLayer_uniform_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (L₁ : RbfKanLayer d (2 * d + 1) G₁)
      (L₂ : RbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ (∀ n, 0 < L₁.σ n) ∧ (∀ n, 0 < L₂.σ n) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - L₂.eval gaussianKernel (L₁.eval gaussianKernel x) 0| < ε :=
  exists_rbfKanLayer_uniform_approx_of_even_of_not_polynomial continuous_gaussianKernel
    gaussianKernel_even not_exists_polynomial_eq_gaussianKernel hf hε

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Multilayer `RbfKanNetwork` Form with Positive
Smoothness)**:
for every continuous function $f : [0, 1]^d \to \mathbb{R}$ and every $\varepsilon > 0$, there
exist a uniform grid size $N \ge 1$ and a two-layer `RbfKanNetwork [d, 2 * d + 1, 1] N` with
strictly positive smoothness parameters (`net.posSmoothness`) uniformly approximating $f$ on
$[0, 1]^d$ within $\varepsilon$. -/
theorem exists_gaussian_rbfKanNetwork_uniform_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : RbfKanNetwork [d, 2 * d + 1, 1] N),
      0 < N ∧ net.posSmoothness ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - net.eval gaussianKernel x ⟨0, Nat.one_pos⟩| < ε := by
  obtain ⟨G₁, G₂, L₁, L₂, hG₁, _, hσ₁, hσ₂, happrox⟩ :=
    exists_gaussian_rbfKanLayer_uniform_approx hf hε
  let N : ℕ := max G₁ G₂
  have hN : 0 < N := lt_of_lt_of_le hG₁ (le_max_left G₁ G₂)
  obtain ⟨L₁', hσ₁', hL₁'⟩ :=
    exists_padded_rbfKanLayer gaussianKernel (le_max_left G₁ G₂) L₁ hσ₁
  obtain ⟨L₂', hσ₂', hL₂'⟩ :=
    exists_padded_rbfKanLayer gaussianKernel (le_max_right G₁ G₂) L₂ hσ₂
  refine ⟨N, RbfKanNetwork.twoLayer L₁' L₂', hN, ?_, fun x hx ↦ ?_⟩
  · rw [RbfKanNetwork.posSmoothness_twoLayer]
    exact ⟨hσ₁', hσ₂'⟩
  · rw [RbfKanNetwork.eval_twoLayer, hL₂', hL₁']
    exact happrox x hx

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Banach-Space Supremum Norm Form on
`C(Fin d → unitInterval, ℝ)`)**:
for every $f \in C([0, 1]^d)$ and $\varepsilon > 0$, there exist $N \ge 1$ and a Gaussian
`RbfKanNetwork [d, 2 * d + 1, 1] N` with `net.posSmoothness` whose induced map
$g \in C([0, 1]^d)$ satisfies $\|f - g\|_{C([0,1]^d)} < \varepsilon$. -/
theorem exists_gaussian_rbfKanNetwork_norm_sub_lt {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : RbfKanNetwork [d, 2 * d + 1, 1] N) (g : C(Fin d → unitInterval, ℝ)),
      0 < N ∧ net.posSmoothness ∧
      (∀ y : Fin d → unitInterval,
        g y = net.eval gaussianKernel (fun p ↦ (y p : ℝ)) ⟨0, Nat.one_pos⟩) ∧
      ‖f - g‖ < ε := by
  let ext_f : (Fin d → ℝ) → ℝ := fun x ↦ f (fun p ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x p))
  have hext_cont : Continuous ext_f :=
    f.continuous.comp (continuous_pi fun p ↦ continuous_projIcc.comp (continuous_apply p))
  obtain ⟨N, net, hN, hpos, happrox⟩ :=
    exists_gaussian_rbfKanNetwork_uniform_approx hext_cont.continuousOn hε
  have hnet_cont : Continuous (net.eval gaussianKernel) :=
    (contDiff_rbfKanNetwork_eval (n := 0) net (contDiff_gaussianKernel (n := 0))).continuous
  have hg_cont : Continuous (fun y : Fin d → unitInterval ↦
      net.eval gaussianKernel (fun p ↦ (y p : ℝ)) ⟨0, Nat.one_pos⟩) :=
    (continuous_apply _).comp
      (hnet_cont.comp (continuous_pi fun p ↦ continuous_subtype_val.comp (continuous_apply p)))
  let g : C(Fin d → unitInterval, ℝ) :=
    ⟨fun y ↦ net.eval gaussianKernel (fun p ↦ (y p : ℝ)) ⟨0, Nat.one_pos⟩, hg_cont⟩
  refine ⟨N, net, g, hN, hpos, fun _ ↦ rfl, ?_⟩
  rw [ContinuousMap.norm_lt_iff (f - g) hε]
  intro y
  have hy_eq : ext_f (fun p ↦ (y p : ℝ)) = f y := by
    dsimp [ext_f]
    congr 1
    ext p
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (y p).2)
  have h1 := happrox (fun p ↦ (y p : ℝ)) (fun p ↦ (y p).2)
  rw [hy_eq] at h1
  simpa [g, Real.norm_eq_abs] using h1

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Per-Edge `GeneralRbfKanNetwork` Form)**:
universal approximation on $[0, 1]^d$ by a two-layer per-edge Gaussian `GeneralRbfKanNetwork` with
strictly positive smoothness parameters (`net.posSmoothness`). -/
theorem exists_gaussian_generalRbfKanNetwork_uniform_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : GeneralRbfKanNetwork [d, 2 * d + 1, 1] N),
      0 < N ∧ net.posSmoothness ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - net.eval gaussianKernel x ⟨0, Nat.one_pos⟩| < ε := by
  obtain ⟨N, net, hN, hpos, happrox⟩ := exists_gaussian_rbfKanNetwork_uniform_approx hf hε
  refine ⟨N, net.toGeneralRbfKanNetwork, hN, net.posSmoothness_toGeneralRbfKanNetwork hpos,
    fun x hx ↦ ?_⟩
  have hev := congrFun (net.eval_toGeneralRbfKanNetwork gaussianKernel x) ⟨0, Nat.one_pos⟩
  rw [hev]
  exact happrox x hx

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Eq. (4) Residual SiLU Layer Form)**:
universal approximation on $[0, 1]^d$ by a two-layer Gaussian `ResidualRbfKanLayer` composition. -/
theorem exists_gaussian_residualRbfKanLayer_uniform_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (R₁ : ResidualRbfKanLayer d (2 * d + 1) G₁)
      (R₂ : ResidualRbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ (∀ n, 0 < R₁.σ n) ∧ (∀ n, 0 < R₂.σ n) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - R₂.eval gaussianKernel (R₁.eval gaussianKernel x) 0| < ε := by
  obtain ⟨G₁, G₂, L₁, L₂, hG₁, hG₂, hσ₁, hσ₂, happrox⟩ :=
    exists_gaussian_rbfKanLayer_uniform_approx hf hε
  let R₁ : ResidualRbfKanLayer d (2 * d + 1) G₁ :=
    { toRbfKanLayer := L₁, wB := 0, wS := fun _ _ ↦ 1 }
  let R₂ : ResidualRbfKanLayer (2 * d + 1) 1 G₂ :=
    { toRbfKanLayer := L₂, wB := 0, wS := fun _ _ ↦ 1 }
  have hR₁ (y : Fin d → ℝ) : R₁.eval gaussianKernel y = L₁.eval gaussianKernel y := by
    ext j; simp [R₁]
  have hR₂ (z : Fin (2 * d + 1) → ℝ) : R₂.eval gaussianKernel z = L₂.eval gaussianKernel z := by
    ext j; simp [R₂]
  refine ⟨G₁, G₂, R₁, R₂, hG₁, hG₂, hσ₁, hσ₂, fun x hx ↦ ?_⟩
  rw [hR₁, hR₂]
  exact happrox x hx

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Unconstrained Shared-Grid `FreeRbfKanLayer` Form)**:
universal approximation on $[0, 1]^d$ by a two-layer unconstrained Gaussian `FreeRbfKanLayer`
network. -/
theorem exists_gaussian_freeRbfKanLayer_uniform_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : FreeRbfKanLayer d (2 * d + 1) G₁)
      (F₂ : FreeRbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - F₂.eval gaussianKernel (F₁.eval gaussianKernel x) 0| < ε :=
  exists_freeRbfKanLayer_uniform_approx_of_even_of_not_polynomial continuous_gaussianKernel
    gaussianKernel_even not_exists_polynomial_eq_gaussianKernel hf hε

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Unconstrained Per-Edge `PerEdgeFreeRbfKanLayer` Form
with $\rho = \tanh$)**:
universal approximation on $[0, 1]^d$ by a two-layer unconstrained per-edge Gaussian
`PerEdgeFreeRbfKanLayer` network matching Table 1 and Section 4.1
(`arxiv.tex:255-265`). -/
theorem exists_gaussian_perEdgeFreeRbfKanLayer_uniform_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : PerEdgeFreeRbfKanLayer d (2 * d + 1) G₁)
      (F₂ : PerEdgeFreeRbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - F₂.eval gaussianKernel (F₁.eval gaussianKernel x) 0| < ε := by
  obtain ⟨G₁, G₂, L₁, L₂, hG₁, hG₂, hσ₁, hσ₂, happrox⟩ :=
    exists_gaussian_rbfKanLayer_uniform_approx hf hε
  obtain ⟨r₁, F₁, hr₁, hxl₁, hxr₁, _, hev₁⟩ :=
    exists_perEdgeFreeRbfKanLayer_of_generalRbfKanLayer L₁.toGeneralRbfKanLayer
      (fun j i n ↦ by simpa using hσ₁ n)
  obtain ⟨r₂, F₂, hr₂, hxl₂, hxr₂, _, hev₂⟩ :=
    exists_perEdgeFreeRbfKanLayer_of_generalRbfKanLayer L₂.toGeneralRbfKanLayer
      (fun j i n ↦ by simpa using hσ₂ n)
  refine ⟨G₁, G₂, F₁, F₂, hG₁, hG₂, by linarith, by linarith, fun x hx ↦ ?_⟩
  rw [hev₁, hev₂, RbfKanLayer.eval_toGeneralRbfKanLayer, RbfKanLayer.eval_toGeneralRbfKanLayer]
  exact happrox x hx

/-- **Universal Approximation for Generalized Gaussian Free-RBF-KAN Networks**
(`arxiv.tex` Section 4 Eq. (3) with general nonzero exponent parameter
$a \neq 0$, covering both standard decaying $a = -1$ and printed positive $a > 0$). -/
theorem exists_genGaussian_freeRbfKanLayer_uniform_approx {d : ℕ} {a : ℝ} (ha : a ≠ 0)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : FreeRbfKanLayer d (2 * d + 1) G₁)
      (F₂ : FreeRbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - F₂.eval (genGaussianKernel a) (F₁.eval (genGaussianKernel a) x) 0| < ε :=
  exists_freeRbfKanLayer_uniform_approx_of_even_of_not_polynomial
    (continuous_genGaussianKernel a)
    (genGaussianKernel_even a)
    (not_exists_polynomial_eq_genGaussianKernel ha) hf hε

/-- **Universal Approximation for Matérn $\nu = 5/2$ Free-RBF-KAN Networks**:
since `matern52Kernel` is $C^3$, even, and non-polynomial, two-layer Matérn $\nu = 5/2$
Free-RBF-KAN networks uniformly approximate every continuous function on $[0, 1]^d$. -/
theorem exists_matern52_freeRbfKanLayer_approx {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : FreeRbfKanLayer d (2 * d + 1) G₁)
      (F₂ : FreeRbfKanLayer (2 * d + 1) 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - F₂.eval matern52Kernel (F₁.eval matern52Kernel x) 0| < ε :=
  exists_freeRbfKanLayer_uniform_approx_of_even_of_not_polynomial
    continuous_matern52Kernel matern52Kernel_even not_exists_polynomial_eq_matern52Kernel hf hε

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Banach-Space Per-Edge `GeneralRbfKanNetwork` Form)**:
universal approximation in `C(Fin d → unitInterval, ℝ)` under `‖f - g‖ < ε` by a two-layer
per-edge Gaussian `GeneralRbfKanNetwork` with strictly positive smoothness parameters. -/
theorem exists_gaussian_generalRbfKanNetwork_norm_sub_lt {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : GeneralRbfKanNetwork [d, 2 * d + 1, 1] N)
      (g : C(Fin d → unitInterval, ℝ)),
      0 < N ∧ net.posSmoothness ∧
      (∀ y : Fin d → unitInterval,
        g y = net.eval gaussianKernel (fun p ↦ (y p : ℝ)) ⟨0, Nat.one_pos⟩) ∧
      ‖f - g‖ < ε := by
  obtain ⟨N, net, g, hN, hpos, hg, hnorm⟩ :=
    exists_gaussian_rbfKanNetwork_norm_sub_lt f hε
  refine ⟨N, net.toGeneralRbfKanNetwork, g, hN, net.posSmoothness_toGeneralRbfKanNetwork hpos,
    fun y ↦ ?_, hnorm⟩
  rw [hg y]
  exact (congrFun (net.eval_toGeneralRbfKanNetwork gaussianKernel (fun p ↦ (y p : ℝ)))
    ⟨0, Nat.one_pos⟩).symm

/-- **Corollary 4.6 (`\label{cor:rbf-kan}`, Banach-Space Unconstrained `PerEdgeFreeRbfKanLayer`
Form with $\rho = \tanh$)**:
universal approximation in `C(Fin d → unitInterval, ℝ)` under `‖f - g‖ < ε` by a two-layer
unconstrained per-edge Gaussian `PerEdgeFreeRbfKanLayer` network. -/
theorem exists_gaussian_perEdgeFreeRbfKanLayer_norm_sub_lt {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : PerEdgeFreeRbfKanLayer d (2 * d + 1) G₁)
      (F₂ : PerEdgeFreeRbfKanLayer (2 * d + 1) 1 G₂)
      (g : C(Fin d → unitInterval, ℝ)),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      (∀ y : Fin d → unitInterval,
        g y = F₂.eval gaussianKernel (F₁.eval gaussianKernel (fun p ↦ (y p : ℝ))) 0) ∧
      ‖f - g‖ < ε := by
  let ext_f : (Fin d → ℝ) → ℝ := fun x ↦ f (fun p ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x p))
  have hext_cont : Continuous ext_f :=
    f.continuous.comp (continuous_pi fun p ↦ continuous_projIcc.comp (continuous_apply p))
  obtain ⟨G₁, G₂, F₁, F₂, hG₁, hG₂, h1, h2, happrox⟩ :=
    exists_gaussian_perEdgeFreeRbfKanLayer_uniform_approx hext_cont.continuousOn hε
  have hF₁ : Continuous (F₁.eval gaussianKernel) :=
    (contDiff_perEdgeFreeRbfKanLayer_eval (n := 0) F₁ (contDiff_gaussianKernel (n := 0))).continuous
  have hF₂ : Continuous (F₂.eval gaussianKernel) :=
    (contDiff_perEdgeFreeRbfKanLayer_eval (n := 0) F₂ (contDiff_gaussianKernel (n := 0))).continuous
  have hg_cont : Continuous (fun y : Fin d → unitInterval ↦
      F₂.eval gaussianKernel (F₁.eval gaussianKernel (fun p ↦ (y p : ℝ))) 0) :=
    (continuous_apply 0).comp
      (hF₂.comp (hF₁.comp (continuous_pi fun p ↦ continuous_subtype_val.comp (continuous_apply p))))
  let g : C(Fin d → unitInterval, ℝ) :=
    ⟨fun y ↦ F₂.eval gaussianKernel (F₁.eval gaussianKernel (fun p ↦ (y p : ℝ))) 0, hg_cont⟩
  refine ⟨G₁, G₂, F₁, F₂, g, hG₁, hG₂, h1, h2, fun _ ↦ rfl, ?_⟩
  rw [ContinuousMap.norm_lt_iff (f - g) hε]
  intro y
  have hy_eq : ext_f (fun p ↦ (y p : ℝ)) = f y := by
    dsimp [ext_f]
    congr 1
    ext p
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (y p).2)
  have hlt := happrox (fun p ↦ (y p : ℝ)) (fun p ↦ (y p).2)
  rw [hy_eq] at hlt
  simpa [g, Real.norm_eq_abs] using hlt

end Papers.arxiv_2601_07760
