module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.AnalyticFkr
public import Papers.arxiv_2601_20039.StrongLowerBounds

import Papers.arxiv_2601_20039.TypicalCase

/-!
# Worst-Case Confinement Lower Bounds and Section 4 Corollaries

Formalization of Theorems 4.1 and 4.2 and Corollary 4.5 from
Vedat Levi Alev and Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*
(`arXiv:2601.20039`):

1. Explicit §4 worst-case lower-bound constants (`lowerBoundC_kδ`, `lowerBoundT`,
   `lowerBoundExpA`, `lowerBoundExpB`, `lowerBoundExpU`, `lowerBoundExpV`, `lowerBoundExpW`,
   `lowerBoundConstC`) and their numerical bounds (`t = 7 + √33 ≤ 12.75`, `5 t ≤ 63.73`,
   `2 t ≤ 25.49`).
2. Theorem `TH:lower-bound` (`exists_subset_card_confinementProb_ge_lower_bound`): worst-case
   confinement lower bound `min (δ^k + c(k, δ) / r) 1` for arbitrary multi-hypergraphs with
   average uniformity `k > 1`, deduced from `TH:lower-bound-strong`(i) by removing degree-`0`
   vertices across Cases I–III.
3. Theorem `TH:lower-bound-epsilon-view` (`isConfiner_sparsity_ge_min_ge_two`,
   `isConfiner_sparsity_ge_min_lt_two`, `isConfiner_sparsity_ge_min`): sparsity lower bound
   `min (Ω(ε⁻¹), Ω(n^(1/t)))` for `(δ^k + ε, δ)`-confiners.
4. Corollary `CR:all_lower_bounds` (`isConfiner_lower_bound_i`, `isConfiner_lower_bound_ii`,
   `isConfiner_lower_bound_iii`, `isConfiner_lower_bound_iv`, `isConfiner_lower_bound_chain`):
   the hierarchy of four confinement lower bounds for `(ε, p)`-confiners.

## Main declarations

- `lowerBoundC_kδ`, `lowerBoundC_kδ_def`, `lowerBoundT`, `lowerBoundT_def`, `lowerBoundExpA`,
  `lowerBoundExpA_def`, `lowerBoundExpB`, `lowerBoundExpB_def`, `lowerBoundExpU`,
  `lowerBoundExpU_def`, `lowerBoundExpV`, `lowerBoundExpV_def`, `lowerBoundExpW`,
  `lowerBoundExpW_def`, `lowerBoundConstC`, `lowerBoundConstC_def`
- `lowerBoundC_kδ_eq_distToPowerConst`, `lowerBoundC_kδ_pos`,
  `lowerBoundT_eq_strongSigmaSpecial_inv`, `lowerBoundT_pos`, `lowerBoundT_le`,
  `lowerBoundExpA_le`, `lowerBoundExpV_le`, `lowerBoundConstC_pos`
- `exists_subset_card_confinementProb_ge_lower_bound`
- `isConfiner_sparsity_ge_min`, `isConfiner_sparsity_ge_min_ge_two`,
  `isConfiner_sparsity_ge_min_lt_two`
- `isConfiner_lower_bound_i`, `isConfiner_lower_bound_ii`, `isConfiner_lower_bound_iii`,
  `isConfiner_lower_bound_iv`, `isConfiner_lower_bound_chain`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{TH:lower-bound}` (§4 & §4.1): `lowerBoundC_kδ`, `lowerBoundT`, `lowerBoundExpA`,
  `lowerBoundExpB`, `lowerBoundExpU`, `lowerBoundExpV`, `lowerBoundExpW`, `lowerBoundConstC`,
  `exists_subset_card_confinementProb_ge_lower_bound`.
- `\label{TH:lower-bound-epsilon-view}` (§4): `isConfiner_sparsity_ge_min_ge_two`,
  `isConfiner_sparsity_ge_min_lt_two`, `isConfiner_sparsity_ge_min`.
- `\label{CR:all_lower_bounds}` (§4.2): `isConfiner_lower_bound_i`,
  `isConfiner_lower_bound_ii`, `isConfiner_lower_bound_iii`, `isConfiner_lower_bound_iv`,
  `isConfiner_lower_bound_chain`.

## Formalization notes

1. In `\label{CR:all_lower_bounds}`(i) (`main.tex:4142`), the vertex-count threshold printed as
   `1 / (δ (1 - p))` is a symbol typo for `1 / (p (1 - p))` (propagated from
   `\label{cor:conf_lowerbound_main}` and formalized in `isConfiner_lower_bound_i`).
2. In `\label{CR:all_lower_bounds}`(iv) (`main.tex:4155`), `\poly(k, 1/(k-1), 1/p, 1/(1-p))`
   requires no `1 / (k - 1)` dependence because `\label{TH:lower-bound-strong}`(ii) gives the
   threshold `(7.6 * 10^6) k^t r^t p^(-t) (1 - p)^(-t/2)` uniformly for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2601_20039

open scoped Finset

noncomputable section

/-! ### Section 1: Explicit §4 constants and numerical bounds -/

section Constants

/-- Coefficient `c_{TH:lower-bound}(k, δ) = (1 / 30) δ (1 - δ)² min{1 / k, (k - 1) / 2}`. -/
def lowerBoundC_kδ (k δ : ℝ) : ℝ :=
  (1 / 30 : ℝ) * δ * (1 - δ) ^ 2 * min (1 / k) ((k - 1) / 2)

lemma lowerBoundC_kδ_def (k δ : ℝ) :
    lowerBoundC_kδ k δ = (1 / 30 : ℝ) * δ * (1 - δ) ^ 2 * min (1 / k) ((k - 1) / 2) := by rfl

/-- Relation between `lowerBoundC_kδ` and `distToPowerConst`. -/
theorem lowerBoundC_kδ_eq_distToPowerConst (k δ : ℝ) :
    lowerBoundC_kδ k δ = (1 / 30 : ℝ) * δ * (1 - δ) ^ 2 * distToPowerConst k := by
  rw [lowerBoundC_kδ_def, distToPowerConst_def]

/-- Positivity of `lowerBoundC_kδ k δ` for `k > 1` and `δ ∈ (0, 1)`. -/
theorem lowerBoundC_kδ_pos {k δ : ℝ} (hk : 1 < k) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lowerBoundC_kδ k δ := by
  rw [lowerBoundC_kδ_eq_distToPowerConst]
  have h1 : 0 < (1 - δ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hδ.2)
  exact mul_pos (mul_pos (mul_pos (by positivity) hδ.1) h1) (distToPowerConst_pos hk)

/-- Exponent parameter `t = 7 + √33` in `TH:lower-bound`. -/
def lowerBoundT : ℝ := 7 + Real.sqrt 33

lemma lowerBoundT_def : lowerBoundT = 7 + Real.sqrt 33 := by rfl

/-- `lowerBoundT` equals `strongSigmaSpecial⁻¹`. -/
theorem lowerBoundT_eq_strongSigmaSpecial_inv : lowerBoundT = strongSigmaSpecial⁻¹ := by
  rw [lowerBoundT_def, strongSigmaSpecial_inv]

/-- Strict positivity of `lowerBoundT`. -/
theorem lowerBoundT_pos : 0 < lowerBoundT := by
  rw [lowerBoundT_def]; linarith [Real.sqrt_nonneg 33]

private lemma sqrt_33_lt_5745 : Real.sqrt 33 < (1149 / 200 : ℝ) :=
  (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (33 : ℝ) < (1149 / 200) ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))

/-- Numerical bound `lowerBoundT ≤ 12.75`. -/
theorem lowerBoundT_le : lowerBoundT ≤ 12.75 := by
  rw [lowerBoundT_def]; linarith [sqrt_33_lt_5745]

/-- Uniformity exponent `a = 5 t` in `TH:lower-bound`. -/
def lowerBoundExpA : ℝ := 5 * lowerBoundT

lemma lowerBoundExpA_def : lowerBoundExpA = 5 * lowerBoundT := by rfl

/-- Sparsity exponent `b = t` in `TH:lower-bound`. -/
def lowerBoundExpB : ℝ := lowerBoundT

lemma lowerBoundExpB_def : lowerBoundExpB = lowerBoundT := by rfl

/-- Exponent `u = 5 t` of `δ⁻¹` in `TH:lower-bound`. -/
def lowerBoundExpU : ℝ := 5 * lowerBoundT

lemma lowerBoundExpU_def : lowerBoundExpU = 5 * lowerBoundT := by rfl

/-- Exponent `v = 2 t` of `(1 - δ)⁻¹` in `TH:lower-bound`. -/
def lowerBoundExpV : ℝ := 2 * lowerBoundT

lemma lowerBoundExpV_def : lowerBoundExpV = 2 * lowerBoundT := by rfl

/-- Exponent `w = t` of `min{1, k - 1}⁻¹` in `TH:lower-bound`. -/
def lowerBoundExpW : ℝ := lowerBoundT

lemma lowerBoundExpW_def : lowerBoundExpW = lowerBoundT := by rfl

/-- Numerical bound `lowerBoundExpA = 5 t ≤ 63.73`. -/
theorem lowerBoundExpA_le : lowerBoundExpA ≤ 63.73 := by
  rw [lowerBoundExpA_def, lowerBoundT_def]; linarith [sqrt_33_lt_5745]

/-- Numerical bound `lowerBoundExpV = 2 t ≤ 25.49`. -/
theorem lowerBoundExpV_le : lowerBoundExpV ≤ 25.49 := by
  rw [lowerBoundExpV_def, lowerBoundT_def]; linarith [sqrt_33_lt_5745]

/-- Leading constant `C = max{2^(t/2) · 3^t · 7.6 · 10^6, (2 · 120 · 63200)^t}` in
`TH:lower-bound`. -/
def lowerBoundConstC : ℝ :=
  max ((2 : ℝ) ^ (lowerBoundT / 2) * ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6)))
    ((2 * 120 * 63200 : ℝ) ^ lowerBoundT)

lemma lowerBoundConstC_def :
    lowerBoundConstC =
      max ((2 : ℝ) ^ (lowerBoundT / 2) * ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6)))
        ((2 * 120 * 63200 : ℝ) ^ lowerBoundT) := by rfl

/-- Strict positivity of `lowerBoundConstC`. -/
theorem lowerBoundConstC_pos : 0 < lowerBoundConstC := by
  rw [lowerBoundConstC_def]
  exact lt_max_of_lt_right (Real.rpow_pos_of_pos (by norm_num) _)

end Constants

/-! ### Section 2: General worst-case confinement lower bound (`TH:lower-bound`) -/

section LowerBound

variable {V E : Type*}

private lemma rpow_neg_le_rpow_neg {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (he : 0 ≤ e) :
    y ^ (-e) ≤ x ^ (-e) :=
  Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr he)

private lemma rpow_neg_mono_exp {x e₁ e₂ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (he : e₁ ≤ e₂) :
    x ^ (-e₁) ≤ x ^ (-e₂) := by
  rw [Real.rpow_neg hx0.le, Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le,
    ← Real.inv_rpow hx0.le]
  exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hx0).mpr hx1) he

private lemma prod6_mono {c C k a₀ a r b₀ d₁ u₀ u d₂ v₀ v d₃ w₀ w : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ C) (hk1 : 1 ≤ k) (ha : a₀ ≤ a)
    (hr0 : 0 ≤ r) (hd₁0 : 0 < d₁) (hd₁1 : d₁ ≤ 1) (hu : u₀ ≤ u)
    (hd₂0 : 0 < d₂) (hd₂1 : d₂ ≤ 1) (hv : v₀ ≤ v)
    (hd₃0 : 0 < d₃) (hd₃1 : d₃ ≤ 1) (hw : w₀ ≤ w) :
    c * k ^ a₀ * r ^ b₀ * d₁ ^ (-u₀) * d₂ ^ (-v₀) * d₃ ^ (-w₀) ≤
      C * k ^ a * r ^ b₀ * d₁ ^ (-u) * d₂ ^ (-v) * d₃ ^ (-w) := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk1
  have hC : 0 ≤ C := hc0.trans hc
  have h1 : c * k ^ a₀ ≤ C * k ^ a :=
    mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hk1 ha) (Real.rpow_nonneg hk0 _) hC
  have h2 : c * k ^ a₀ * r ^ b₀ ≤ C * k ^ a * r ^ b₀ :=
    mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0 _)
  have h3 : c * k ^ a₀ * r ^ b₀ * d₁ ^ (-u₀) ≤ C * k ^ a * r ^ b₀ * d₁ ^ (-u) :=
    mul_le_mul h2 (rpow_neg_mono_exp hd₁0 hd₁1 hu) (Real.rpow_nonneg hd₁0.le _)
      (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hk0 _)) (Real.rpow_nonneg hr0 _))
  have h4 : c * k ^ a₀ * r ^ b₀ * d₁ ^ (-u₀) * d₂ ^ (-v₀) ≤
      C * k ^ a * r ^ b₀ * d₁ ^ (-u) * d₂ ^ (-v) :=
    mul_le_mul h3 (rpow_neg_mono_exp hd₂0 hd₂1 hv) (Real.rpow_nonneg hd₂0.le _)
      (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hk0 _)) (Real.rpow_nonneg hr0 _))
        (Real.rpow_nonneg hd₁0.le _))
  exact mul_le_mul h4 (rpow_neg_mono_exp hd₃0 hd₃1 hw) (Real.rpow_nonneg hd₃0.le _)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hk0 _))
      (Real.rpow_nonneg hr0 _)) (Real.rpow_nonneg hd₁0.le _)) (Real.rpow_nonneg hd₂0.le _))

private def restrictToPosDegree (H : MultiHypergraph V E) :
    MultiHypergraph V E where
  verts := H.verts.filter (fun v ↦ 1 ≤ H.degree v)
  edges := H.edges
  inc := H.inc
  inc_subset_verts e he v hv := Finset.mem_filter.mpr
    ⟨H.inc_subset_verts he hv,
      H.degree_def v ▸ Finset.card_pos.mpr ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩⟩⟩
  inc_eq_empty_of_notMem := H.inc_eq_empty_of_notMem

private lemma restrictToPosDegree_props [DecidableEq V] {H : MultiHypergraph V E}
    (hE : H.edges.Nonempty) (hk1 : 1 < avgUniformity H) :
    (restrictToPosDegree H).verts ⊆ H.verts ∧
    (restrictToPosDegree H).verts.Nonempty ∧
    (restrictToPosDegree H).edges.Nonempty ∧
    avgUniformity (restrictToPosDegree H) = avgUniformity H ∧
    (∀ v ∈ (restrictToPosDegree H).verts, 1 ≤ (restrictToPosDegree H).degree v) ∧
    (∀ A : Finset V, confinementProb (restrictToPosDegree H) A = confinementProb H A) := by
  have hk_sum_pos : 0 < ∑ v ∈ H.verts, H.degree v := by
    have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
    have hreal : (0 : ℝ) < (∑ v ∈ H.verts, H.degree v : ℕ) := by
      rw [H.sum_degree_eq_sum_card_inc, Nat.cast_sum]
      have := (lt_div_iff₀ hE_pos).mp (avgUniformity_def H ▸ hk1)
      linarith
    exact_mod_cast hreal
  obtain ⟨v₀, hv₀_mem, hv₀_pos⟩ := Finset.sum_pos_iff.mp hk_sum_pos
  have hdeg_eq : ∀ v : V, (restrictToPosDegree H).degree v = H.degree v := fun v ↦ by
    have hincE : (restrictToPosDegree H).incEdges v = H.incEdges v := by
      ext e; simp [MultiHypergraph.mem_incEdges_iff, restrictToPosDegree]
    rw [MultiHypergraph.degree_def, MultiHypergraph.degree_def, hincE]
  refine ⟨Finset.filter_subset _ _, ⟨v₀, Finset.mem_filter.mpr ⟨hv₀_mem, hv₀_pos⟩⟩, hE,
    ?_, fun v hv ↦ by rw [hdeg_eq v]; exact (Finset.mem_filter.mp hv).2, fun A ↦ ?_⟩
  · rw [avgUniformity_def, avgUniformity_def]; rfl
  · have hce : confinedEdges (restrictToPosDegree H) A = confinedEdges H A := by
      ext e; simp [mem_confinedEdges, restrictToPosDegree]
    rw [confinementProb_def, confinementProb_def, hce]; rfl

private lemma pad_subset_to_card_floor [DecidableEq V] {H : MultiHypergraph V E}
    {A₀ : Finset V} {δ Bnd : ℝ}
    (hA₀_sub : A₀ ⊆ H.verts) (hA₀_card : #A₀ ≤ Nat.floor (δ * (#H.verts : ℝ)))
    (hδ1 : δ ≤ 1) (hBnd : Bnd ≤ confinementProb H A₀) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧ Bnd ≤ confinementProb H A := by
  set m : ℕ := Nat.floor (δ * (#H.verts : ℝ))
  have hm_le : m ≤ #H.verts := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq
    (show m - #A₀ ≤ #(H.verts \ A₀) by rw [Finset.card_sdiff_of_subset hA₀_sub]; omega)
  refine ⟨A₀ ∪ S, Finset.union_subset hA₀_sub (hS_sub.trans Finset.sdiff_subset), ?_,
    hBnd.trans (confinementProb_mono H Finset.subset_union_left)⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hS_sub Finset.disjoint_sdiff),
    hS_card]; omega

private lemma min_one_sub_le_two_mul_distToPowerConst {k : ℝ} (hk : 1 < k) :
    (distToPowerConst k)⁻¹ ≤ 2 * k * (min 1 (k - 1))⁻¹ := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hm_pos : 0 < min 1 (k - 1) := lt_min zero_lt_one (sub_pos.mpr hk)
  have h1 : min 1 (k - 1) / (2 * k) ≤ distToPowerConst k := by
    rw [distToPowerConst_def]
    refine le_min ?_ ?_
    · exact div_le_div₀ zero_le_one (min_le_left _ _) hk0 (by linarith)
    · rw [div_le_div_iff₀ (by positivity) two_pos]
      calc min 1 (k - 1) * 2 ≤ (k - 1) * 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ ≤ (k - 1) * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hk.le)
  have hinv := inv_anti₀ (div_pos hm_pos (by positivity)) h1
  rwa [inv_div, div_eq_mul_inv] at hinv

/-- **Theorem `TH:lower-bound`**: for every multi-hypergraph `H` with `1 < avgUniformity H`,
`δ ∈ (0, 1)`, and
`lowerBoundConstC * k^a * r^b * δ^(-u) * (1 - δ)^(-v) * min{1, k - 1}^(-w) ≤ |V|`,
there exists a subset `A ⊆ H.verts` of size `⌊δ |V|⌋` with
`confinementProb H A ≥ min (δ^k + lowerBoundC_kδ k δ / r) 1`. -/
theorem exists_subset_card_confinementProb_ge_lower_bound [DecidableEq V]
    {H : MultiHypergraph V E} {δ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 < avgUniformity H)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hn : lowerBoundConstC * avgUniformity H ^ lowerBoundExpA * sparsity H ^ lowerBoundExpB *
        δ ^ (-lowerBoundExpU) * (1 - δ) ^ (-lowerBoundExpV) *
        (min 1 (avgUniformity H - 1)) ^ (-lowerBoundExpW) ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧
      min (δ ^ avgUniformity H + lowerBoundC_kδ (avgUniformity H) δ / sparsity H) 1 ≤
        confinementProb H A := by
  set n : ℝ := (#H.verts : ℝ)
  set k : ℝ := avgUniformity H
  set r : ℝ := sparsity H
  set t : ℝ := lowerBoundT
  set σ : ℝ := strongSigmaSpecial
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2
  have hq0 : 0 < 1 - δ := sub_pos.mpr hδ1
  have hq1 : 1 - δ ≤ 1 := by linarith
  have hk0 : 0 < k := zero_lt_one.trans hk1
  have hr0 : 0 < r := sparsity_pos hV hE
  have hn0 : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have ht_pos : 0 < t := lowerBoundT_pos
  have ht_ge12 : 12 < t := by
    dsimp only [t]; rw [lowerBoundT_def]
    have : (5 : ℝ) < Real.sqrt 33 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)).symm ▸
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hσ_pos : 0 < σ := inv_pos.mp (by rw [← lowerBoundT_eq_strongSigmaSpecial_inv]; exact ht_pos)
  have hσ_lt1 : σ ≤ 1 := by
    dsimp only [σ]; linarith [strongSigmaSpecial_lt]
  have ht_inv : σ⁻¹ = t := lowerBoundT_eq_strongSigmaSpecial_inv.symm
  have hm_pos : 0 < min 1 (k - 1) := lt_min zero_lt_one (sub_pos.mpr hk1)
  have hm_le1 : min 1 (k - 1) ≤ 1 := min_le_left _ _
  set H₁ := restrictToPosDegree H
  obtain ⟨hV₁_sub, hV₁_ne, hE₁_ne, hk₁, hdeg₁, hconf₁⟩ := restrictToPosDegree_props hE hk1
  set n₁ : ℝ := (#H₁.verts : ℝ)
  set r₁ : ℝ := sparsity H₁
  set α : ℝ := n₁ / n
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.mpr (Finset.card_pos.mpr hV₁_ne)
  have hn₁_le : n₁ ≤ n := Nat.cast_le.mpr (Finset.card_le_card hV₁_sub)
  have hα0 : 0 < α := div_pos hn₁_pos hn0
  have hn₁_eq : n₁ = α * n := (div_mul_cancel₀ n₁ hn0.ne').symm
  have hr₁_eq : r₁ = r / α := by
    dsimp only [r₁, r, α]
    rw [sparsity_def, sparsity_def, show H₁.edges = H.edges from rfl]
    change (#H.edges : ℝ) / n₁ = (#H.edges : ℝ) / n / (n₁ / n)
    field_simp [hn0.ne', hn₁_pos.ne']
  have hr₁_pos : 0 < r₁ := sparsity_pos hV₁_ne hE₁_ne
  have hr₁k_ge1 : 1 / k ≤ r₁ := by
    have hd1 : 1 ≤ avgDegree H₁ := by
      rw [avgDegree_def, le_div_iff₀ hn₁_pos, one_mul]
      calc (#H₁.verts : ℝ) = ∑ _v ∈ H₁.verts, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ H₁.verts, (H₁.degree v : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ by exact_mod_cast hdeg₁ v hv
    rw [avgDegree_eq_sparsity_mul_avgUniformity hV₁_ne hE₁_ne, hk₁] at hd1
    exact (div_le_iff₀ hk0).mpr hd1
  have hr₁_3_ge : 1 / k ≤ 3 * r₁ := hr₁k_ge1.trans (by linarith)
  -- Case I: α ≤ δ
  rcases le_or_gt α δ with hαδ | hδα
  · have hconf_V₁ : confinementProb H H₁.verts = 1 := by
      have hce : confinedEdges H H₁.verts = H.edges := by
        ext e; simp only [mem_confinedEdges, and_iff_left_iff_imp]
        exact fun he ↦ H₁.inc_subset_verts (show e ∈ H₁.edges from he)
      rw [confinementProb_def, hce, div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE))]
    have hcard_le : #H₁.verts ≤ Nat.floor (δ * n) := by
      refine Nat.le_floor ?_
      change n₁ ≤ δ * n
      rw [hn₁_eq]; exact mul_le_mul_of_nonneg_right hαδ hn0.le
    obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
      pad_subset_to_card_floor hV₁_sub hcard_le hδ1.le (le_of_eq hconf_V₁.symm)
    exact ⟨A, hA_sub, hA_card, (min_le_right _ _).trans hA_conf⟩
  -- Cases II & III share the N₃ error bound once we find A₀ ⊆ H₁.verts with the (24 r) lower bound
  have hδn_lt_n₁ : δ * n < n₁ := by rw [hn₁_eq]; exact mul_lt_mul_of_pos_right hδα hn0
  have hn₁_negσ : n₁ ^ (-σ) ≤ δ ^ (-1 : ℝ) * n ^ (-σ) := by
    have h1 : n₁ ^ (-σ) ≤ (δ * n) ^ (-σ) :=
      rpow_neg_le_rpow_neg (mul_pos hδ0 hn0) hδn_lt_n₁.le hσ_pos.le
    rw [Real.mul_rpow hδ0.le hn0.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (rpow_neg_mono_exp hδ0 hδ1.le hσ_lt1) (Real.rpow_nonneg hn0.le _))
  have hN3_err :
      63200 * k ^ 4 * δ ^ (-4 : ℤ) * n ^ (-σ) ≤
        (1 / 120 : ℝ) * distToPowerConst k * (δ * (1 - δ) ^ 2 / r) := by
    have hn3_base :
        (2 * 120 * 63200 : ℝ) * k ^ 5 * r * δ ^ (-5 : ℝ) * (1 - δ) ^ (-2 : ℝ) *
            (min 1 (k - 1)) ^ (-1 : ℝ) ≤ n ^ σ := by
      have hC_le : (2 * 120 * 63200 : ℝ) ^ t ≤ lowerBoundConstC := by
        rw [lowerBoundConstC_def]; exact le_max_right _ _
      have hpow_le :
          ((2 * 120 * 63200 : ℝ) * k ^ 5 * r * δ ^ (-5 : ℝ) * (1 - δ) ^ (-2 : ℝ) *
              (min 1 (k - 1)) ^ (-1 : ℝ)) ^ t ≤ n := by
        have hpos5 :
            0 ≤ (2 * 120 * 63200 : ℝ) * k ^ 5 * r * δ ^ (-5 : ℝ) * (1 - δ) ^ (-2 : ℝ) := by
          positivity
        rw [Real.mul_rpow hpos5 (Real.rpow_nonneg hm_pos.le _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hq0.le _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ0.le _),
          Real.mul_rpow (by positivity) hr0.le,
          Real.mul_rpow (by norm_num) (pow_nonneg hk0.le 5),
          ← Real.rpow_natCast k 5, ← Real.rpow_mul hk0.le,
          ← Real.rpow_mul hδ0.le, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hm_pos.le]
        rw [show ((5 : ℕ) : ℝ) * t = 5 * t by push_cast; ring,
          show (-5 : ℝ) * t = -(5 * t) by ring, show (-2 : ℝ) * t = -(2 * t) by ring,
          show (-1 : ℝ) * t = -t by ring]
        rw [lowerBoundExpA_def, lowerBoundExpB_def, lowerBoundExpU_def, lowerBoundExpV_def,
          lowerBoundExpW_def] at hn
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hk0.le _))
                (Real.rpow_nonneg hr0.le _))
              (Real.rpow_nonneg hδ0.le _))
            (Real.rpow_nonneg hq0.le _))
          (Real.rpow_nonneg hm_pos.le _)).trans hn
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le hσ_pos.le
      rw [← Real.rpow_mul (by positivity), ← ht_inv, inv_mul_cancel₀ hσ_pos.ne',
        Real.rpow_one] at hp
      exact hp
    have h1 :
        120 * 63200 * k ^ 4 * r * δ ^ (-5 : ℝ) * (1 - δ) ^ (-2 : ℝ) * (distToPowerConst k)⁻¹ ≤
          n ^ σ := by
      have hm1 : (min 1 (k - 1))⁻¹ = (min 1 (k - 1)) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      have hstep := mul_le_mul_of_nonneg_left (min_one_sub_le_two_mul_distToPowerConst hk1)
        (show 0 ≤ 120 * 63200 * k ^ 4 * r * δ ^ (-5 : ℝ) * (1 - δ) ^ (-2 : ℝ) by positivity)
      exact (hstep.trans_eq (by rw [← hm1]; ring)).trans hn3_base
    have hpos_den : 0 < (1 / 120 : ℝ) * distToPowerConst k * (δ * (1 - δ) ^ 2 / r) :=
      mul_pos (mul_pos (by positivity) (distToPowerConst_pos hk1))
        (div_pos (mul_pos hδ0 (sq_pos_of_pos hq0)) hr0)
    have h2 :
        63200 * k ^ 4 * δ ^ (-4 : ℤ) / ((1 / 120 : ℝ) * distToPowerConst k *
            (δ * (1 - δ) ^ 2 / r)) ≤ n ^ σ := by
      refine (le_of_eq ?_).trans h1
      rw [← Real.rpow_intCast δ (-4), show ((-4 : ℤ) : ℝ) = -4 by norm_num,
        show (-5 : ℝ) = -4 - 1 by ring, Real.rpow_sub hδ0, Real.rpow_one,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq0.le, Real.rpow_natCast]
      field_simp [hk0.ne', hr0.ne', hδ0.ne', hq0.ne', (distToPowerConst_pos hk1).ne']
    have hmul :
        63200 * k ^ 4 * δ ^ (-4 : ℤ) ≤
          ((1 / 120 : ℝ) * distToPowerConst k * (δ * (1 - δ) ^ 2 / r)) * n ^ σ := by
      simpa only [mul_comm (n ^ σ)] using (div_le_iff₀ hpos_den).mp h2
    have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hn0 σ)).mpr hmul
    rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le] at hdiv
    exact (hdiv.trans_eq (by ring)).trans_eq' (by ring)
  have hn₁_common : ∀ (C_i δ_i v_i : ℝ), 0 < C_i → C_i ≤ lowerBoundConstC →
      δ_i ∈ Set.Ioo (0 : ℝ) 1 → δ ≤ δ_i →
      (1 - δ_i) ^ (-(t / 2)) ≤ C_i / ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * (1 - δ) ^ (-v_i) →
      v_i ≤ 2 * t →
      ((3 : ℝ) ^ strongSigmaSpecial⁻¹ * (7.6 * 10 ^ 6)) * avgUniformity H₁ ^ strongSigmaSpecial⁻¹ *
          sparsity H₁ ^ strongSigmaSpecial⁻¹ * δ_i ^ (-strongSigmaSpecial⁻¹) *
          (1 - δ_i) ^ (-(strongSigmaSpecial⁻¹ / 2)) ≤ (#H₁.verts : ℝ) := by
    intro C_i δ_i v_i hCi0 hCi_le hδi hδ_le_i hqi hv_le
    rw [hk₁, ht_inv]
    change ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * k ^ t * r₁ ^ t * δ_i ^ (-t) *
        (1 - δ_i) ^ (-(t / 2)) ≤ n₁
    rw [hn₁_eq, ← div_le_iff₀' hα0, hr₁_eq, Real.div_rpow hr0.le hα0.le]
    have hα_exp :
        ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * k ^ t * (r ^ t / α ^ t) * δ_i ^ (-t) *
            (1 - δ_i) ^ (-(t / 2)) / α =
          ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * k ^ t * r ^ t * α ^ (-(t + 1)) *
            δ_i ^ (-t) * (1 - δ_i) ^ (-(t / 2)) := by
      rw [Real.rpow_neg hα0.le, Real.rpow_add hα0, Real.rpow_one]
      field_simp [hα0.ne', (Real.rpow_pos_of_pos hα0 t).ne']
    rw [hα_exp]
    have hr_add : δ ^ (-(t + 1)) * δ ^ (-t) = δ ^ (-(2 * t + 1)) := by
      rw [← Real.rpow_add hδ0]; congr 1; ring
    have hstep :
        ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * k ^ t * r ^ t * α ^ (-(t + 1)) *
            δ_i ^ (-t) * (1 - δ_i) ^ (-(t / 2)) ≤
          C_i * k ^ t * r ^ t * δ ^ (-(2 * t + 1)) * (1 - δ) ^ (-v_i) *
            (min 1 (k - 1)) ^ (-0 : ℝ) := by
      have hmul3 :
          ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * k ^ t * r ^ t * α ^ (-(t + 1)) *
              δ_i ^ (-t) * (1 - δ_i) ^ (-(t / 2)) ≤
            ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * k ^ t * r ^ t * δ ^ (-(t + 1)) *
              δ ^ (-t) * (C_i / ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * (1 - δ) ^ (-v_i)) :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg hδ0 hδα.le (by linarith))
              (by positivity))
            (rpow_neg_le_rpow_neg hδ0 hδ_le_i ht_pos.le) (Real.rpow_nonneg hδi.1.le _)
            (by positivity))
          hqi (Real.rpow_nonneg (sub_pos.mpr hδi.2).le _) (by positivity)
      refine hmul3.trans_eq ?_
      rw [neg_zero, Real.rpow_zero, mul_one]
      have hc0 : ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) ≠ 0 := by positivity
      calc ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * k ^ t * r ^ t * δ ^ (-(t + 1)) * δ ^ (-t) *
            (C_i / ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * (1 - δ) ^ (-v_i))
          = (((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * (C_i / ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)))) *
              k ^ t * r ^ t * (δ ^ (-(t + 1)) * δ ^ (-t)) * (1 - δ) ^ (-v_i) := by ring
        _ = C_i * k ^ t * r ^ t * δ ^ (-(2 * t + 1)) * (1 - δ) ^ (-v_i) := by
              rw [mul_div_cancel₀ _ hc0, hr_add]
    have hbig := prod6_mono (a₀ := t) (a := 5 * t) (b₀ := t) (u₀ := 2 * t + 1) (u := 5 * t)
      (v := 2 * t) (w₀ := 0) (w := t) hCi0.le hCi_le hk1.le (by linarith) hr0.le hδ0 hδ1.le
      (by linarith) hq0 hq1 hv_le hm_pos hm_le1 ht_pos.le
    have hn' := hn
    rw [lowerBoundExpA_def, lowerBoundExpB_def, lowerBoundExpU_def, lowerBoundExpV_def,
      lowerBoundExpW_def] at hn'
    exact hstep.trans (hbig.trans hn')
  have herr_of_ge : ∀ δ_i : ℝ, δ ≤ δ_i →
      63200 * avgUniformity H₁ ^ 4 * δ_i ^ (-3 : ℤ) * (#H₁.verts : ℝ) ^ (-σ) ≤
        63200 * k ^ 4 * δ ^ (-4 : ℤ) * n ^ (-σ) := by
    intro δ_i hδ_le_i
    rw [hk₁]
    have hδi_z : δ_i ^ (-3 : ℤ) ≤ δ ^ (-3 : ℤ) := by
      rw [← Real.rpow_intCast δ_i (-3), ← Real.rpow_intCast δ (-3),
        show ((-3 : ℤ) : ℝ) = -(3 : ℝ) by norm_num]
      exact rpow_neg_le_rpow_neg hδ0 hδ_le_i (by norm_num)
    have h1 : δ_i ^ (-3 : ℤ) * n₁ ^ (-σ) ≤ δ ^ (-3 : ℤ) * (δ ^ (-1 : ℝ) * n ^ (-σ)) :=
      mul_le_mul hδi_z hn₁_negσ (Real.rpow_nonneg hn₁_pos.le _) (zpow_nonneg hδ0.le _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 63200 * k ^ 4 by positivity)
    have hexp :
        δ ^ (-3 : ℤ) * (δ ^ (-1 : ℝ) * n ^ (-σ)) = δ ^ (-4 : ℤ) * n ^ (-σ) := by
      rw [← Real.rpow_intCast δ (-3), ← Real.rpow_intCast δ (-4), ← mul_assoc,
        ← Real.rpow_add hδ0]
      norm_num
    refine (le_of_eq (by ring)).trans (h2.trans_eq ?_)
    rw [hexp]; ring
  have hcase_core :
      ∃ A₀ ⊆ H₁.verts, #A₀ ≤ Nat.floor (δ * n) ∧
        δ ^ k + distToPowerConst k * (δ * (1 - δ) ^ 2 / (24 * r)) -
            63200 * k ^ 4 * δ ^ (-4 : ℤ) * n ^ (-σ) ≤
          confinementProb H₁ A₀ := by
    rcases le_or_gt (1 / 2 : ℝ) α with hα_half | hα_half
    · -- Case II: δ < α and 1 / 2 ≤ α
      have hC_le : (3 : ℝ) ^ t * (7.6 * 10 ^ 6) ≤ lowerBoundConstC := by
        have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ (t / 2) := Real.one_le_rpow one_le_two (by positivity)
        have h1 : (3 : ℝ) ^ t * (7.6 * 10 ^ 6) ≤
            (2 : ℝ) ^ (t / 2) * ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h2t (by positivity)
        exact h1.trans (by rw [lowerBoundConstC_def]; exact le_max_left _ _)
      have hn₁_spec := hn₁_common ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) δ (t / 2) (by positivity) hC_le
        hδ le_rfl (by rw [div_self (by positivity), one_mul]) (by linarith)
      obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_conf⟩ :=
        exists_subset_card_confinementProb_ge_strong_i_special hV₁_ne hE₁_ne (hk₁ ▸ hk1.le)
          hdeg₁ hδ hn₁_spec
      refine ⟨A₀, hA₀_sub, ?_, ?_⟩
      · rw [hA₀_card]; exact Nat.floor_mono (mul_le_mul_of_nonneg_left hn₁_le hδ0.le)
      · have hf := f_kr_ge_rpow_add ⟨hδ0.le, hδ1.le⟩ hk1 hr₁_3_ge
        have hdiv_ge : δ * (1 - δ) ^ 2 / (24 * r) ≤ δ * (1 - δ) ^ 2 / (3 * r₁) := by
          rw [hr₁_eq]
          refine div_le_div_of_nonneg_left (mul_nonneg hδ0.le (sq_nonneg _))
            (mul_pos (by norm_num) (div_pos hr0 hα0)) ?_
          have h3 : 3 * (r / α) ≤ 6 * r := by
            rw [mul_div_assoc', div_le_iff₀ hα0]
            calc 3 * r = r * (3 : ℝ) := by ring
              _ ≤ r * (6 * α) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
              _ = 6 * r * α := by ring
          linarith
        have hmain_ge :
            δ ^ k + distToPowerConst k * (δ * (1 - δ) ^ 2 / (24 * r)) ≤ f_kr k (3 * r₁) δ :=
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hdiv_ge (distToPowerConst_pos hk1).le)).trans hf
        have hsub := sub_le_sub hmain_ge (herr_of_ge δ le_rfl)
        rw [hk₁] at hsub hA₀_conf; exact hsub.trans hA₀_conf
    · -- Case III: δ < α < 1 / 2
      set δ₁ : ℝ := δ / (2 * α)
      have h2α0 : 0 < 2 * α := mul_pos two_pos hα0
      have hδ_le_δ₁ : δ ≤ δ₁ := (le_div_iff₀ h2α0).mpr
        (by calc δ * (2 * α) ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
            _ = δ := mul_one δ)
      have hδ₁_lt_half : δ₁ < 1 / 2 := (div_lt_iff₀ h2α0).mpr (by linarith)
      have hδ₁_mem : δ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hδ0 hδ_le_δ₁, lt_trans hδ₁_lt_half (by norm_num)⟩
      have hq₁_gt : (1 / 2 : ℝ) < 1 - δ₁ := by linarith
      have hq₁_pow :
          (1 - δ₁) ^ (-(t / 2)) ≤
            ((2 : ℝ) ^ (t / 2) * ((3 : ℝ) ^ t * (7.6 * 10 ^ 6))) /
              ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) * (1 - δ) ^ (-0 : ℝ) := by
        have h1 : (1 - δ₁) ^ (-(t / 2)) ≤ (1 / 2 : ℝ) ^ (-(t / 2)) :=
          rpow_neg_le_rpow_neg (by norm_num : (0 : ℝ) < 1 / 2) hq₁_gt.le (by positivity)
        have h2 : (1 / 2 : ℝ) ^ (-(t / 2)) = (2 : ℝ) ^ (t / 2) := by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
            show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num]
        rw [h2] at h1
        rw [neg_zero, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (by positivity)]
        exact h1
      have hC_le : (2 : ℝ) ^ (t / 2) * ((3 : ℝ) ^ t * (7.6 * 10 ^ 6)) ≤ lowerBoundConstC := by
        rw [lowerBoundConstC_def]; exact le_max_left _ _
      have hn₁_spec := hn₁_common ((2 : ℝ) ^ (t / 2) * ((3 : ℝ) ^ t * (7.6 * 10 ^ 6))) δ₁ 0
        (by positivity) hC_le hδ₁_mem hδ_le_δ₁ hq₁_pow (by linarith)
      obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_conf⟩ :=
        exists_subset_card_confinementProb_ge_strong_i_special hV₁_ne hE₁_ne (hk₁ ▸ hk1.le)
          hdeg₁ hδ₁_mem hn₁_spec
      refine ⟨A₀, hA₀_sub, ?_, ?_⟩
      · rw [hA₀_card]; refine Nat.floor_mono ?_
        calc δ₁ * (#H₁.verts : ℝ) = (δ / (2 * α)) * (α * n) := by rw [← hn₁_eq]
          _ = (δ / 2) * n := by field_simp [hα0.ne']
          _ ≤ δ * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
      · have hf := f_kr_ge_rpow_add ⟨hδ₁_mem.1.le, hδ₁_mem.2.le⟩ hk1 hr₁_3_ge
        have hpow_ge : δ ^ k ≤ δ₁ ^ k := Real.rpow_le_rpow hδ0.le hδ_le_δ₁ hk0.le
        have hdiv_ge : δ * (1 - δ) ^ 2 / (24 * r) ≤ δ₁ * (1 - δ₁) ^ 2 / (3 * r₁) := by
          have h1 : (1 / 4 : ℝ) ≤ (1 - δ₁) ^ 2 := by nlinarith [hq₁_gt]
          have h2 : (1 - δ) ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ hq0.le (by linarith : 1 - δ ≤ 1) 2; linarith
          have h3 : δ * (1 - δ) ^ 2 / (24 * r) ≤ δ / (24 * r) :=
            div_le_div_of_nonneg_right
              (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hδ0.le)
              (mul_nonneg (by norm_num) hr0.le)
          have h4 : δ / (24 * r) = δ₁ * (1 / 4 : ℝ) / (3 * r₁) := by
            dsimp only [δ₁]; rw [hr₁_eq]; field_simp [hα0.ne', hr0.ne']; ring
          have h5 : δ₁ * (1 / 4 : ℝ) / (3 * r₁) ≤ δ₁ * (1 - δ₁) ^ 2 / (3 * r₁) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hδ₁_mem.1.le)
              (mul_nonneg (by norm_num) hr₁_pos.le)
          exact h3.trans (h4 ▸ h5)
        have hmain_ge :
            δ ^ k + distToPowerConst k * (δ * (1 - δ) ^ 2 / (24 * r)) ≤
              f_kr k (3 * r₁) δ₁ :=
          (add_le_add hpow_ge
            (mul_le_mul_of_nonneg_left hdiv_ge (distToPowerConst_pos hk1).le)).trans hf
        have hsub := sub_le_sub hmain_ge (herr_of_ge δ₁ hδ_le_δ₁)
        rw [hk₁] at hsub hA₀_conf; exact hsub.trans hA₀_conf
  obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_conf⟩ := hcase_core
  have hcombined : δ ^ k + lowerBoundC_kδ k δ / r ≤ confinementProb H A₀ := by
    rw [← hconf₁ A₀, lowerBoundC_kδ_eq_distToPowerConst]
    have hcoeff :
        (1 / 30 : ℝ) * δ * (1 - δ) ^ 2 * distToPowerConst k / r =
          distToPowerConst k * (δ * (1 - δ) ^ 2 / (24 * r)) -
            (1 / 120 : ℝ) * distToPowerConst k * (δ * (1 - δ) ^ 2 / r) := by ring
    linarith [hA₀_conf, hN3_err, hcoeff]
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
    pad_subset_to_card_floor (hA₀_sub.trans hV₁_sub) hA₀_card hδ1.le hcombined
  exact ⟨A, hA_sub, hA_card, (min_le_left _ _).trans hA_conf⟩

end LowerBound

/-! ### Section 3: Sparsity lower bound from confiner error (`TH:lower-bound-epsilon-view`) -/

section EpsilonView

variable {V E : Type*}

/-- **Theorem `TH:lower-bound-epsilon-view`** (unified form, `1 < k`): every
`(δ^k + ε, δ)`-confiner `H` with `k = avgUniformity H > 1`, `δ ∈ (0, 1)`, and `ε ∈ (0, 1 - δ^k)`
satisfies `sparsity H ≥ min (lowerBoundC_kδ k δ * ε⁻¹) (n / D)^(1 / b)`. -/
theorem isConfiner_sparsity_ge_min [DecidableEq V] {H : MultiHypergraph V E} {δ ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 < avgUniformity H)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - δ ^ avgUniformity H))
    (hconf : IsConfiner H (δ ^ avgUniformity H + ε) δ) :
    min (lowerBoundC_kδ (avgUniformity H) δ * ε⁻¹)
        (((#H.verts : ℝ) / (lowerBoundConstC * avgUniformity H ^ lowerBoundExpA *
          δ ^ (-lowerBoundExpU) * (1 - δ) ^ (-lowerBoundExpV) *
          (min 1 (avgUniformity H - 1)) ^ (-lowerBoundExpW))) ^ (1 / lowerBoundExpB)) ≤
      sparsity H := by
  set n : ℝ := (#H.verts : ℝ)
  set k : ℝ := avgUniformity H
  set r : ℝ := sparsity H
  set D : ℝ :=
    lowerBoundConstC * k ^ lowerBoundExpA * δ ^ (-lowerBoundExpU) *
      (1 - δ) ^ (-lowerBoundExpV) * (min 1 (k - 1)) ^ (-lowerBoundExpW)
  have hk0 : 0 < k := zero_lt_one.trans hk1
  have hr0 : 0 < r := sparsity_pos hV hE
  have hD0 : 0 < D := by
    have := lowerBoundConstC_pos
    have := lt_min zero_lt_one (sub_pos.mpr hk1)
    have := hδ.1; have := sub_pos.mpr hδ.2
    positivity
  have hb0 : 0 < lowerBoundExpB := by rw [lowerBoundExpB_def]; exact lowerBoundT_pos
  rcases le_or_gt n (D * r ^ lowerBoundExpB) with hn_le | hn_gt
  · have hdiv : n / D ≤ r ^ lowerBoundExpB := (div_le_iff₀ hD0).mpr (hn_le.trans_eq (mul_comm _ _))
    have hr_ge : (n / D) ^ (1 / lowerBoundExpB) ≤ r := by
      have hp := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hD0.le) hdiv
        (div_nonneg zero_le_one hb0.le)
      have hmul_exp : (r ^ lowerBoundExpB) ^ (1 / lowerBoundExpB) = r := by
        rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hb0.ne', Real.rpow_one]
      exact hp.trans_eq hmul_exp
    exact (min_le_right _ _).trans hr_ge
  · have hn_thresh :
        lowerBoundConstC * k ^ lowerBoundExpA * r ^ lowerBoundExpB *
            δ ^ (-lowerBoundExpU) * (1 - δ) ^ (-lowerBoundExpV) *
            (min 1 (k - 1)) ^ (-lowerBoundExpW) ≤
          n := by
      refine (le_of_eq ?_).trans hn_gt.le
      dsimp only [D]; ring
    obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
      exists_subset_card_confinementProb_ge_lower_bound hV hE hk1 hδ hn_thresh
    have hconfA : confinementProb H A ≤ δ ^ k + ε := hconf A hA_sub hA_card
    have hlt1 : δ ^ k + ε < 1 := by linarith [hε.2]
    have hmin_lt1 : min (δ ^ k + lowerBoundC_kδ k δ / r) 1 < 1 :=
      hA_conf.trans_lt (hconfA.trans_lt hlt1)
    have hmin_eq : min (δ ^ k + lowerBoundC_kδ k δ / r) 1 = δ ^ k + lowerBoundC_kδ k δ / r := by
      by_contra hne
      rw [min_eq_right (le_of_not_gt fun hlt ↦ hne (min_eq_left hlt.le))] at hmin_lt1
      exact lt_irrefl _ hmin_lt1
    rw [hmin_eq] at hA_conf
    have hdiv_le : lowerBoundC_kδ k δ / r ≤ ε := by linarith
    have hr_ge : lowerBoundC_kδ k δ * ε⁻¹ ≤ r := by
      rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hε.1]
      exact (div_le_iff₀ hr0).mp hdiv_le |>.trans_eq (mul_comm _ _)
    exact (min_le_left _ _).trans hr_ge

/-- **Theorem `TH:lower-bound-epsilon-view`** (case `k ≥ 2`). -/
theorem isConfiner_sparsity_ge_min_ge_two [DecidableEq V] {H : MultiHypergraph V E} {δ ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk2 : 2 ≤ avgUniformity H)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - δ ^ avgUniformity H))
    (hconf : IsConfiner H (δ ^ avgUniformity H + ε) δ) :
    min ((δ * (1 - δ) ^ 2 / (30 * avgUniformity H)) * ε⁻¹)
        (((#H.verts : ℝ) / (lowerBoundConstC * avgUniformity H ^ lowerBoundExpA *
          δ ^ (-lowerBoundExpU) * (1 - δ) ^ (-lowerBoundExpV))) ^ (1 / lowerBoundExpB)) ≤
      sparsity H := by
  set k : ℝ := avgUniformity H
  have hk1 : 1 < k := by linarith
  have hmin1 : min 1 (k - 1) = 1 := min_eq_left (by linarith)
  have hmin2 : min (1 / k) ((k - 1) / 2) = 1 / k := by
    refine min_eq_left ?_
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  have hC : lowerBoundC_kδ k δ = δ * (1 - δ) ^ 2 / (30 * k) := by
    rw [lowerBoundC_kδ_def, hmin2]; ring
  have hpow : (min 1 (k - 1)) ^ (-lowerBoundExpW) = 1 := by rw [hmin1, Real.one_rpow]
  have hbase := isConfiner_sparsity_ge_min hV hE hk1 hδ hε hconf
  rwa [hC, hpow, mul_one] at hbase

/-- **Theorem `TH:lower-bound-epsilon-view`** (case `1 < k < 2`). -/
theorem isConfiner_sparsity_ge_min_lt_two [DecidableEq V] {H : MultiHypergraph V E} {δ ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk1 : 1 < avgUniformity H) (hk2 : avgUniformity H < 2)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - δ ^ avgUniformity H))
    (hconf : IsConfiner H (δ ^ avgUniformity H + ε) δ) :
    min ((δ * (1 - δ) ^ 2 * (avgUniformity H - 1) / 60) * ε⁻¹)
        (((#H.verts : ℝ) / (lowerBoundConstC * avgUniformity H ^ lowerBoundExpA *
          δ ^ (-lowerBoundExpU) * (1 - δ) ^ (-lowerBoundExpV) *
          (avgUniformity H - 1) ^ (-lowerBoundExpW))) ^ (1 / lowerBoundExpB)) ≤
      sparsity H := by
  set k : ℝ := avgUniformity H
  have hmin1 : min 1 (k - 1) = k - 1 := min_eq_right (by linarith)
  have hmin2 : min (1 / k) ((k - 1) / 2) = (k - 1) / 2 := by
    refine min_eq_right ?_
    rw [div_le_div_iff₀ two_pos (by linarith)]
    nlinarith
  have hC : lowerBoundC_kδ k δ = δ * (1 - δ) ^ 2 * (k - 1) / 60 := by
    rw [lowerBoundC_kδ_def, hmin2]; ring
  have hbase := isConfiner_sparsity_ge_min hV hE hk1 hδ hε hconf
  rwa [hC, hmin1] at hbase

end EpsilonView

/-! ### Section 4: Hierarchy of worst-case lower bounds (`CR:all_lower_bounds`) -/

section AllLowerBounds

variable {V E : Type*}

/-- **Corollary `CR:all_lower_bounds` (i)**: for every `(ε, p)`-confiner `H` with `p ∈ (0, 1)`
and `1 / (p (1 - p)) ≤ |V|`, `ε ≥ p ^ avgUniformity H - 2 * avgUniformity H / |V|`. -/
theorem isConfiner_lower_bound_i [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hE : H.edges.Nonempty) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 1 / (p * (1 - p)) ≤ (#H.verts : ℝ)) (hconf : IsConfiner H ε p) :
    p ^ avgUniformity H - 2 * avgUniformity H / (#H.verts : ℝ) ≤ ε :=
  isConfiner_lower_bound_general hE hp.1 hp.2 hn hconf

/-- **Corollary `CR:all_lower_bounds` (ii)**: for every `(ε, p)`-confiner `H` with
`1 < avgUniformity H`, `ε, p ∈ (0, 1)`, and
`lowerBoundConstC * k^a * r^b * p^(-u) * (1 - p)^(-v) * min{1, k - 1}^(-w) ≤ |V|`,
`ε ≥ p^k + min{1 / k, (k - 1) / 2} · p (1 - p)² / (30 r)`. -/
theorem isConfiner_lower_bound_ii [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 < avgUniformity H)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hn : lowerBoundConstC * avgUniformity H ^ lowerBoundExpA * sparsity H ^ lowerBoundExpB *
        p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV) *
        (min 1 (avgUniformity H - 1)) ^ (-lowerBoundExpW) ≤ (#H.verts : ℝ))
    (hconf : IsConfiner H ε p) :
    p ^ avgUniformity H + lowerBoundC_kδ (avgUniformity H) p / sparsity H ≤ ε := by
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
    exists_subset_card_confinementProb_ge_lower_bound hV hE hk1 hp hn
  have hle_lt1 : confinementProb H A < 1 := (hconf A hA_sub hA_card).trans_lt hε.2
  have hmin_lt1 :
      min (p ^ avgUniformity H + lowerBoundC_kδ (avgUniformity H) p / sparsity H) 1 < 1 :=
    hA_conf.trans_lt hle_lt1
  have hmin_eq :
      min (p ^ avgUniformity H + lowerBoundC_kδ (avgUniformity H) p / sparsity H) 1 =
        p ^ avgUniformity H + lowerBoundC_kδ (avgUniformity H) p / sparsity H := by
    by_contra hne
    rw [min_eq_right (le_of_not_gt fun hlt ↦ hne (min_eq_left hlt.le))] at hmin_lt1
    exact lt_irrefl _ hmin_lt1
  rw [hmin_eq] at hA_conf
  exact hA_conf.trans (hconf A hA_sub hA_card)

/-- **Corollary `CR:all_lower_bounds` (iii)**: if every vertex belongs to at least one edge,
`1 ≤ avgUniformity H`, `p ∈ (0, 1)`, and
`(3^t · 7.6 · 10^6) k^t r^t p^(-t) (1 - p)^(-t/2) ≤ |V|` (`t = lowerBoundT`), every
`(ε, p)`-confiner `H` satisfies `ε ≥ f_{k, 3r}(p) - 63200 k⁴ p⁻³ |V|^(-39 / 500)`. -/
theorem isConfiner_lower_bound_iii [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hdeg1 : ∀ v ∈ H.verts, 1 ≤ H.degree v) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hn : ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6)) * avgUniformity H ^ lowerBoundT *
        sparsity H ^ lowerBoundT * p ^ (-lowerBoundT) *
        (1 - p) ^ (-(lowerBoundT / 2)) ≤ (#H.verts : ℝ))
    (hconf : IsConfiner H ε p) :
    f_kr (avgUniformity H) (3 * sparsity H) p -
        63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) ≤
      ε := by
  rw [lowerBoundT_eq_strongSigmaSpecial_inv] at hn
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
    exists_subset_card_confinementProb_ge_strong_i_special hV hE hk1 hdeg1 hp hn
  have hn1 : (1 : ℝ) ≤ (#H.verts : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hpow_le :
      (#H.verts : ℝ) ^ (-strongSigmaSpecial) ≤ (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [strongSigmaSpecial_gt])
  have hcoeff_nn : 0 ≤ 63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) := by
    have := avgUniformity_nonneg H
    have := hp.1.le
    positivity
  have herr_le :
      63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-strongSigmaSpecial) ≤
        63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) :=
    mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
  exact (sub_le_sub_left herr_le _).trans (hA_conf.trans (hconf A hA_sub hA_card))

/-- **Corollary `CR:all_lower_bounds` (iv)**: if `H` is regular or has minimum vertex degree at
least `3`, `1 ≤ avgUniformity H`, `p ∈ (0, 1)`, and
`(7.6 · 10^6) k^t r^t p^(-t) (1 - p)^(-t/2) ≤ |V|` (`t = lowerBoundT`), every `(ε, p)`-confiner
`H` satisfies `ε ≥ f_{k, r}(p) - 63200 k⁴ p⁻³ |V|^(-39 / 500)`. -/
theorem isConfiner_lower_bound_iv [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hn : (7.6 * 10 ^ 6 : ℝ) * avgUniformity H ^ lowerBoundT *
        sparsity H ^ lowerBoundT * p ^ (-lowerBoundT) *
        (1 - p) ^ (-(lowerBoundT / 2)) ≤ (#H.verts : ℝ))
    (hconf : IsConfiner H ε p) :
    f_kr (avgUniformity H) (sparsity H) p -
        63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) ≤
      ε := by
  rw [lowerBoundT_eq_strongSigmaSpecial_inv] at hn
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
    exists_subset_card_confinementProb_ge_strong_ii_special hV hE hk1 hp hmin_or_reg hn
  have hn1 : (1 : ℝ) ≤ (#H.verts : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hpow_le :
      (#H.verts : ℝ) ^ (-strongSigmaSpecial) ≤ (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [strongSigmaSpecial_gt])
  have hcoeff_nn : 0 ≤ 63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) := by
    have := avgUniformity_nonneg H
    have := hp.1.le
    positivity
  have herr_le :
      63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-strongSigmaSpecial) ≤
        63200 * avgUniformity H ^ 4 * p ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) :=
    mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
  exact (sub_le_sub_left herr_le _).trans (hA_conf.trans (hconf A hA_sub hA_card))

/-- Monotonicity chain comparing the four asymptotic lower bounds in `CR:all_lower_bounds`:
`p^k ≤ p^k + c(k, p) / r ≤ f_{k, 3r}(p) ≤ f_{k, r}(p)` for `k > 1`, `r ≥ 1 / k`, `p ∈ [0, 1]`. -/
theorem isConfiner_lower_bound_chain {k r p : ℝ} (hk : 1 < k) (hr : 1 / k ≤ r)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p ^ k ≤ p ^ k + lowerBoundC_kδ k p / r ∧
      p ^ k + lowerBoundC_kδ k p / r ≤ f_kr k (3 * r) p ∧
      f_kr k (3 * r) p ≤ f_kr k r p := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hc_nn : 0 ≤ lowerBoundC_kδ k p := by
    rw [lowerBoundC_kδ_eq_distToPowerConst]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hp.1) (sq_nonneg _))
      (distToPowerConst_pos hk).le
  have h1 : p ^ k ≤ p ^ k + lowerBoundC_kδ k p / r :=
    le_add_of_nonneg_right (div_nonneg hc_nn hr_pos.le)
  have h2 : p ^ k + lowerBoundC_kδ k p / r ≤ f_kr k (3 * r) p := by
    have hf := f_kr_ge_rpow_add hp hk (hr.trans (by linarith : r ≤ 3 * r))
    have hcmp : lowerBoundC_kδ k p / r ≤ distToPowerConst k * (p * (1 - p) ^ 2 / (3 * r)) := by
      rw [lowerBoundC_kδ_eq_distToPowerConst]
      have hd_nn : 0 ≤ distToPowerConst k * (p * (1 - p) ^ 2 / r) :=
        mul_nonneg (distToPowerConst_pos hk).le
          (div_nonneg (mul_nonneg hp.1 (sq_nonneg (1 - p))) hr_pos.le)
      calc (1 / 30 : ℝ) * p * (1 - p) ^ 2 * distToPowerConst k / r
          = (1 / 30 : ℝ) * (distToPowerConst k * (p * (1 - p) ^ 2 / r)) := by ring
        _ ≤ (1 / 3 : ℝ) * (distToPowerConst k * (p * (1 - p) ^ 2 / r)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hd_nn
        _ = distToPowerConst k * (p * (1 - p) ^ 2 / (3 * r)) := by ring
    linarith
  have h3 : f_kr k (3 * r) p ≤ f_kr k r p :=
    f_kr_antitone_in_r hk.le hr (by linarith : r ≤ 3 * r) hp
  exact ⟨h1, h2, h3⟩

end AllLowerBounds

end

end Papers.arxiv_2601_20039
