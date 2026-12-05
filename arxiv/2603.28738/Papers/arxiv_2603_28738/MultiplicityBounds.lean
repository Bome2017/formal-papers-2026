module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Sivashankar, "Upper bound on the
   $k$-th eigenvalue of a graph", arXiv:2603.28738, https://arxiv.org/abs/2603.28738v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2603_28738.Defs
public import Papers.arxiv_2603_28738.EigenvalueBound

/-!
# Second-Eigenvalue Multiplicity Bounds and Average-Degree Eigenvalue Bounds

This module formalizes Section 5.2 of Varun Sivashankar, *Upper bound on the $k$-th eigenvalue of a
graph* (`arXiv:2603.28738v1`): simplicity of `λ_1(G)` on connected graphs, second-eigenvalue
multiplicity bounds, genuine-carrier counterexamples for unguarded prose remarks, and edge-count /
average-degree upper bounds on `λ_k(G)`.

## Main declarations

* `Papers.arxiv_2603_28738.Connected.adjEigenvalues_one_lt_zero`,
  `Papers.arxiv_2603_28738.Connected.eigenvalueMultiplicity_adjEigenvalues_zero`:
  strict spectral gap `λ_2(G) < λ_1(G)` and simplicity of `λ_1(G)` on connected graphs.
* `Papers.arxiv_2603_28738.eigenvalueMultiplicity_second_bounds`,
  `Papers.arxiv_2603_28738.adjEigenvalues_one_eq_adjEigenvalues_multiplicity`,
  `Papers.arxiv_2603_28738.adjEigenvalues_one_le_alphaConst_multiplicity`,
  `Papers.arxiv_2603_28738.Connected.adjEigenvalues_one_eq_adjEigenvalues_multiplicity`,
  `Papers.arxiv_2603_28738.Connected.adjEigenvalues_one_le_alphaConst_multiplicity`:
  repaired shift `λ_2(G) = λ_{m+1}(G)` and bound `λ_2(G) ≤ α_{m+1} |V| - 1`.
* `Papers.arxiv_2603_28738.alphaConst_strictAntiOn`,
  `Papers.arxiv_2603_28738.tendsto_alphaConst_atTop_nhds_zero`,
  `Papers.arxiv_2603_28738.inv_alphaConst_add_one_bounds`,
  `Papers.arxiv_2603_28738.eigenvalueMultiplicity_second_le_sSup`,
  `Papers.arxiv_2603_28738.eigenvalueMultiplicity_second_le_sSup_iff`,
  `Papers.arxiv_2603_28738.eigenvalueMultiplicity_second_le_sq_div`,
  `Papers.arxiv_2603_28738.eigenvalueMultiplicity_second_le_sSup_bounded`:
  monotonicity, `Θ(√m)` scaling and `0`-limit of `α_k`, finite-maximum and quadratic multiplicity
  bounds when `-1 < λ_2(G)`, and unconditional bounded-index `sSup` bound.
* `Papers.arxiv_2603_28738.disjointTriangles6`,
  `Papers.arxiv_2603_28738.not_adjEigenvalues_disjointTriangles6_one_le_alphaConst`,
  `Papers.arxiv_2603_28738.not_bddAbove_multiplicitySet_top_fin_three`:
  genuine-carrier counterexamples `K_3 ⊔ K_3` on `Fin 6` and `K_3` on `Fin 3`.
* `Papers.arxiv_2603_28738.mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_of_nonneg`,
  `Papers.arxiv_2603_28738.not_mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_pathGraph_three`,
  `Papers.arxiv_2603_28738.adjEigenvalues_le_sqrt_two_mul_card_edgeFinset_div`,
  `Papers.arxiv_2603_28738.adjEigenvalues_le_sqrt_sum_degrees_div`,
  `Papers.arxiv_2603_28738.adjEigenvalues_le_sqrt_card_mul_avgDegree_div`:
  edge-count, degree-sum, and average-degree upper bounds on `λ_k(G)`.

## Source correspondence

* `main.tex` lines 566-573 (`Connected.adjEigenvalues_one_lt_zero`,
  `adjEigenvalues_one_eq_adjEigenvalues_multiplicity`,
  `adjEigenvalues_one_le_alphaConst_multiplicity`, `eigenvalueMultiplicity_second_le_sSup`,
  `eigenvalueMultiplicity_second_le_sSup_iff`, `eigenvalueMultiplicity_second_le_sq_div`)
* `main.tex` line 576
  (`mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_of_nonneg`,
  `adjEigenvalues_le_sqrt_two_mul_card_edgeFinset_div`,
  `adjEigenvalues_le_sqrt_card_mul_avgDegree_div`)

## Formalization Notes

* `main.tex` lines 567-571 (`arXiv:2603.28738v1`): `λ_2 = λ_{m+1}`
  and `λ_2 ≤ α_{m+1} n - 1` require `λ_2(G) < λ_1(G)` (`disjointTriangles6` counterexample), and
  taking `max { i ≥ 1 : λ_2(G) + 1 ≤ α_{i+1} n }` over unbounded `i ≥ 1` requires `-1 < λ_2(G)`
  (`not_bddAbove_multiplicitySet_top_fin_three` on `K_3`).
* `main.tex` line 576 (`arXiv:2603.28738v1`): `k λ_k(G)^2 ≤ 2 e`
  requires `0 ≤ λ_k(G)` (`not_mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_pathGraph_three`),
  whereas `λ_k(G) ≤ √(n d / k)` holds unconditionally.
-/

public section

namespace Papers.arxiv_2603_28738

open scoped Matrix Polynomial

/-! ### 1. Simplicity of the Top Eigenvalue on Connected Graphs -/

private theorem adjMatrix_real_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

private theorem entry_ne_zero_of_mulVec_eq_adjSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u : V → ℝ} (hu : u ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ u = G.adjSpectralRadius • u) (i : V) : u i ≠ 0 := by
  have : Nonempty V := hG.nonempty
  let absu : V → ℝ := fun j ↦ |u j|
  have habsu_ne : absu ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu; exact Function.ne_iff.mpr ⟨j, abs_ne_zero.mpr hj⟩
  have habsu_dot : absu ⬝ᵥ absu = u ⬝ᵥ u := Finset.sum_congr rfl fun j _ ↦ abs_mul_abs_self (u j)
  have hray_u : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) = G.adjSpectralRadius * (absu ⬝ᵥ absu) := by
    rw [heig, dotProduct_smul, smul_eq_mul, habsu_dot]
  have hle_abs : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ absu ⬝ᵥ (G.adjMatrix ℝ *ᵥ absu) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    have h1 := le_abs_self (u a * (G.adjMatrix ℝ a b * u b))
    rwa [abs_mul, abs_mul, abs_of_nonneg (adjMatrix_real_nonneg G a b)] at h1
  have hmax_eq : absu ⬝ᵥ (G.adjMatrix ℝ *ᵥ absu) =
      (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (absu ⬝ᵥ absu) := by
    rw [← G.adjSpectralRadius_eq_maxEigenvalue]
    linarith [G.adjSpectralRadius_dotProduct_mulVec_le absu]
  have habsu_eig : G.adjMatrix ℝ *ᵥ absu = G.adjSpectralRadius • absu := by
    rw [G.adjSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hmax_eq
  exact abs_ne_zero.mp
    (hG.pos_of_adjMatrix_mulVec_eq_smul (fun j ↦ abs_nonneg (u j)) habsu_ne habsu_eig i).ne'

section SecondEigenvalueMultiplicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On every connected finite simple graph `G` with `|V| ≥ 2`, `λ_2(G) < λ_1(G)`. -/
theorem Connected.adjEigenvalues_one_lt_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩ := by
  have : Nonempty V := hG.nonempty
  let k₀ : Fin (Fintype.card V) := ⟨0, by omega⟩; let k₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  refine lt_of_le_of_ne (G.adjEigenvalues_antitone (show k₀ ≤ k₁ by simp [k₀, k₁])) fun heq ↦ ?_
  have hρ₀ := G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
  let hA := G.isHermitian_adjMatrix_real
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b₀ := hA.eigenvectorBasis (e k₀); let b₁ := hA.eigenvectorBasis (e k₁)
  have hb₀_eig : G.adjMatrix ℝ *ᵥ b₀.ofLp = G.adjSpectralRadius • b₀.ofLp := by
    have h := hA.mulVec_eigenvectorBasis (e k₀)
    rwa [hA.eigenvalues_apply_equivOfCardEq k₀, ← SimpleGraph.adjEigenvalues_def, hρ₀] at h
  have hb₁_eig : G.adjMatrix ℝ *ᵥ b₁.ofLp = G.adjSpectralRadius • b₁.ofLp := by
    have h := hA.mulVec_eigenvectorBasis (e k₁)
    rwa [hA.eigenvalues_apply_equivOfCardEq k₁, ← SimpleGraph.adjEigenvalues_def, heq, hρ₀] at h
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal
  have hb₀_dot : b₀.ofLp ⬝ᵥ b₀.ofLp = 1 := by
    have h := horth (e k₀) (e k₀); rw [PiLp.inner_apply] at h; simpa [dotProduct, sq] using h
  have hk_ne : e k₁ ≠ e k₀ := e.injective.ne (Fin.ne_of_val_ne (by norm_num [k₀, k₁]))
  have hb₁₀_dot : b₁.ofLp ⬝ᵥ b₀.ofLp = 0 := by
    have h := horth (e k₁) (e k₀); rw [PiLp.inner_apply] at h
    simpa [dotProduct, mul_comm, hk_ne] using h
  have hb₁_dot : b₁.ofLp ⬝ᵥ b₁.ofLp = 1 := by
    have h := horth (e k₁) (e k₁); rw [PiLp.inner_apply] at h; simpa [dotProduct, sq] using h
  let i₀ : V := e k₀
  have hb₁_i₀ := entry_ne_zero_of_mulVec_eq_adjSpectralRadius hG
    (fun h0 ↦ by simp [h0] at hb₁_dot) hb₁_eig i₀
  let u : V → ℝ := (b₁.ofLp i₀) • b₀.ofLp - (b₀.ofLp i₀) • b₁.ofLp
  have hu_eig : G.adjMatrix ℝ *ᵥ u = G.adjSpectralRadius • u := by
    dsimp only [u]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hb₀_eig, hb₁_eig,
      smul_sub, smul_comm (b₁.ofLp i₀), smul_comm (b₀.ofLp i₀)]
  have hu_dot : u ⬝ᵥ b₀.ofLp = b₁.ofLp i₀ := by
    simp only [u, sub_dotProduct, smul_dotProduct, hb₀_dot, hb₁₀_dot, smul_eq_mul, mul_one,
      mul_zero, sub_zero]
  exact entry_ne_zero_of_mulVec_eq_adjSpectralRadius hG
    (fun h0 ↦ hb₁_i₀ (by simpa [h0] using hu_dot.symm)) hu_eig i₀
    (by simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- On every connected finite simple graph `G` with `|V| ≥ 1`, `λ_1(G)` has multiplicity `1`. -/
theorem Connected.eigenvalueMultiplicity_adjEigenvalues_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 1 ≤ Fintype.card V) :
    G.eigenvalueMultiplicity (G.adjEigenvalues ⟨0, by omega⟩) = 1 := by
  rw [SimpleGraph.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
  suffices (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.adjEigenvalues i = G.adjEigenvalues ⟨0, by omega⟩) = {⟨0, by omega⟩} by
    rw [this, Finset.card_singleton]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ rfl⟩
  by_contra hne
  have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
  linarith [Connected.adjEigenvalues_one_lt_zero hG (by omega),
    G.adjEigenvalues_antitone (show (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i from hi_pos)]

/-! ### 2. Repaired Second-Eigenvalue Multiplicity Shift and Upper Bounds -/

/-- Whenever `λ_2(G) < λ_1(G)` on `|V| ≥ 2` vertices, `1 ≤ m` and `m + 1 ≤ |V|` for the
multiplicity `m` of `λ_2(G)`. -/
theorem eigenvalueMultiplicity_second_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V)
    (hgap : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩) :
    1 ≤ G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) ∧
      G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) + 1 ≤ Fintype.card V := by
  rw [SimpleGraph.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
  refine ⟨Finset.card_pos.mpr ⟨⟨1, by omega⟩, by simp⟩, ?_⟩
  let k₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hsub : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.adjEigenvalues i = G.adjEigenvalues ⟨1, by omega⟩) ⊆ Finset.univ.erase k₀ := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_erase.mpr ⟨fun hi0 ↦ by subst hi0; exact hgap.ne' hi, Finset.mem_univ i⟩
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (Finset.mem_univ k₀))
  rw [Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- Whenever `λ_2(G) < λ_1(G)` on `|V| ≥ 2` vertices, `λ_2(G) = λ_{m+1}(G)` (at `0`-based index
`m`), where `m` is the multiplicity of `λ_2(G)`. -/
theorem adjEigenvalues_one_eq_adjEigenvalues_multiplicity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V)
    (hgap : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩) :
    G.adjEigenvalues ⟨1, by omega⟩ =
      G.adjEigenvalues ⟨G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩),
        Nat.lt_of_succ_le (eigenvalueMultiplicity_second_bounds hV hgap).2⟩ := by
  rcases eigenvalueMultiplicity_second_bounds hV hgap with ⟨hm1, hmn⟩
  set θ := G.adjEigenvalues ⟨1, by omega⟩; set m := G.eigenvalueMultiplicity θ
  let km : Fin (Fintype.card V) := ⟨m, by omega⟩
  refine le_antisymm ?_
    (G.adjEigenvalues_antitone (show (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ km from hm1))
  by_contra! hlt
  let F := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = θ
  have hF_card : F.card = m :=
    (SimpleGraph.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues G θ).symm
  have himg : F.image Fin.val ⊆ Finset.Ico 1 m := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi_eq : G.adjEigenvalues i = θ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · by_contra h0
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hi0] at hi_eq; exact hgap.ne' hi_eq
    · by_contra hge
      linarith [G.adjEigenvalues_antitone (show km ≤ i from Nat.not_lt.mp hge)]
  have hcard_le := (Finset.card_image_of_injective F Fin.val_injective).symm.trans_le
    ((Finset.card_le_card himg).trans_eq (Nat.card_Ico 1 m))
  omega

/-- Whenever `λ_2(G) < λ_1(G)` on `|V| ≥ 2` vertices, `λ_2(G) ≤ α_{m+1} |V| - 1`, where `m` is the
multiplicity of `λ_2(G)`. -/
theorem adjEigenvalues_one_le_alphaConst_multiplicity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V)
    (hgap : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩) :
    G.adjEigenvalues ⟨1, by omega⟩ ≤
      alphaConst (G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) + 1) *
        (Fintype.card V : ℝ) - 1 := by
  rcases eigenvalueMultiplicity_second_bounds hV hgap with ⟨hm1, hmn⟩
  exact (adjEigenvalues_one_eq_adjEigenvalues_multiplicity hV hgap).trans_le
    (adjEigenvalues_le_alphaConst_mul_sub_one G
      (k := G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) + 1) (by omega) hmn)

/-- For every connected graph `G` with `|V| ≥ 2`, `λ_2(G) = λ_{m+1}(G)`. -/
theorem Connected.adjEigenvalues_one_eq_adjEigenvalues_multiplicity {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    G.adjEigenvalues ⟨1, by omega⟩ =
      G.adjEigenvalues ⟨G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩),
        Nat.lt_of_succ_le (eigenvalueMultiplicity_second_bounds hV
          (Connected.adjEigenvalues_one_lt_zero hG hV)).2⟩ :=
  Papers.arxiv_2603_28738.adjEigenvalues_one_eq_adjEigenvalues_multiplicity hV
    (Connected.adjEigenvalues_one_lt_zero hG hV)

/-- For every connected graph `G` with `|V| ≥ 2`, `λ_2(G) ≤ α_{m+1} |V| - 1`. -/
theorem Connected.adjEigenvalues_one_le_alphaConst_multiplicity {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    G.adjEigenvalues ⟨1, by omega⟩ ≤
      alphaConst (G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) + 1) *
        (Fintype.card V : ℝ) - 1 :=
  Papers.arxiv_2603_28738.adjEigenvalues_one_le_alphaConst_multiplicity hV
    (Connected.adjEigenvalues_one_lt_zero hG hV)

end SecondEigenvalueMultiplicity

/-! ### 3. Asymptotics of `α_k` and Finite-Maximum Multiplicity Formulation -/

private theorem alphaConst_eq_div_sqrt_form {k : ℕ} (hk : 2 ≤ k) :
    alphaConst k =
      (1 + Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) - 1)) / (2 * (1 + Real.sqrt ((k : ℝ) + 1))) := by
  rw [← betaConst_pred_div_eq_alphaConst hk, betaConst_def,
    show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by simpa using Nat.cast_sub (by omega : 1 ≤ k),
    show (k : ℝ) - 1 + 2 = (k : ℝ) + 1 by ring]
  have hr : (k : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  have hs : 1 + Real.sqrt ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- `alphaConst` is strictly decreasing on `{k : ℕ | 2 ≤ k}`. -/
theorem alphaConst_strictAntiOn : StrictAntiOn alphaConst (Set.Ici 2) := by
  intro j hj k hk hjk; rw [Set.mem_Ici] at hj hk
  rw [alphaConst_eq_div_sqrt_form hj, alphaConst_eq_div_sqrt_form hk]
  set r₁ : ℝ := (j : ℝ) - 1; set r₂ : ℝ := (k : ℝ) - 1
  set s₁ : ℝ := Real.sqrt ((j : ℝ) + 1); set s₂ : ℝ := Real.sqrt ((k : ℝ) + 1)
  have hr₁_pos : 0 < r₁ := by have : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj; linarith
  have hr₁₂ : r₁ < r₂ := by have : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk; linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hs₁₂ : s₁ < s₂ := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hsq_lt : (s₂ / r₂) ^ 2 < (s₁ / r₁) ^ 2 := by
    have hs₁_sq : s₁ ^ 2 = r₁ + 2 := by rw [Real.sq_sqrt (by positivity)]; dsimp [r₁]; ring
    have hs₂_sq : s₂ ^ 2 = r₂ + 2 := by rw [Real.sq_sqrt (by positivity)]; dsimp [r₂]; ring
    rw [div_pow, div_pow, hs₁_sq, hs₂_sq, div_lt_div_iff₀ (sq_pos_of_pos hr₂_pos)
      (sq_pos_of_pos hr₁_pos)]
    nlinarith [mul_pos (sub_pos.mpr hr₁₂) (mul_pos hr₁_pos hr₂_pos),
      mul_pos (sub_pos.mpr hr₁₂) hr₁_pos, mul_pos (sub_pos.mpr hr₁₂) hr₂_pos]
  have hratio_lt : s₂ / r₂ < s₁ / r₁ := by
    have hnn₁ : 0 ≤ s₁ / r₁ := by positivity
    by_contra! hle; nlinarith [sq_nonneg (s₂ / r₂ - s₁ / r₁)]
  exact (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)).trans
    (div_lt_div_of_pos_right (by linarith) (by positivity))

/-- As `k → ∞`, `α_k` converges to `0`. -/
theorem tendsto_alphaConst_atTop_nhds_zero :
    Filter.Tendsto alphaConst Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_ge ((1 / ε) ^ 2)
  refine ⟨K + 2, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hk_gt : (1 / ε) ^ 2 < (k : ℝ) - 1 := by
    have hk_cast : (K : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsqrt_gt : 1 / ε < 2 * Real.sqrt ((k : ℝ) - 1) := by
    have h1 : 1 / ε = Real.sqrt ((1 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    have h2 := Real.sqrt_lt_sqrt (by positivity) hk_gt
    have h3 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith [sq_nonneg (1 / ε)])
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (alphaConst_pos hk2)]
  exact (alphaConst_le_nikiforovUniversalBound hk2).trans_lt
    (by simpa using one_div_lt_one_div_of_lt (by positivity : 0 < 1 / ε) hsqrt_gt)

/-- Explicit two-sided `Θ(√m)` bounds on `1 / α_{m+1}`: for `m ≥ 1`, `2 √m ≤ 1 / α_{m+1} ≤ 4 √m`. -/
theorem inv_alphaConst_add_one_bounds {m : ℕ} (hm : 1 ≤ m) :
    2 * Real.sqrt (m : ℝ) ≤ 1 / alphaConst (m + 1) ∧
      1 / alphaConst (m + 1) ≤ 4 * Real.sqrt (m : ℝ) := by
  have hm2 : 2 ≤ m + 1 := by omega
  have hpos : 0 < alphaConst (m + 1) := alphaConst_pos hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  refine ⟨?_, ?_⟩
  · have hub := alphaConst_le_nikiforovUniversalBound hm2
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring] at hub
    exact (le_one_div (by positivity) hpos).mpr hub
  · rw [one_div_le hpos (by positivity), alphaConst_def,
      show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
      le_div_iff₀ (by nlinarith : 0 < 2 * ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1)),
      one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    have hprod : (m : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 2) :=
      (Real.mul_self_sqrt hm_pos.le).symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hsqrt_pos.le)
    have hsqrt_ge_one : 1 ≤ Real.sqrt (m : ℝ) := by
      simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hm)
    have hexp : (((m : ℝ) + 1 - 2) * Real.sqrt ((m : ℝ) + 1 + 1) + 2) * (4 * Real.sqrt (m : ℝ)) =
        4 * ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 2)) +
          8 * Real.sqrt (m : ℝ) := by rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]; ring
    nlinarith [sq_nonneg ((m : ℝ) - 3 / 2)]

private theorem le_sq_div_of_le_alphaConst_mul {i : ℕ} (hi : 1 ≤ i) {b n : ℝ} (hb : 0 < b)
    (hn : 0 ≤ n) (hle : b ≤ alphaConst (i + 1) * n) : (i : ℝ) ≤ (n / (2 * b)) ^ 2 := by
  have hub := alphaConst_le_nikiforovUniversalBound (k := i + 1) (by omega)
  rw [show ((i + 1 : ℕ) : ℝ) - 1 = (i : ℝ) by push_cast; ring] at hub
  have h1 : b ≤ n / (2 * Real.sqrt (i : ℝ)) :=
    (hle.trans (mul_le_mul_of_nonneg_right hub hn)).trans_eq (one_div_mul_eq_div _ _)
  have hsqrt_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h2 : Real.sqrt (i : ℝ) ≤ n / (2 * b) := by
    rw [le_div_iff₀ (by positivity)] at h1; rw [le_div_iff₀ (by positivity)]; linarith
  exact (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ hsqrt_pos.le h2 2)

section MultiplicitySupSet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `-1 < λ_2(G)`, `{i : ℕ | 1 ≤ i ∧ λ_2(G) + 1 ≤ α_{i+1} |V|}` is finite. -/
theorem finite_secondEigenvalueMultiplicitySet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hgt : -1 < G.adjEigenvalues ⟨1, by omega⟩) :
    {i : ℕ | 1 ≤ i ∧
      G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (i + 1) * (Fintype.card V : ℝ)}.Finite :=
  (Set.finite_Iic
    (Nat.floor (((Fintype.card V : ℝ) / (2 * (G.adjEigenvalues ⟨1, by omega⟩ + 1))) ^ 2))).subset
    fun _ ⟨hi1, hle⟩ ↦
      Nat.le_floor (le_sq_div_of_le_alphaConst_mul hi1 (by linarith) (by positivity) hle)

/-- When `-1 < λ_2(G)`, `{i : ℕ | 1 ≤ i ∧ λ_2(G) + 1 ≤ α_{i+1} |V|}` is bounded above. -/
theorem bddAbove_secondEigenvalueMultiplicitySet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hgt : -1 < G.adjEigenvalues ⟨1, by omega⟩) :
    BddAbove {i : ℕ | 1 ≤ i ∧
      G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (i + 1) * (Fintype.card V : ℝ)} :=
  (finite_secondEigenvalueMultiplicitySet hV hgt).bddAbove

/-- When `λ_2(G) < λ_1(G)` on `|V| ≥ 2` vertices, `{i : ℕ | 1 ≤ i ∧ λ_2(G) + 1 ≤ α_{i+1} |V|}`
is nonempty. -/
theorem nonempty_secondEigenvalueMultiplicitySet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V)
    (hgap : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩) :
    {i : ℕ | 1 ≤ i ∧
      G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (i + 1) * (Fintype.card V : ℝ)}.Nonempty :=
  ⟨G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩),
    (eigenvalueMultiplicity_second_bounds hV hgap).1,
    by linarith [adjEigenvalues_one_le_alphaConst_multiplicity hV hgap]⟩

/-- Repaired finite-maximum bound on the multiplicity of `λ_2(G)` when `λ_2(G) < λ_1(G)` and
`-1 < λ_2(G)`. -/
theorem eigenvalueMultiplicity_second_le_sSup {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V)
    (hgap : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩)
    (hgt : -1 < G.adjEigenvalues ⟨1, by omega⟩) :
    G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) ≤
      sSup {i : ℕ | 1 ≤ i ∧
        G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (i + 1) * (Fintype.card V : ℝ)} := by
  refine le_csSup (bddAbove_secondEigenvalueMultiplicitySet hV hgt)
    ⟨(eigenvalueMultiplicity_second_bounds hV hgap).1, ?_⟩
  linarith [adjEigenvalues_one_le_alphaConst_multiplicity hV hgap]

/-- Connected-graph specialization of `eigenvalueMultiplicity_second_le_sSup`. -/
theorem Connected.eigenvalueMultiplicity_second_le_sSup {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (hgt : -1 < G.adjEigenvalues ⟨1, by omega⟩) :
    G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) ≤
      sSup {i : ℕ | 1 ≤ i ∧
        G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (i + 1) * (Fintype.card V : ℝ)} :=
  Papers.arxiv_2603_28738.eigenvalueMultiplicity_second_le_sSup hV
    (Connected.adjEigenvalues_one_lt_zero hG hV) hgt

/-- Equivalence between `λ_2(G) ≤ α_{i+1} |V| - 1` and `i ≤ sSup S` for `i ≥ 1` when `-1 < λ_2(G)`
and `S` is nonempty. -/
theorem eigenvalueMultiplicity_second_le_sSup_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hgt : -1 < G.adjEigenvalues ⟨1, by omega⟩)
    (hne : {j : ℕ | 1 ≤ j ∧
      G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (j + 1) * (Fintype.card V : ℝ)}.Nonempty)
    {i : ℕ} (hi : 1 ≤ i) :
    G.adjEigenvalues ⟨1, by omega⟩ ≤ alphaConst (i + 1) * (Fintype.card V : ℝ) - 1 ↔
      i ≤ sSup {j : ℕ | 1 ≤ j ∧
        G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (j + 1) * (Fintype.card V : ℝ)} := by
  set S := {j : ℕ | 1 ≤ j ∧
    G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (j + 1) * (Fintype.card V : ℝ)}
  have hbdd : BddAbove S := bddAbove_secondEigenvalueMultiplicitySet hV hgt
  refine ⟨fun hle ↦ le_csSup hbdd ⟨hi, by linarith⟩, fun hi_le ↦ ?_⟩
  rcases Nat.sSup_mem hne hbdd with ⟨hs1, hs_le⟩
  have hanti : alphaConst (sSup S + 1) ≤ alphaConst (i + 1) :=
    alphaConst_strictAntiOn.antitoneOn (by simp; omega) (by simp; omega) (by omega)
  linarith [mul_le_mul_of_nonneg_right hanti (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ))]

/-- Explicit quadratic `O((|V| / (λ_2(G) + 1))^2)` multiplicity bound when `λ_2(G) < λ_1(G)` and
`-1 < λ_2(G)`: `m ≤ (|V| / (2 (λ_2(G) + 1)))^2`. -/
theorem eigenvalueMultiplicity_second_le_sq_div {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V)
    (hgap : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩)
    (hgt : -1 < G.adjEigenvalues ⟨1, by omega⟩) :
    (G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) : ℝ) ≤
      ((Fintype.card V : ℝ) / (2 * (G.adjEigenvalues ⟨1, by omega⟩ + 1))) ^ 2 := by
  refine le_sq_div_of_le_alphaConst_mul (eigenvalueMultiplicity_second_bounds hV hgap).1
    (by linarith) (by positivity) ?_
  linarith [adjEigenvalues_one_le_alphaConst_multiplicity hV hgap]

/-- Bounded-index `sSup` multiplicity bound requiring `λ_2(G) < λ_1(G)` without `-1 < λ_2(G)`. -/
theorem eigenvalueMultiplicity_second_le_sSup_bounded {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V)
    (hgap : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩) :
    G.eigenvalueMultiplicity (G.adjEigenvalues ⟨1, by omega⟩) ≤
      sSup {i : ℕ | 1 ≤ i ∧ i ≤ Fintype.card V - 1 ∧
        G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (i + 1) * (Fintype.card V : ℝ)} := by
  have hbdd : BddAbove {i : ℕ | 1 ≤ i ∧ i ≤ Fintype.card V - 1 ∧
      G.adjEigenvalues ⟨1, by omega⟩ + 1 ≤ alphaConst (i + 1) * (Fintype.card V : ℝ)} :=
    ⟨Fintype.card V - 1, fun _ hi ↦ hi.2.1⟩
  rcases eigenvalueMultiplicity_second_bounds hV hgap with ⟨hm1, hmn⟩
  refine le_csSup hbdd ⟨hm1, by omega, ?_⟩
  linarith [adjEigenvalues_one_le_alphaConst_multiplicity hV hgap]

end MultiplicitySupSet

/-! ### 4. Genuine-Carrier Counterexamples for Unguarded Section 5.2 Remarks -/

/-- The disconnected simple graph `K_3 ⊔ K_3` on `Fin 6` (`{0, 1, 2}` and `{3, 4, 5}`). -/
def disjointTriangles6 : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.1 < 3 ↔ j.1 < 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem disjointTriangles6_adj (i j : Fin 6) :
    disjointTriangles6.Adj i j ↔ i ≠ j ∧ (i.1 < 3 ↔ j.1 < 3) := by rfl

/-- Decidability of adjacency in `disjointTriangles6`. -/
instance instDecidableRelDisjointTriangles6Adj : DecidableRel disjointTriangles6.Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ (i.1 < 3 ↔ j.1 < 3)) (disjointTriangles6_adj i j).symm

private theorem walk_lt_three_iff_disjointTriangles6 {u v : Fin 6}
    (w : disjointTriangles6.Walk u v) : u.1 < 3 ↔ v.1 < 3 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.trans ih

/-- `disjointTriangles6` (`K_3 ⊔ K_3` on `Fin 6`) is disconnected. -/
theorem not_connected_disjointTriangles6 : ¬ disjointTriangles6.Connected := fun hconn ↦ by
  rcases hconn (0 : Fin 6) (3 : Fin 6) with ⟨w⟩
  have h := walk_lt_three_iff_disjointTriangles6 w; simp at h

private def sumTopFinThreeIsoDisjointTriangles6 :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ≃g disjointTriangles6 where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    have hl : ∀ a : Fin 3, (finSumFinEquiv (Sum.inl a : Fin 3 ⊕ Fin 3)).1 < 3 := by decide
    have hr : ∀ b : Fin 3, ¬ (finSumFinEquiv (Sum.inr b : Fin 3 ⊕ Fin 3)).1 < 3 := by decide
    intro x y; rcases x with a | a <;> rcases y with b | b <;>
      simp [hl, hr, EmbeddingLike.apply_eq_iff_eq]

private theorem adjEigenvalues_disjointTriangles6_dichotomy (i : Fin (Fintype.card (Fin 6))) :
    disjointTriangles6.adjEigenvalues i = 2 ∨ disjointTriangles6.adjEigenvalues i = -1 := by
  have heval := disjointTriangles6.eval_charpoly_adjMatrix_adjEigenvalues i
  rw [← sumTopFinThreeIsoDisjointTriangles6.charpoly_adjMatrix_eq ℝ,
    SimpleGraph.charpoly_adjMatrix_sum, SimpleGraph.charpoly_adjMatrix_top_fin_three] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, mul_eq_zero,
    pow_eq_zero_iff (by decide : 2 ≠ 0)] at heval
  rcases heval with (h | h) | (h | h) <;> [left; right; left; right] <;> linarith

private theorem eigenvalueMultiplicity_disjointTriangles6_two :
    disjointTriangles6.eigenvalueMultiplicity 2 = 2 := by
  rw [← sumTopFinThreeIsoDisjointTriangles6.eigenvalueMultiplicity_eq,
    SimpleGraph.eigenvalueMultiplicity_def, SimpleGraph.spectrumMultiset_def,
    SimpleGraph.charpoly_adjMatrix_sum,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero),
    Multiset.count_add, ← SimpleGraph.spectrumMultiset_def,
    ← SimpleGraph.eigenvalueMultiplicity_def,
    SimpleGraph.eigenvalueMultiplicity_top_fin_three_two]

private theorem adjEigenvalues_disjointTriangles6_vals :
    disjointTriangles6.adjEigenvalues ⟨0, by decide⟩ = 2 ∧
      disjointTriangles6.adjEigenvalues ⟨1, by decide⟩ = 2 ∧
      disjointTriangles6.adjEigenvalues ⟨2, by decide⟩ = -1 := by
  classical
  have hcard := SimpleGraph.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues
    disjointTriangles6 2
  rw [eigenvalueMultiplicity_disjointTriangles6_two] at hcard
  have h1 : disjointTriangles6.adjEigenvalues ⟨1, by decide⟩ = 2 := by
    rcases adjEigenvalues_disjointTriangles6_dichotomy ⟨1, by decide⟩ with h | h
    · exact h
    · exfalso
      have hsub : (Finset.univ.filter fun i ↦ disjointTriangles6.adjEigenvalues i = 2) ⊆
          {⟨0, by decide⟩} := fun i hi ↦ Finset.mem_singleton.mpr (by
        by_contra hne
        have hle : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 6))) ≤ i :=
          Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
        linarith [disjointTriangles6.adjEigenvalues_antitone hle, (Finset.mem_filter.mp hi).2])
      have hle_one := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _); omega
  have h0 : disjointTriangles6.adjEigenvalues ⟨0, by decide⟩ = 2 := by
    rcases adjEigenvalues_disjointTriangles6_dichotomy ⟨0, by decide⟩ with h | h
    · exact h
    · linarith [disjointTriangles6.adjEigenvalues_antitone
        (show (⟨0, by decide⟩ : Fin (Fintype.card (Fin 6))) ≤ ⟨1, by decide⟩ by decide)]
  refine ⟨h0, h1, ?_⟩
  rcases adjEigenvalues_disjointTriangles6_dichotomy ⟨2, by decide⟩ with h2 | h2
  · exfalso
    let S : Finset (Fin (Fintype.card (Fin 6))) :=
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
    have hS_sub : S ⊆ Finset.univ.filter fun i ↦ disjointTriangles6.adjEigenvalues i = 2 := by
      intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rcases hi with rfl | rfl | rfl <;> assumption
    have hle_two : S.card ≤ 2 := (Finset.card_le_card hS_sub).trans_eq hcard.symm
    have hScard : S.card = 3 := by decide
    omega
  · exact h2

/-- On `disjointTriangles6` (`K_3 ⊔ K_3` on `Fin 6`), `λ_1 = 2`. -/
theorem adjEigenvalues_disjointTriangles6_zero :
    disjointTriangles6.adjEigenvalues ⟨0, by decide⟩ = 2 :=
  adjEigenvalues_disjointTriangles6_vals.1

/-- On `disjointTriangles6` (`K_3 ⊔ K_3` on `Fin 6`), `λ_2 = 2`. -/
theorem adjEigenvalues_disjointTriangles6_one :
    disjointTriangles6.adjEigenvalues ⟨1, by decide⟩ = 2 :=
  adjEigenvalues_disjointTriangles6_vals.2.1

/-- On `disjointTriangles6`, the multiplicity `m` of `λ_2 = 2` equals `2`. -/
theorem eigenvalueMultiplicity_disjointTriangles6_second :
    disjointTriangles6.eigenvalueMultiplicity (disjointTriangles6.adjEigenvalues ⟨1, by decide⟩) =
      2 := by
  rw [adjEigenvalues_disjointTriangles6_one, eigenvalueMultiplicity_disjointTriangles6_two]

/-- On `disjointTriangles6`, `λ_3 = λ_{m+1} = -1`. -/
theorem adjEigenvalues_disjointTriangles6_two :
    disjointTriangles6.adjEigenvalues ⟨2, by decide⟩ = -1 :=
  adjEigenvalues_disjointTriangles6_vals.2.2

/-- Disconnected counterexample to `λ_{m+1}(G) = λ_2(G)` on `disjointTriangles6`. -/
theorem adjEigenvalues_disjointTriangles6_two_ne_one :
    disjointTriangles6.adjEigenvalues ⟨2, by decide⟩ ≠
      disjointTriangles6.adjEigenvalues ⟨1, by decide⟩ := by
  rw [adjEigenvalues_disjointTriangles6_two, adjEigenvalues_disjointTriangles6_one]; norm_num

/-- Disconnected counterexample to `λ_2(G) ≤ α_{m+1} |V| - 1` on `disjointTriangles6`. -/
theorem not_adjEigenvalues_disjointTriangles6_one_le_alphaConst :
    ¬ (disjointTriangles6.adjEigenvalues ⟨1, by decide⟩ ≤ alphaConst (2 + 1) * (6 : ℝ) - 1) := by
  rw [adjEigenvalues_disjointTriangles6_one, show 2 + 1 = 3 from rfl, alphaConst_three]; norm_num

/-- The complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) is connected. -/
theorem connected_top_fin_three : (⊤ : SimpleGraph (Fin 3)).Connected :=
  ⟨fun u v ↦ if huv : u = v then huv ▸ ⟨.nil⟩ else ⟨SimpleGraph.Walk.cons huv .nil⟩⟩

/-- On the connected complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`), `λ_2(K_3) = -1`. -/
theorem adjEigenvalues_top_fin_three_one :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨1, by decide⟩ = -1 :=
  adjEigenvalues_completeGraph_one_eq_neg_one (by decide)

/-- Connected counterexample to boundedness of `{i ≥ 1 | λ_2(G) + 1 ≤ α_{i+1} |V|}` without
`-1 < λ_2(G)`: on `K_3`, the set contains every `i ≥ 1` and is not bounded above. -/
theorem not_bddAbove_multiplicitySet_top_fin_three :
    ¬ BddAbove {i : ℕ | 1 ≤ i ∧
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨1, by decide⟩ + 1 ≤
        alphaConst (i + 1) * (3 : ℝ)} := by
  rintro ⟨B, hB⟩
  have hle : max B 1 + 1 ≤ B := hB ⟨by omega, by
    rw [adjEigenvalues_top_fin_three_one]
    linarith [alphaConst_pos (k := max B 1 + 1 + 1) (by omega)]⟩
  omega

/-! ### 5. Edge-Count and Average-Degree Upper Bounds on `λ_k(G)` -/

section AverageDegreeBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every finite simple graph `G` and `1 ≤ k ≤ |V|` with `0 ≤ λ_k(G)`,
`k λ_k(G)^2 ≤ 2 |E(G)|`. -/
theorem mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_of_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ Fintype.card V)
    (hnn : 0 ≤ G.adjEigenvalues ⟨k - 1, by omega⟩) :
    (k : ℝ) * G.adjEigenvalues ⟨k - 1, by omega⟩ ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by
  let emb := Fin.castLEEmb hn
  have hterm : ∀ j : Fin k,
      G.adjEigenvalues ⟨k - 1, by omega⟩ ^ 2 ≤ G.adjEigenvalues (emb j) ^ 2 := fun j ↦
    pow_le_pow_left₀ hnn
      (G.adjEigenvalues_antitone (Fin.le_iff_val_le_val.mpr (by simp [emb]; omega))) 2
  calc
    (k : ℝ) * G.adjEigenvalues ⟨k - 1, by omega⟩ ^ 2
      = ∑ _ : Fin k, G.adjEigenvalues ⟨k - 1, by omega⟩ ^ 2 := by simp
    _ ≤ ∑ j : Fin k, G.adjEigenvalues (emb j) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ i ∈ Finset.univ.map emb, G.adjEigenvalues i ^ 2 :=
          (Finset.sum_map Finset.univ emb fun i ↦ G.adjEigenvalues i ^ 2).symm
    _ ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = 2 * (G.edgeFinset.card : ℝ) := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset

/-- Counterexample showing `0 ≤ λ_k(G)` is required in
`mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_of_nonneg`: on `pathGraph 3` at `k = 3`,
`3 λ_3(P_3)^2 = 6 > 4 = 2 |E(P_3)|`. -/
theorem not_mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_pathGraph_three :
    ¬ ((3 : ℝ) * (SimpleGraph.pathGraph 3).adjEigenvalues ⟨2, by decide⟩ ^ 2 ≤
      2 * ((SimpleGraph.pathGraph 3).edgeFinset.card : ℝ)) := by
  have hv2 : (SimpleGraph.pathGraph 3).adjEigenvalues ⟨2, by decide⟩ = -Real.sqrt 2 := by
    have h := SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 3 2
    have hidx : Fin.cast (Fintype.card_fin 3).symm (2 : Fin 3) = ⟨2, by decide⟩ := Fin.ext rfl
    rw [hidx, SimpleGraph.pathAdjEigenvalue_apply, Fin.val_two] at h; push_cast at h
    have hcos : Real.cos ((2 + 1) * Real.pi / (3 + 1)) = -(Real.sqrt 2 / 2) := by
      rw [show (2 + 1) * Real.pi / (3 + 1) = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [hcos] at h; linarith
  have hedge : (SimpleGraph.pathGraph 3).edgeFinset.card = 2 := by decide
  have hsq : (-Real.sqrt 2) ^ 2 = 2 := by rw [neg_sq, Real.sq_sqrt (by positivity)]
  rw [hv2, hsq, hedge]; norm_num

/-- Unconditional edge-count upper bound: for `1 ≤ k ≤ |V|`, `λ_k(G) ≤ √(2 |E(G)| / k)`. -/
theorem adjEigenvalues_le_sqrt_two_mul_card_edgeFinset_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ Fintype.card V) :
    G.adjEigenvalues ⟨k - 1, by omega⟩ ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (k : ℝ)) := by
  rcases le_or_gt 0 (G.adjEigenvalues ⟨k - 1, by omega⟩) with hnn | hneg
  · have hmul := mul_adjEigenvalues_sq_le_two_mul_card_edgeFinset_of_nonneg G hk hn hnn
    have hdiv : G.adjEigenvalues ⟨k - 1, by omega⟩ ^ 2 ≤
        2 * (G.edgeFinset.card : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]; linarith
    exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hdiv)
  · exact hneg.le.trans (Real.sqrt_nonneg _)

/-- Unconditional degree-sum upper bound: for `1 ≤ k ≤ |V|`, `λ_k(G) ≤ √((∑_v deg(v)) / k)`. -/
theorem adjEigenvalues_le_sqrt_sum_degrees_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ Fintype.card V) :
    G.adjEigenvalues ⟨k - 1, by omega⟩ ≤ Real.sqrt ((∑ v : V, (G.degree v : ℝ)) / (k : ℝ)) := by
  have hsum := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset.symm.trans
    G.sum_adjEigenvalues_sq_eq_sum_degrees
  simpa [hsum] using adjEigenvalues_le_sqrt_two_mul_card_edgeFinset_div G hk hn

/-- Unconditional average-degree upper bound: if `2 |E(G)| = |V| d`, then for `1 ≤ k ≤ |V|`,
`λ_k(G) ≤ √(|V| d / k)`. -/
theorem adjEigenvalues_le_sqrt_card_mul_avgDegree_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℝ} (hd : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * d) {k : ℕ} (hk : 1 ≤ k)
    (hn : k ≤ Fintype.card V) :
    G.adjEigenvalues ⟨k - 1, by omega⟩ ≤ Real.sqrt ((Fintype.card V : ℝ) * d / (k : ℝ)) := by
  simpa [hd] using adjEigenvalues_le_sqrt_two_mul_card_edgeFinset_div G hk hn

end AverageDegreeBounds

end Papers.arxiv_2603_28738
