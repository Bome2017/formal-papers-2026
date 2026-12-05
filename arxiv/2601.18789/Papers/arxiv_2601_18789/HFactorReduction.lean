module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.EdgeColoring.BalancedFactor
public import Papers.arxiv_2601_18789.SimplexBounds
public import Papers.arxiv_2601_18789.SwapWeights

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Symmetric-Group $H$-Factor Reduction and Simplex Embedding Deduction (`arXiv:2601.18789v1`)

This module formalizes the two structural reductions in Agnijo Banerjee and Lawrence Hollom,
*Uniformly balanced $H$-factors in multicoloured complete graphs* (`arXiv:2601.18789v1`):

1. **$S_r$-averaging reduction from $K_r$-factors to $H$-factors**: given a $K_r$-factor $F'$ of
   the complete graph on $V$ and an edge coloring into at most $k$ unit-bounded vectors, grouping
   copies by induced coloring ($\le k^{\binom{r}{2}}$ classes) and averaging over $S_r$ on full
   blocks of size $r!$ yields an $H$-factor $F \le F'$ with
   $\|\sum_{e \in E(F)} c(e) - \frac{e(H)}{\binom{r}{2}} \sum_{e \in E(F')} c(e)\|
     \le 2 k^{\binom{r}{2}} r! \binom{r}{2}$.
2. **Regular-simplex palette embedding and $L^1$ discrepancy deduction**: embedding a $k$-palette
   coloring $c : E(K_V) \to \mathrm{Fin}\,k$ into a regular unit $(k - 1)$-simplex $s$ in
   $\mathbb{R}^{k - 1}$ maps balanced colorings to zero-sum colorings and converts norm bounds into
   $L^1$ deviation bounds $f_c(F) \le \sqrt{k - 1}\,\|w(F)\|$.

All theorems are proved under standard Lean axioms.

## Main declarations

- `sum_perm_map_edge_eq`, `sum_perm_map_edge_eq_smul`, `sum_perm_sub_avg_edgeFinset_eq_zero`,
  `norm_single_copy_sub_avg_le`: $S_r$ edge-orbit identity, block cancellation, and $2\binom{r}{2}$
  single-copy discrepancy bound.
- `isHFactor_of_comap_equiv`, `ncard_edgeSet_comap_equiv`: vertex-equivalence transport.
- `exists_isHFactor_sub_avg_norm_le_of_col`, `norm_factorSumVec_le_avg_add_of_sub_le`,
  `norm_factorSumVec_le_add_of_sub_le`, `exists_isHFactor_of_cliqueFactor_range`,
  `exists_isHFactor_of_cliqueFactor_set`, `exists_isHFactor_of_cliqueFactor_simplex`:
  $S_r$-averaging $H$-factor existence and quantitative norm-transfer bounds.
- `simplexEmbeddedColoring`, `factorSumVec_simplexEmbeddedColoring_eq`,
  `factorSumVec_top_simplexEmbeddedColoring_eq_zero`,
  `factorDeviation_le_of_norm_simplexEmbeddedColoring_le`,
  `factorDeviation_le_explicit_const_of_norm_simplexEmbeddedColoring_le`:
  simplex-embedded edge colorings and deduction of $L^1$ factor deviation bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.18789v1`):
-  (lines 247–274, `\eqref{eq:condition}`): `simplexEmbeddedColoring`,
  `factorSumVec_simplexEmbeddedColoring_eq`, `factorSumVec_top_simplexEmbeddedColoring_eq_zero`,
  `factorDeviation_le_of_norm_simplexEmbeddedColoring_le`,
  `factorDeviation_le_explicit_const_of_norm_simplexEmbeddedColoring_le`.
-  (lines 822–879): `sum_perm_map_edge_eq`, `norm_single_copy_sub_avg_le`,
  `exists_isHFactor_sub_avg_norm_le_of_col`, `norm_factorSumVec_le_avg_add_of_sub_le`,
  `norm_factorSumVec_le_add_of_sub_le`, `exists_isHFactor_of_cliqueFactor_range`,
  `exists_isHFactor_of_cliqueFactor_set`, `exists_isHFactor_of_cliqueFactor_simplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18789

open SimpleGraph
open scoped InnerProductSpace

section PermEdgeOrbit

private def edgeOrbitSum {r : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Sym2 (Fin r) → M) (e : Sym2 (Fin r)) : M :=
  ∑ π : Equiv.Perm (Fin r), g (Sym2.map π e)

private lemma edgeOrbitSum_map_perm {r : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Sym2 (Fin r) → M) (τ : Equiv.Perm (Fin r)) (e : Sym2 (Fin r)) :
    edgeOrbitSum g (Sym2.map τ e) = edgeOrbitSum g e := by
  dsimp [edgeOrbitSum]
  rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hcomp : (⇑((Equiv.mulRight τ⁻¹) π) ∘ ⇑τ) = ⇑π :=
    funext fun x ↦ by change (π * τ⁻¹) (τ x) = π x; simp
  rw [Sym2.map_map, hcomp]

private lemma exists_perm_map_edge {r : ℕ} {e₁ e₂ : Sym2 (Fin r)}
    (he₁ : e₁ ∈ (⊤ : SimpleGraph (Fin r)).edgeSet)
    (he₂ : e₂ ∈ (⊤ : SimpleGraph (Fin r)).edgeSet) :
    ∃ τ : Equiv.Perm (Fin r), Sym2.map τ e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b
  induction e₂ using Sym2.ind with | _ x y
  have hab : a ≠ b := by simpa using he₁
  have hxy : x ≠ y := by simpa using he₂
  let τ₁ : Equiv.Perm (Fin r) := Equiv.swap a x
  let b' : Fin r := τ₁ b
  have hxb' : x ≠ b' := by simpa [τ₁, b', Equiv.swap_apply_left] using τ₁.injective.ne hab
  let τ₂ : Equiv.Perm (Fin r) := Equiv.swap b' y
  refine ⟨τ₂ * τ₁, ?_⟩
  have ha : (τ₂ * τ₁) a = x := by
    change τ₂ (τ₁ a) = x; rw [show τ₁ a = x from Equiv.swap_apply_left a x]
    exact Equiv.swap_apply_of_ne_of_ne hxb' hxy
  have hb : (τ₂ * τ₁) b = y := Equiv.swap_apply_left b' y
  rw [Sym2.map_mk, ha, hb]

private lemma sum_edgeFinset_top_map_perm {r : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Sym2 (Fin r) → M) (π : Equiv.Perm (Fin r)) :
    ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g (Sym2.map π e) =
      ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e := by
  refine Finset.sum_nbij (Sym2.map π) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e he
    induction e using Sym2.ind with | _ a b
    rw [mem_edgeFinset] at he ⊢
    exact π.injective.ne (by simpa using he)
  · intro _ _ _ _ heq; exact Sym2.map.injective π.injective heq
  · intro e he
    refine ⟨Sym2.map π.symm e, ?_, by simp [Sym2.map_map]⟩
    induction e using Sym2.ind with | _ a b
    rw [Finset.mem_coe, mem_edgeFinset] at he ⊢
    exact π.symm.injective.ne (by simpa using he)

/-- Averaging a function `g : Sym2 (Fin r) → M` over the `S_r`-orbit of any edge `e₀` of the
complete graph on `Fin r` satisfies
`r.choose 2 • ∑ π, g (Sym2.map π e₀) = r! • ∑ e ∈ ⊤.edgeFinset, g e`. -/
theorem sum_perm_map_edge_eq {r : ℕ} {M : Type*} [AddCommMonoid M] (g : Sym2 (Fin r) → M)
    {e₀ : Sym2 (Fin r)} (he₀ : e₀ ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset) :
    r.choose 2 • ∑ π : Equiv.Perm (Fin r), g (Sym2.map π e₀) =
      r.factorial • ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e := by
  have hconst : ∀ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset,
      edgeOrbitSum g e = edgeOrbitSum g e₀ := fun e he ↦ by
    obtain ⟨τ, rfl⟩ := exists_perm_map_edge (mem_edgeFinset.mp he₀) (mem_edgeFinset.mp he)
    exact edgeOrbitSum_map_perm g τ e₀
  have hlhs : ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, edgeOrbitSum g e =
      r.choose 2 • edgeOrbitSum g e₀ := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hrhs : ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, edgeOrbitSum g e =
      r.factorial • ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e := by
    dsimp [edgeOrbitSum]; rw [Finset.sum_comm]; simp_rw [sum_edgeFinset_top_map_perm g]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact hlhs.symm.trans hrhs

/-- Real-scalar form of the symmetric-group edge-orbit identity on `Fin r`. -/
theorem sum_perm_map_edge_eq_smul {r : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Sym2 (Fin r) → E) {e₀ : Sym2 (Fin r)}
    (he₀ : e₀ ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset) :
    (r.choose 2 : ℝ) • ∑ π : Equiv.Perm (Fin r), g (Sym2.map π e₀) =
      (Nat.factorial r : ℝ) • ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e := by
  rw [Nat.cast_smul_eq_nsmul ℝ, Nat.cast_smul_eq_nsmul ℝ]; exact sum_perm_map_edge_eq g he₀

/-- Summing over all `π : Equiv.Perm (Fin r)` cancels the difference between the `π`-embedded
`H`-edge sum and `(e(H) / r.choose 2)` times the full `K_r`-edge sum (`r ≥ 2`). -/
theorem sum_perm_sub_avg_edgeFinset_eq_zero {r : ℕ} (hr : 2 ≤ r)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : SimpleGraph (Fin r)) [Fintype H.edgeSet] (g : Sym2 (Fin r) → E) :
    ∑ π : Equiv.Perm (Fin r),
      ((∑ e ∈ H.edgeFinset, g (Sym2.map π e)) -
        ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) •
          ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e) = 0 := by
  have hc_ne : (r.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  let S_top : E := ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e
  have horbit : ∀ e₀ ∈ H.edgeFinset, ∑ π : Equiv.Perm (Fin r), g (Sym2.map π e₀) =
      ((Nat.factorial r : ℝ) / (r.choose 2 : ℝ)) • S_top := fun e₀ he₀ ↦ by
    have he₀_top : e₀ ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset :=
      mem_edgeFinset.mpr (edgeSet_mono (le_top : H ≤ ⊤) (mem_edgeFinset.mp he₀))
    rw [div_eq_inv_mul, mul_smul, ← sum_perm_map_edge_eq_smul g he₀_top, inv_smul_smul₀ hc_ne]
  have hncard : (H.edgeSet.ncard : ℝ) = (H.edgeFinset.card : ℝ) := by
    rw [← coe_edgeFinset (G := H), Set.ncard_coe_finset]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl horbit,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, hncard]
  have hscal : (H.edgeFinset.card : ℝ) * ((Nat.factorial r : ℝ) / (r.choose 2 : ℝ)) =
      (Nat.factorial r : ℝ) * ((H.edgeFinset.card : ℝ) / (r.choose 2 : ℝ)) := by ring
  rw [hscal, sub_self]

/-- Single-copy discrepancy bound: for any `H : SimpleGraph (Fin r)` (`r ≥ 2`), permutation `π`,
and unit-bounded edge function `g`, the difference between the `π`-embedded `H`-sum and
`(e(H) / r.choose 2)` times the `K_r`-sum has norm at most `2 * r.choose 2`. -/
theorem norm_single_copy_sub_avg_le {r : ℕ} (hr : 2 ≤ r)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (H : SimpleGraph (Fin r)) [Fintype H.edgeSet] (π : Equiv.Perm (Fin r))
    {g : Sym2 (Fin r) → E} (hg : ∀ e ∈ (⊤ : SimpleGraph (Fin r)).edgeSet, ‖g e‖ ≤ 1) :
    ‖(∑ e ∈ H.edgeFinset, g (Sym2.map π e)) -
        ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) •
          ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e‖ ≤
      2 * (r.choose 2 : ℝ) := by
  have hc_ne : (r.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hH_le : H.edgeFinset.card ≤ r.choose 2 := by
    simpa [Fintype.card_fin] using H.card_edgeFinset_le_card_choose_two
  have hH_le_real : (H.edgeSet.ncard : ℝ) ≤ (r.choose 2 : ℝ) := by
    rw [← coe_edgeFinset (G := H), Set.ncard_coe_finset]; exact_mod_cast hH_le
  have h1 : ‖∑ e ∈ H.edgeFinset, g (Sym2.map π e)‖ ≤ (r.choose 2 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have heach : ∀ e ∈ H.edgeFinset, ‖g (Sym2.map π e)‖ ≤ 1 := fun e he ↦ by
      have he_top := edgeSet_mono (le_top : H ≤ ⊤) (mem_edgeFinset.mp he)
      induction e using Sym2.ind with | _ a b
      exact hg _ (π.injective.ne (by simpa using he_top))
    exact (Finset.sum_le_sum heach).trans (by simpa using hH_le)
  have h2 : ‖((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) •
      ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e‖ ≤ (r.choose 2 : ℝ) := by
    have htop_norm : ‖∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, g e‖ ≤ (r.choose 2 : ℝ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e he ↦
        hg e (mem_edgeFinset.mp he)).trans_eq ?_)
      rw [Finset.sum_const, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; simp
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left htop_norm (by positivity)).trans
      ((div_mul_cancel₀ _ hc_ne).le.trans hH_le_real)
  exact (norm_sub_le _ _).trans (by linarith)

end PermEdgeOrbit

section VertexEquivTransport

private def reindexCopy {V W W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eW : W' ≃ W) (f : (H.comap eW).Copy G) : H.Copy G where
  toHom :=
    { toFun := fun w ↦ f (eW.symm w)
      map_rel' := fun hw ↦ f.toHom.map_adj (by change H.Adj (eW _) (eW _); simpa using hw) }
  injective' := f.injective.comp eW.symm.injective

private lemma range_reindexCopy {V W W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eW : W' ≃ W) (f : (H.comap eW).Copy G) :
    Set.range (reindexCopy eW f) = Set.range f := by
  ext v; exact ⟨fun ⟨w, h⟩ ↦ ⟨eW.symm w, h⟩, fun ⟨x, h⟩ ↦ ⟨eW x, by simp [reindexCopy, h]⟩⟩

private lemma map_reindexCopy {V W W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eW : W' ≃ W) (f : (H.comap eW).Copy G) :
    H.map (reindexCopy eW f).toEmbedding = (H.comap eW).map f.toEmbedding := by
  ext u v
  rw [map_adj, map_adj]
  simp only [Copy.toEmbedding, Function.Embedding.coeFn_mk, reindexCopy, comap_adj]
  exact ⟨fun ⟨w₁, w₂, hw, hu, hv⟩ ↦ ⟨eW.symm w₁, eW.symm w₂, by simpa using hw, hu, hv⟩,
    fun ⟨x₁, x₂, hx, hu, hv⟩ ↦ ⟨eW x₁, eW x₂, hx, by simp [hu], by simp [hv]⟩⟩

/-- Transporting an `(H.comap eW)`-factor to an `H`-factor along `eW : W' ≃ W`. -/
theorem isHFactor_of_comap_equiv {V W W' : Type*} {G F : SimpleGraph V}
    {H : SimpleGraph W} (eW : W' ≃ W) (hF : G.IsSpanningHFactor F (H.comap eW)) :
    G.IsSpanningHFactor F H := by
  rw [isSpanningHFactor_iff] at hF ⊢
  obtain ⟨hle, S, hpair, hcov, hF_eq⟩ := hF
  refine ⟨hle, reindexCopy eW '' S, ?_, ?_, ?_⟩
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
    rw [range_reindexCopy, range_reindexCopy]
    exact hpair hf₁ hf₂ fun h ↦ hne (congrArg (reindexCopy eW) h)
  · refine Set.eq_univ_of_forall fun v ↦ ?_
    obtain ⟨f, hf, hv⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ v)
    exact Set.mem_iUnion₂.mpr ⟨reindexCopy eW f, ⟨f, hf, rfl⟩, (range_reindexCopy eW f).symm ▸ hv⟩
  · rw [hF_eq, iSup_image]; simp_rw [map_reindexCopy]

/-- Pulling a graph `H` back along an equivalence `eW : W' ≃ W` preserves `edgeSet.ncard`. -/
theorem ncard_edgeSet_comap_equiv {W W' : Type*} [Finite W] [Finite W']
    (H : SimpleGraph W) (eW : W' ≃ W) :
    (H.comap eW).edgeSet.ncard = H.edgeSet.ncard := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype W' := Fintype.ofFinite W'
  rw [← coe_edgeFinset (G := H.comap eW), Set.ncard_coe_finset,
    ← coe_edgeFinset (G := H), Set.ncard_coe_finset]
  have himg : (H.comap eW).edgeFinset.image (Sym2.map eW) = H.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ w₁ w₂
    simp only [Finset.mem_image, mem_edgeFinset]
    refine ⟨?_, fun hw ↦ ⟨s(eW.symm w₁, eW.symm w₂), ?_, by simp⟩⟩
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x₁ x₂
      rw [mem_edgeSet, comap_adj] at he'
      rcases (Sym2.eq_iff.mp (Sym2.map_mk eW x₁ x₂ ▸ heq)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he'
      · exact he'.symm
    · rw [mem_edgeSet, comap_adj]; simpa using hw
  rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective eW.injective)]

end VertexEquivTransport

section HFactorAveraging

/-- Cyclic block cancellation: summing a zero-sum `M`-periodic sequence over `Finset.range N`
equals summing over the remainder `Finset.range (N % M)`. -/
private lemma sum_range_mod_eq {E : Type*} [AddCommGroup E] {M : ℕ} (hM : 0 < M)
    (φ : Fin M → E) (hzero : ∑ j : Fin M, φ j = 0) (N : ℕ) :
    ∑ t ∈ Finset.range N, φ ⟨t % M, Nat.mod_lt t hM⟩ =
      ∑ t ∈ Finset.range (N % M), φ ⟨t % M, Nat.mod_lt t hM⟩ := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hNM : N < M
    · rw [Nat.mod_eq_of_lt hNM]
    · have hMN : M ≤ N := le_of_not_gt hNM
      have hdecomp : N = M + (N - M) := (Nat.add_sub_of_le hMN).symm
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_range_add]
      have hblock : ∑ j ∈ Finset.range M, φ ⟨j % M, Nat.mod_lt j hM⟩ = 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ φ ⟨j % M, Nat.mod_lt j hM⟩) M,
          Finset.sum_congr rfl fun j _ ↦ congrArg φ (Fin.ext (Nat.mod_eq_of_lt j.2))]
        exact hzero
      have hshift : ∀ t : ℕ,
          φ ⟨(M + t) % M, Nat.mod_lt (M + t) hM⟩ = φ ⟨t % M, Nat.mod_lt t hM⟩ := fun t ↦
        congrArg φ (Fin.ext (Nat.add_mod_left M t))
      rw [hblock, zero_add, Finset.sum_congr rfl fun t _ ↦ hshift t,
        ih (N - M) (Nat.sub_lt_of_pos_le hM hMN)]
      have hmod : (N - M) % M = N % M := by
        conv_rhs => rw [hdecomp]
        exact (Nat.add_mod_left M (N - M)).symm
      rw [hmod]

/-- Norm bound for a cyclic modulo-`M` sum of a zero-sum family `φ : Fin M → E` with pointwise
norm bound `B ≥ 0`. -/
private lemma norm_sum_fin_mod_le {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (hM : 0 < M)
    (φ : Fin M → E) (hzero : ∑ j : Fin M, φ j = 0) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j : Fin M, ‖φ j‖ ≤ B) (N : ℕ) :
    ‖∑ t : Fin N, φ ⟨t.1 % M, Nat.mod_lt t.1 hM⟩‖ ≤ (M : ℝ) * B := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ φ ⟨t % M, Nat.mod_lt t hM⟩) N,
    sum_range_mod_eq hM φ hzero N]
  have hrem_le : N % M ≤ M := le_of_lt (Nat.mod_lt N hM)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦
    hbound ⟨t % M, Nat.mod_lt t hM⟩).trans ?_)
  simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrem_le) hB

/-- Core `Fin r`-indexed $S_r$-averaging reduction: given a $K_r$-factor `F'` of `⊤` on `V` and an
edge coloring factored through `col : Sym2 V → Fin k` and unit-bounded `s : Fin k → E`, there is an
`H₀`-factor `F ≤ F'` whose color-sum vector approximates `(e(H₀) / r.choose 2) • factorSumVec c F'`
within `2 * k ^ (r.choose 2) * r! * r.choose 2`. -/
private theorem exists_isHFactor_fin_sub_avg_norm_le_of_col
    {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k r : ℕ} (hr : 2 ≤ r) (H₀ : SimpleGraph (Fin r))
    {F' : SimpleGraph V} (hF' : (⊤ : SimpleGraph V).IsSpanningHFactor F' (⊤ : SimpleGraph (Fin r)))
    (c : TopEdgeLabeling V E) (col : Sym2 V → Fin k) (s : Fin k → E) (hs : ∀ i, ‖s i‖ ≤ 1)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e)) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H₀ ∧ F ≤ F' ∧
      ‖factorSumVec c F - ((H₀.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) • factorSumVec c F'‖ ≤
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) := by
  classical
  obtain ⟨S, hpair, hcov, hF'_eq⟩ := hF'.exists_finset_copies
  let P := (⊤ : SimpleGraph (Fin r)).edgeSet → Fin k
  let pat : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V) → P :=
    fun f e ↦ col (Sym2.map f e.1)
  let X : P → Finset ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V)) :=
    fun p ↦ S.filter fun f ↦ pat f = p
  let idx : ∀ p : P, {f // f ∈ X p} ≃ Fin (X p).card :=
    fun p ↦ Fintype.equivOfCardEq ((Fintype.card_coe (X p)).trans (Fintype.card_fin _).symm)
  let permEquiv : Fin r.factorial ≃ Equiv.Perm (Fin r) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_perm])
  have hfact_pos : 0 < r.factorial := Nat.factorial_pos r
  let assignPerm : P → (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V) → Equiv.Perm (Fin r) :=
    fun p f ↦
      if hf : f ∈ X p then permEquiv ⟨(idx p ⟨f, hf⟩).1 % r.factorial, Nat.mod_lt _ hfact_pos⟩
      else 1
  let σ : S → Equiv.Perm (Fin r) := fun f ↦ assignPerm (pat f.1) f.1
  let F : SimpleGraph V := subfactorGraph S σ H₀
  refine ⟨F, isSpanningHFactor_subfactorGraph hpair (fun v ↦ (hcov v).exists) σ H₀,
    hF'_eq ▸ subfactorGraph_le S σ H₀, ?_⟩
  let patColor : P → Sym2 (Fin r) → E :=
    fun p e ↦ if he : e ∈ (⊤ : SimpleGraph (Fin r)).edgeSet then s (p ⟨e, he⟩) else 0
  let α : ℝ := (H₀.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)
  let term : P → Equiv.Perm (Fin r) → E :=
    fun p π ↦ (∑ e ∈ H₀.edgeFinset, patColor p (Sym2.map π e)) -
      α • ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, patColor p e
  have hF_sum : factorSumVec c F = ∑ f ∈ S, ∑ e ∈ H₀.edgeFinset,
      edgeColorOrZero c (Sym2.map (fun w ↦ f (assignPerm (pat f) f w)) e) := by
    rw [factorSumVec_eq_sum, sum_edgeFinset_subfactorGraph hpair σ H₀ (edgeColorOrZero c),
      Finset.univ_eq_attach]
    exact Finset.sum_attach S fun f ↦
      ∑ e ∈ H₀.edgeFinset, edgeColorOrZero c (Sym2.map (fun w ↦ f (assignPerm (pat f) f w)) e)
  have hF'_sum : factorSumVec c F' =
      ∑ f ∈ S, ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, edgeColorOrZero c (Sym2.map f e) := by
    rw [factorSumVec_eq_sum, sum_edgeFinset_eq_of_hFactor_witness hpair hF'_eq (edgeColorOrZero c)]
  have hcopy_color : ∀ (f : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))
      {e : Sym2 (Fin r)}, e ∈ (⊤ : SimpleGraph (Fin r)).edgeSet →
      edgeColorOrZero c (Sym2.map f e) = patColor (pat f) e := fun f {e} he ↦ by
    have heV : Sym2.map f e ∈ (⊤ : SimpleGraph V).edgeSet := by
      induction e using Sym2.ind with | _ a b
      exact f.injective.ne (by simpa using he)
    rw [hcol _ heV]; dsimp only [patColor]; split_ifs; rfl
  have hdiff_S : factorSumVec c F - α • factorSumVec c F' =
      ∑ f ∈ S, term (pat f) (assignPerm (pat f) f) := by
    rw [hF_sum, hF'_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp [term]; congr 1
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_top : Sym2.map (assignPerm (pat f) f) e ∈ (⊤ : SimpleGraph (Fin r)).edgeSet := by
        have he0 := edgeSet_mono (le_top : H₀ ≤ ⊤) (mem_edgeFinset.mp he)
        induction e using Sym2.ind with | _ a b
        exact (assignPerm (pat f) f).injective.ne (by simpa using he0)
      have hmap : Sym2.map (fun w ↦ f (assignPerm (pat f) f w)) e =
          Sym2.map f (Sym2.map (assignPerm (pat f) f) e) := by rw [Sym2.map_map]; rfl
      rw [hmap, hcopy_color f he_top]
    · exact congrArg (α • ·) (Finset.sum_congr rfl fun e he ↦ hcopy_color f (mem_edgeFinset.mp he))
  have hpart_disj : ((Finset.univ : Finset P) : Set P).Pairwise
      (fun p₁ p₂ ↦ Disjoint (X p₁) (X p₂)) := fun p₁ _ p₂ _ hp ↦
    Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
      hp ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
  have hsum_P : ∑ f ∈ S, term (pat f) (assignPerm (pat f) f) =
      ∑ p : P, ∑ f ∈ X p, term p (assignPerm p f) := by
    have hpart_union : (Finset.univ : Finset P).biUnion X = S := by ext f; simp [X]
    rw [← hpart_union, Finset.sum_biUnion hpart_disj]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun f hf ↦ by
      rw [(Finset.mem_filter.mp hf).2]
  have hclass_bound : ∀ p : P, ‖∑ f ∈ X p, term p (assignPerm p f)‖ ≤
      (Nat.factorial r : ℝ) * (2 * (r.choose 2 : ℝ)) := fun p ↦ by
    have hreindex : ∑ f ∈ X p, term p (assignPerm p f) =
        ∑ t : Fin (X p).card,
          term p (permEquiv ⟨t.1 % r.factorial, Nat.mod_lt _ hfact_pos⟩) := by
      rw [← Finset.sum_coe_sort (X p), ← Equiv.sum_comp (idx p).symm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hmem : ((idx p).symm t).1 ∈ X p := ((idx p).symm t).2
      simp [assignPerm, hmem]
    rw [hreindex]
    have hzero : ∑ j : Fin r.factorial, term p (permEquiv j) = 0 := by
      rw [Equiv.sum_comp permEquiv (term p)]
      exact sum_perm_sub_avg_edgeFinset_eq_zero hr H₀ (patColor p)
    have hpat_norm : ∀ e ∈ (⊤ : SimpleGraph (Fin r)).edgeSet, ‖patColor p e‖ ≤ 1 := fun e he ↦ by
      dsimp only [patColor]; split_ifs; exact hs _
    exact norm_sum_fin_mod_le hfact_pos (fun j ↦ term p (permEquiv j)) hzero (by positivity)
      (fun j ↦ norm_single_copy_sub_avg_le hr H₀ (permEquiv j) hpat_norm) (X p).card
  have hcard_P : Fintype.card P = k ^ (r.choose 2) := by
    let eEdge : (⊤ : SimpleGraph (Fin r)).edgeSet ≃ (⊤ : SimpleGraph (Fin r)).edgeFinset :=
      ⟨fun e ↦ ⟨e.1, mem_edgeFinset.mpr e.2⟩, fun e ↦ ⟨e.1, mem_edgeFinset.mp e.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    dsimp [P]; rw [Fintype.card_fun, Fintype.card_fin]; congr 1
    exact (Fintype.card_congr eEdge).trans ((Fintype.card_coe _).trans
      (card_edgeFinset_top_eq_card_choose_two.trans
        (congrArg (·.choose 2) (Fintype.card_fin r))))
  rw [hdiff_S, hsum_P]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ hclass_bound p).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_P, Nat.cast_pow]; ring

/-- Given a $K_r$-factor `F'` of `⊤ : SimpleGraph V` (`r ≥ 2`), an `r`-vertex graph `H`, and an
edge coloring factored through `col : Sym2 V → Fin k` into unit-bounded vectors `s : Fin k → E`,
there exists an `H`-factor `F ≤ F'` whose color-sum vector approximates
`(e(H) / r.choose 2) • factorSumVec c F'` within `2 * k ^ (r.choose 2) * r! * r.choose 2`. -/
theorem exists_isHFactor_sub_avg_norm_le_of_col
    {V W E : Type*} [Fintype V] [Fintype W] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k r : ℕ} (hr : 2 ≤ r) {H : SimpleGraph W} (hW : Fintype.card W = r)
    {F' : SimpleGraph V} (hF' : (⊤ : SimpleGraph V).IsSpanningHFactor F' (⊤ : SimpleGraph (Fin r)))
    (c : TopEdgeLabeling V E) (col : Sym2 V → Fin k) (s : Fin k → E) (hs : ∀ i, ‖s i‖ ≤ 1)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e)) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧ F ≤ F' ∧
      ‖factorSumVec c F - ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) • factorSumVec c F'‖ ≤
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) := by
  let eW : Fin r ≃ W := (Fintype.equivFinOfCardEq hW).symm
  obtain ⟨F, hFH₀, hFF', hnorm⟩ :=
    exists_isHFactor_fin_sub_avg_norm_le_of_col hr (H.comap eW) hF' c col s hs hcol
  rw [ncard_edgeSet_comap_equiv H eW] at hnorm
  exact ⟨F, isHFactor_of_comap_equiv eW hFH₀, hFF', hnorm⟩

/-- Triangle-inequality bound deducing
`‖factorSumVec c F‖ ≤ (e(H) / r.choose 2) * ‖factorSumVec c F'‖ + E_err`
from a discrepancy bound on `factorSumVec c F - (e(H) / r.choose 2) • factorSumVec c F'`. -/
theorem norm_factorSumVec_le_avg_add_of_sub_le
    {V W E : Type*} [Fintype V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {H : SimpleGraph W} {F F' : SimpleGraph V} (c : TopEdgeLabeling V E) {E_err : ℝ}
    (hsub : ‖factorSumVec c F -
      ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) • factorSumVec c F'‖ ≤ E_err) :
    ‖factorSumVec c F‖ ≤
      ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) * ‖factorSumVec c F'‖ + E_err := by
  let v := ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) • factorSumVec c F'
  have htri : ‖factorSumVec c F‖ ≤ ‖v‖ + ‖factorSumVec c F - v‖ := by
    simpa [add_sub_cancel] using norm_add_le v (factorSumVec c F - v)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
  linarith

/-- Unscaled norm-transfer bound `‖factorSumVec c F‖ ≤ ‖factorSumVec c F'‖ + E_err` for any
`r`-vertex graph `H` (`Fintype.card W = r`, so `e(H) ≤ r.choose 2`). -/
theorem norm_factorSumVec_le_add_of_sub_le
    {V W E : Type*} [Fintype V] [Fintype W] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {H : SimpleGraph W} (hW : Fintype.card W = r)
    {F F' : SimpleGraph V} (c : TopEdgeLabeling V E) {E_err : ℝ}
    (hsub : ‖factorSumVec c F -
      ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) • factorSumVec c F'‖ ≤ E_err) :
    ‖factorSumVec c F‖ ≤ ‖factorSumVec c F'‖ + E_err := by
  classical
  have hle_avg := norm_factorSumVec_le_avg_add_of_sub_le c hsub
  have hncard_le : H.edgeSet.ncard ≤ r.choose 2 := by
    rw [← coe_edgeFinset (G := H), Set.ncard_coe_finset, ← hW]
    exact H.card_edgeFinset_le_card_choose_two
  have hdiv_le : (H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hncard_le) (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg (factorSumVec c F'))]

/-- $S_r$-averaging $H$-factor reduction for an edge coloring `c` taking values in the range of a
unit-bounded `k`-palette `s : Fin k → E`. -/
theorem exists_isHFactor_of_cliqueFactor_range
    {V W E : Type*} [Fintype V] [Fintype W] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k r : ℕ} (hr : 2 ≤ r) {H : SimpleGraph W} (hW : Fintype.card W = r)
    {F' : SimpleGraph V} (hF' : (⊤ : SimpleGraph V).IsSpanningHFactor F' (⊤ : SimpleGraph (Fin r)))
    (c : TopEdgeLabeling V E) (s : Fin k → E) (hs : ∀ i, ‖s i‖ ≤ 1)
    (hc : ∀ e, c e ∈ Set.range s) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧ F ≤ F' ∧
      ‖factorSumVec c F - ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) • factorSumVec c F'‖ ≤
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) ∧
      ‖factorSumVec c F‖ ≤ ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) * ‖factorSumVec c F'‖ +
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) ∧
      ‖factorSumVec c F‖ ≤ ‖factorSumVec c F'‖ +
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) := by
  classical
  by_cases hemp : Nonempty (⊤ : SimpleGraph V).edgeSet
  · obtain ⟨e₀⟩ := hemp; obtain ⟨i₀, -⟩ := hc e₀
    let col : Sym2 V → Fin k :=
      fun e ↦ if he : e ∈ (⊤ : SimpleGraph V).edgeSet then (hc ⟨e, he⟩).choose else i₀
    have hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e) := fun e he ↦ by
      rw [edgeColorOrZero_of_mem c he]; simp only [col, he, dite_true]
      exact (hc ⟨e, he⟩).choose_spec.symm
    obtain ⟨F, hFH, hFF', hsub⟩ :=
      exists_isHFactor_sub_avg_norm_le_of_col hr hW hF' c col s hs hcol
    exact ⟨F, hFH, hFF', hsub, norm_factorSumVec_le_avg_add_of_sub_le c hsub,
      norm_factorSumVec_le_add_of_sub_le hW c hsub⟩
  · have hV_empty : IsEmpty V := by
      by_contra hV_nonempty
      obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV_nonempty
      obtain ⟨m, hm⟩ := hF'.card_dvd_card; rw [Fintype.card_fin] at hm
      have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      rcases m with _ | m
      · simp at hm; omega
      · have hcard_ge : 2 ≤ Fintype.card V := by rw [hm]; nlinarith
        obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
        exact hemp ⟨⟨s(u, v), by simpa using huv⟩⟩
    have hF'_bot : F' = ⊥ := Subsingleton.elim _ _
    have hsum_bot : factorSumVec c (⊥ : SimpleGraph V) = 0 := by rw [factorSumVec_eq_sum]; simp
    refine ⟨⊥, isSpanningHFactor_bot_of_isEmpty _ _, bot_le, ?_, ?_, ?_⟩ <;>
      · simp only [hF'_bot, hsum_bot, smul_zero, sub_zero, norm_zero, mul_zero, zero_add]
        positivity

/-- $S_r$-averaging $H$-factor reduction for an edge coloring `c` taking values in a finite
unit-bounded subset `S : Set E` of cardinality at most `k`. -/
theorem exists_isHFactor_of_cliqueFactor_set
    {V W E : Type*} [Fintype V] [Fintype W] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k r : ℕ} (hr : 2 ≤ r) {H : SimpleGraph W} (hW : Fintype.card W = r)
    {F' : SimpleGraph V} (hF' : (⊤ : SimpleGraph V).IsSpanningHFactor F' (⊤ : SimpleGraph (Fin r)))
    (c : TopEdgeLabeling V E) {S : Set E} (hS_fin : S.Finite) (hS_card : S.ncard ≤ k)
    (hS_norm : ∀ x ∈ S, ‖x‖ ≤ 1) (hc : ∀ e, c e ∈ S) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧ F ≤ F' ∧
      ‖factorSumVec c F - ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) • factorSumVec c F'‖ ≤
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) ∧
      ‖factorSumVec c F‖ ≤ ((H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)) * ‖factorSumVec c F'‖ +
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) ∧
      ‖factorSumVec c F‖ ≤ ‖factorSumVec c F'‖ +
        2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) := by
  classical
  by_cases hemp : Nonempty (⊤ : SimpleGraph V).edgeSet
  · obtain ⟨e₀⟩ := hemp
    let T : Finset E := hS_fin.toFinset
    have hT_le : T.card ≤ k := by
      have heq : S.ncard = T.card := by rw [← Set.ncard_coe_finset T]; congr 1; simp [T]
      omega
    let eT : Fin T.card ≃ {x // x ∈ T} :=
      (Fintype.equivOfCardEq ((Fintype.card_coe T).trans (Fintype.card_fin _).symm)).symm
    let s : Fin k → E := fun i ↦ if hi : i.1 < T.card then (eT ⟨i.1, hi⟩).1 else c e₀
    have hs_mem : ∀ i : Fin k, s i ∈ S := fun i ↦ by
      dsimp [s]; split_ifs with hi
      · exact hS_fin.mem_toFinset.mp (eT ⟨i.1, hi⟩).2
      · exact hc e₀
    have hc_range : ∀ e, c e ∈ Set.range s := fun e ↦ by
      let j : Fin T.card := eT.symm ⟨c e, hS_fin.mem_toFinset.mpr (hc e)⟩
      refine ⟨⟨j.1, j.2.trans_le hT_le⟩, ?_⟩
      simp only [s, j.2, dite_true]; exact congrArg Subtype.val (eT.apply_symm_apply _)
    exact exists_isHFactor_of_cliqueFactor_range hr hW hF' c s (fun i ↦ hS_norm _ (hs_mem i))
      hc_range
  · exact exists_isHFactor_of_cliqueFactor_range (k := k) hr hW hF' c (fun _ ↦ 0)
      (fun _ ↦ by simp) (fun e ↦ (hemp ⟨e⟩).elim)

/-- Explicit regular-simplex $H$-factor reduction: if `c` takes values in the vertices of a regular
unit `d`-simplex (`d ≥ 1`, `r ≥ 2`) and `‖factorSumVec c F'‖ ≤ (8dr)^{(8dr)^{d+1} - 1} + B`, then
there exists an `H`-factor `F ≤ F'` with `‖factorSumVec c F‖ ≤ (8dr)^{(8dr)^{d+1}} + B`. -/
theorem exists_isHFactor_of_cliqueFactor_simplex {V W : Type*} [Fintype V] [Fintype W]
    {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) {H : SimpleGraph W} (hW : Fintype.card W = r)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    {F' : SimpleGraph V} (hF' : (⊤ : SimpleGraph V).IsSpanningHFactor F' (⊤ : SimpleGraph (Fin r)))
    (c : TopEdgeLabeling V (EuclideanSpace ℝ (Fin d))) (hc : ∀ e, c e ∈ Set.range s.points) {B : ℝ}
    (hF'_norm : ‖factorSumVec c F'‖ ≤ (8 * d * r : ℝ) ^ ((8 * d * r) ^ (d + 1) - 1) + B) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧ F ≤ F' ∧
      ‖factorSumVec c F‖ ≤ (8 * d * r : ℝ) ^ ((8 * d * r) ^ (d + 1)) + B := by
  obtain ⟨F, hFH, hFF', -, -, hle⟩ := exists_isHFactor_of_cliqueFactor_range hr hW hF' c s.points
    (fun i ↦ (hs.norm_points i).le) hc
  have hcast : ((d + 1 : ℕ) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
  rw [hcast] at hle
  exact ⟨F, hFH, hFF', by linarith [simplex_hfactor_error_le hd hr, simplex_hfactor_const_le hd hr]⟩

end HFactorAveraging

section SimplexEmbeddingDeduction

/-- Embed a `k`-palette edge coloring `c : TopEdgeLabeling V (Fin k)` (`k ≥ 2`) into the vertices
of a `(k - 1)`-simplex `s` in `EuclideanSpace ℝ (Fin (k - 1))`. -/
def simplexEmbeddedColoring {V : Type*} {k : ℕ} (c : TopEdgeLabeling V (Fin k))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)) (hk : 2 ≤ k) :
    TopEdgeLabeling V (EuclideanSpace ℝ (Fin (k - 1))) :=
  c.compRight fun i ↦ s.points (Fin.cast (by omega) i)

/-- Definitional expansion of `simplexEmbeddedColoring`. -/
theorem simplexEmbeddedColoring_def {V : Type*} {k : ℕ} (c : TopEdgeLabeling V (Fin k))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)) (hk : 2 ≤ k) :
    simplexEmbeddedColoring c s hk = c.compRight fun i ↦ s.points (Fin.cast (by omega) i) := by
  rfl

/-- Evaluating `simplexEmbeddedColoring` on an edge of `⊤`. -/
@[simp]
theorem simplexEmbeddedColoring_apply {V : Type*} {k : ℕ} (c : TopEdgeLabeling V (Fin k))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)) (hk : 2 ≤ k)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    simplexEmbeddedColoring c s hk e = s.points (Fin.cast (by omega) (c e)) := by rfl

/-- Evaluating `simplexEmbeddedColoring` via `EdgeLabeling.get` on distinct vertices `u ≠ v`. -/
@[simp]
theorem simplexEmbeddedColoring_get {V : Type*} {k : ℕ} (c : TopEdgeLabeling V (Fin k))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)) (hk : 2 ≤ k)
    {u v : V} (huv : u ≠ v) :
    (simplexEmbeddedColoring c s hk).get u v huv =
      s.points (Fin.cast (by omega) (c.get u v huv)) := by rfl

/-- Every edge label under `simplexEmbeddedColoring c s hk` belongs to `Set.range s.points`. -/
theorem simplexEmbeddedColoring_mem_range {V : Type*} {k : ℕ} (c : TopEdgeLabeling V (Fin k))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)) (hk : 2 ≤ k)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    simplexEmbeddedColoring c s hk e ∈ Set.range s.points :=
  Set.mem_range_self _

/-- When `s` is a regular unit simplex, every edge label under `simplexEmbeddedColoring c s hk`
lies on `Metric.sphere 0 1`. -/
theorem simplexEmbeddedColoring_mem_sphere {V : Type*} {k : ℕ} (c : TopEdgeLabeling V (Fin k))
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)}
    (hs : IsRegularUnitSimplex s) (hk : 2 ≤ k) (e : (⊤ : SimpleGraph V).edgeSet) :
    simplexEmbeddedColoring c s hk e ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k - 1))) 1 :=
  mem_sphere_of_isRegularUnitSimplex hs _

/-- When `s` is a regular unit simplex, every edge label under `simplexEmbeddedColoring c s hk`
has unit Euclidean norm. -/
theorem norm_simplexEmbeddedColoring_eq_one {V : Type*} {k : ℕ} (c : TopEdgeLabeling V (Fin k))
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)}
    (hs : IsRegularUnitSimplex s) (hk : 2 ≤ k) (e : (⊤ : SimpleGraph V).edgeSet) :
    ‖simplexEmbeddedColoring c s hk e‖ = 1 :=
  hs.norm_points _

private lemma sum_fin_cast_points_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)}
    (hs : IsRegularUnitSimplex s) :
    ∑ i : Fin k, s.points (Fin.cast (by omega) i) = 0 := by
  have : NeZero (k - 1) := ⟨by omega⟩
  let e : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
  simpa [e] using (Equiv.sum_comp e s.points).trans hs.sum_points_eq_zero

/-- Color-sum decomposition for `simplexEmbeddedColoring`: `factorSumVec` of any subgraph `F`
equals `∑ i : Fin k, (c.subgraphColorCount F i : ℝ) • s.points (Fin.cast _ i)`. -/
theorem factorSumVec_simplexEmbeddedColoring_eq {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (c : TopEdgeLabeling V (Fin k))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)) (F : SimpleGraph V) :
    factorSumVec (simplexEmbeddedColoring c s hk) F =
      ∑ i : Fin k, (c.subgraphColorCount F i : ℝ) • s.points (Fin.cast (by omega) i) := by
  classical
  rw [factorSumVec_eq_sum]
  let A : Fin k → Finset (Sym2 V) := fun i ↦ (F ⊓ c.labelGraph i).edgeFinset
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (fun i j ↦ Disjoint (A i) (A j)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun e hi hj ↦ by
      rw [mem_edgeFinset, edgeSet_inf] at hi hj
      exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (c.pairwise_disjoint_labelGraph hij))
        hi.2 hj.2
  have hbi : (Finset.univ : Finset (Fin k)).biUnion A = F.edgeFinset := by
    ext e
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinset, edgeSet_inf,
      Set.mem_inter_iff]
    refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
    have he_top : e ∈ (⊤ : SimpleGraph V).edgeSet := edgeSet_mono (le_top : F ≤ ⊤) he
    refine ⟨c ⟨e, he_top⟩, he, ?_⟩
    induction e using Sym2.ind with | _ u v
    rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]; exact ⟨he_top, rfl⟩
  rw [← hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ e ∈ A i, edgeColorOrZero (simplexEmbeddedColoring c s hk) e =
      s.points (Fin.cast (by omega) i) := fun e he ↦ by
    simp only [A, mem_edgeFinset, edgeSet_inf, Set.mem_inter_iff] at he
    have he_top : e ∈ (⊤ : SimpleGraph V).edgeSet := edgeSet_mono (le_top : F ≤ ⊤) he.1
    have hce : c ⟨e, he_top⟩ = i := by
      induction e using Sym2.ind with | _ u v
      obtain ⟨_, h⟩ := (EdgeLabeling.labelGraph_adj u v).mp he.2
      exact h
    rw [edgeColorOrZero_of_mem _ he_top, simplexEmbeddedColoring_apply, hce]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    ← c.subgraphColorCount_eq_card_edgeFinset F i, Nat.cast_smul_eq_nsmul ℝ]

/-- When `c : TopEdgeLabeling V (Fin k)` (`k ≥ 2`) is balanced and `s` is a regular unit
`(k - 1)`-simplex, the embedded color sum over the complete graph `⊤` is identically `0`. -/
theorem factorSumVec_top_simplexEmbeddedColoring_eq_zero {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) {c : TopEdgeLabeling V (Fin k)} (hc : c.IsEdgeCountBalanced)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)}
    (hs : IsRegularUnitSimplex s) :
    factorSumVec (simplexEmbeddedColoring c s hk) (⊤ : SimpleGraph V) = 0 := by
  rw [factorSumVec_simplexEmbeddedColoring_eq]
  let i₀ : Fin k := ⟨0, by omega⟩
  have hcount : ∀ i : Fin k,
      c.subgraphColorCount (⊤ : SimpleGraph V) i = (c.labelGraph i₀).edgeSet.ncard := fun i ↦ by
    rw [EdgeLabeling.subgraphColorCount_def, top_inf_eq]; exact hc.ncard_labelGraph_eq i i₀
  simp_rw [hcount]
  rw [← Finset.smul_sum, sum_fin_cast_points_eq_zero hk hs, smul_zero]

/-- Deduction of the $L^1$ factor deviation bound from a Euclidean norm bound on the regular unit
simplex embedding (`k ≥ 2`): if `‖factorSumVec (simplexEmbeddedColoring c s hk) F‖ ≤ C` (`0 ≤ C`),
then `c.factorDeviation F ≤ Real.sqrt (k - 1) * C`. -/
theorem factorDeviation_le_of_norm_simplexEmbeddedColoring_le {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (c : TopEdgeLabeling V (Fin k))
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)}
    (hs : IsRegularUnitSimplex s) (F : SimpleGraph V) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ‖factorSumVec (simplexEmbeddedColoring c s hk) F‖ ≤ C) :
    c.factorDeviation F ≤ Real.sqrt (k - 1 : ℝ) * C := by
  let b : Fin k → ℝ := fun i ↦ (c.subgraphColorCount F i : ℝ) - (F.edgeSet.ncard : ℝ) / (k : ℝ)
  have hdev : c.factorDeviation F = ∑ i : Fin k, |b i| := by
    simp [EdgeLabeling.factorDeviation_def, b]
  have hb_zero : ∑ i : Fin k, b i = 0 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_real : ∑ i : Fin k, (c.subgraphColorCount F i : ℝ) = (F.edgeSet.ncard : ℝ) := by
      exact_mod_cast c.sum_subgraphColorCount_eq_ncard (F := F) le_top
    simp only [b, Finset.sum_sub_distrib, hsum_real, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk_ne, sub_self]
  have hvec_eq : ∑ i : Fin k, b i • s.points (Fin.cast (by omega) i) =
      factorSumVec (simplexEmbeddedColoring c s hk) F := by
    simp_rw [b, sub_smul]
    rw [Finset.sum_sub_distrib, ← factorSumVec_simplexEmbeddedColoring_eq hk c s F,
      ← Finset.smul_sum, sum_fin_cast_points_eq_zero hk hs, smul_zero, sub_zero]
  rw [hdev]
  exact deduction_l1_bound_of_regularUnitSimplex hk hs b hb_zero hC (hvec_eq.symm ▸ hnorm)

/-- Explicit quantitative deduction bound combining regular unit simplex $L^1$ discrepancy with
`deduction_const_le` (`k ≥ 2`, `r ≥ 2`). -/
theorem factorDeviation_le_explicit_const_of_norm_simplexEmbeddedColoring_le
    {V : Type*} [Fintype V] {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (c : TopEdgeLabeling V (Fin k))
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)}
    (hs : IsRegularUnitSimplex s) (F : SimpleGraph V)
    (hnorm : ‖factorSumVec (simplexEmbeddedColoring c s hk) F‖ ≤
      (8 * (k - 1 : ℝ) * r) ^ ((8 * (k - 1) * r) ^ k)) :
    c.factorDeviation F ≤ (8 * (k : ℝ) * r) ^ ((8 * k * r) ^ k) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact (factorDeviation_le_of_norm_simplexEmbeddedColoring_le hk c hs F
    (pow_nonneg (by nlinarith) _) hnorm).trans (deduction_const_le hk hr)

end SimplexEmbeddingDeduction

end Papers.arxiv_2601_18789
