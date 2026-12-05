module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_23004.Basic
public import Papers.arxiv_2609_23004.Operators
public import Papers.arxiv_2609_23004.BlockDiag
public import Papers.arxiv_2609_23004.Splitting
public import Papers.arxiv_2609_23004.NewtonPoly
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Quantitative Decomposition of Finite-Rank and Block-Diagonal Quasi-Local Operators

This module formalizes Theorem 2.6 (`thm:quantitative decomposition general case`,
`Quantitative_decomposition.tex`, lines 385–469) and Theorem B
(`thm:quantitative decomposition intro`, `Quantitative_decomposition.tex`, lines 189–191 and
474–480) of Jiawen Zhang and Jingming Zhu, *Quantitative decomposition and approximation for
quasi-local operators* (`arXiv:2609.23004`), under standard Lean axioms.

## Main results

* `Papers.arxiv_2609_23004.eq_sum_comp_rankOneProj_of_orthonormalBasis_ker_orthogonal`:
  decomposition $T = \sum_{i=1}^M T P_{u^{(i)}}$ along any orthonormal basis of $(\ker T)^\perp$.
* `Papers.arxiv_2609_23004.exists_quantitative_decomposition_general` and
  `Papers.arxiv_2609_23004.exists_quantitative_decomposition_general_le`: Theorem 2.6 and its
  uniform version over all ranks at most $M$.
* `Papers.arxiv_2609_23004.exists_quantitative_decomposition_blockDiag`: Theorem B, decomposing
  an $(\varepsilon, R)$-quasi-local block-diagonal contraction of block-rank at most $M$ into $M$
  block-diagonal contractions of block-rank at most one that are
  $(A_M \varepsilon^{\alpha_M}, B_M R)$-quasi-local.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Rank-One Decomposition Along $(\ker T)^\perp$ and Helper Lemmas -/

section Helpers

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [CompleteSpace H₀]

private theorem hasOrthogonalProjection_ker_local (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)).HasOrthogonalProjection := by
  have hcl : IsClosed ((LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀) : Set (Ell2 X H₀))) :=
    isClosed_eq T.continuous continuous_const
  have : CompleteSpace (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) := hcl.completeSpace_coe
  infer_instance

/-- Any bounded operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ admits the decomposition
$T = \sum_{i=1}^M T P_{u^{(i)}}$ for every orthonormal basis $\{u^{(1)}, \dots, u^{(M)}\}$ of
$(\ker T)^\perp$ (`Quantitative_decomposition.tex`, line 479). -/
theorem eq_sum_comp_rankOneProj_of_orthonormalBasis_ker_orthogonal {M : ℕ}
    {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (u : OrthonormalBasis (Fin M) ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ) :
    T = ∑ i : Fin M, T.comp (rankOneProj (u i : Ell2 X H₀)) := by
  let K := LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)
  have : K.HasOrthogonalProjection := hasOrthogonalProjection_ker_local T
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hdecomp : K.starProjection v + Kᗮ.starProjection v = v :=
    Submodule.starProjection_add_starProjection_orthogonal v
  let z : Ell2 X H₀ := K.starProjection v
  let w : Kᗮ := ⟨Kᗮ.starProjection v, Submodule.starProjection_apply_mem Kᗮ v⟩
  have hTz : T z = 0 := Submodule.starProjection_apply_mem K v
  have hw_sum : (w : Ell2 X H₀) = ∑ i : Fin M, ⟪u i, w⟫_ℂ • (u i : Ell2 X H₀) := by
    have hrepr := u.sum_repr' w
    exact (congrArg Subtype.val hrepr).symm.trans (by simp)
  have hproj : ∀ i : Fin M,
      rankOneProj (u i : Ell2 X H₀) v = ⟪u i, w⟫_ℂ • (u i : Ell2 X H₀) := by
    intro i
    have hu_norm : ‖(u i : Ell2 X H₀)‖ = 1 := u.orthonormal.1 i
    rw [rankOneProj_apply_of_norm_eq_one hu_norm]
    congr 1
    have hinner_z : ⟪(u i : Ell2 X H₀), z⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      have h0 : ⟪z, (u i : Ell2 X H₀)⟫_ℂ = 0 :=
        (u i).2 z (Submodule.starProjection_apply_mem K v)
      rw [h0, map_zero]
    calc ⟪(u i : Ell2 X H₀), v⟫_ℂ
        = ⟪(u i : Ell2 X H₀), z + (w : Ell2 X H₀)⟫_ℂ := by rw [hdecomp]
      _ = ⟪(u i : Ell2 X H₀), z⟫_ℂ + ⟪(u i : Ell2 X H₀), (w : Ell2 X H₀)⟫_ℂ := inner_add_right _ _ _
      _ = ⟪u i, w⟫_ℂ := by rw [hinner_z, zero_add]; rfl
  rw [FunLike.coe_sum, Finset.sum_apply]
  calc T v
      = T (z + (w : Ell2 X H₀)) := by rw [hdecomp]
    _ = T z + T (w : Ell2 X H₀) := map_add T _ _
    _ = T (∑ i : Fin M, ⟪u i, w⟫_ℂ • (u i : Ell2 X H₀)) := by rw [hTz, zero_add, hw_sum]
    _ = ∑ i : Fin M, T (⟪u i, w⟫_ℂ • (u i : Ell2 X H₀)) := map_sum T _ _
    _ = ∑ i : Fin M, (T.comp (rankOneProj (u i : Ell2 X H₀))) v := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.comp_apply, hproj i]

private theorem localizedGram_eq_star_comp (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    localizedGram Y T = (star ((indicatorProj Y).comp T)).comp ((indicatorProj Y).comp T) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hstar : star ((indicatorProj Y).comp T) = T.adjoint.comp (indicatorProj Y) := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_indicatorProj_left]
  rw [ContinuousLinearMap.comp_apply, hstar, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := indicatorProj Y) (f := indicatorProj Y),
    indicatorProj_comp_self, localizedGram_apply]

omit [CompleteSpace H₀] in
private theorem isQuasiLocalAt_pow_contraction [PseudoMetricSpace X]
    {S : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hS_norm : ‖S‖ ≤ 1)
    {ε₀ R₀ : ℝ} (hS_ql : IsQuasiLocalAt ε₀ R₀ S) :
    ∀ k : ℕ, IsQuasiLocalAt (((k + 1 : ℕ) : ℝ) * ε₀) (((k + 1 : ℕ) : ℝ) * R₀) (S ^ (k + 1)) := by
  intro k
  induction k with
  | zero => simpa using hS_ql
  | succ k ih =>
    have hpow_norm : ‖S ^ (k + 1)‖ ≤ 1 :=
      (norm_pow_le' S (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg S) hS_norm)
    have hcomp := isQuasiLocalAt_comp_contraction ih hS_ql hpow_norm hS_norm
    rw [pow_succ, ContinuousLinearMap.mul_def]
    convert hcomp using 1 <;> push_cast <;> ring

private theorem isQuasiLocalAt_localizedGram [PseudoMetricSpace X] (Y : Set X)
    {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hT_norm : ‖T‖ ≤ 1)
    {ε R : ℝ} (hql : IsQuasiLocalAt ε R ((indicatorProj Y).comp T)) :
    IsQuasiLocalAt (2 * ε) (2 * R) (localizedGram Y T) := by
  have hYT_norm : ‖(indicatorProj Y).comp T‖ ≤ 1 := by
    calc ‖(indicatorProj Y).comp T‖
        ≤ ‖(indicatorProj Y : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ * ‖T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_indicatorProj_le Y) hT_norm (norm_nonneg T) zero_le_one
      _ = 1 := one_mul 1
  have hstar_norm : ‖star ((indicatorProj Y).comp T)‖ ≤ 1 := by
    rwa [norm_star]
  rw [localizedGram_eq_star_comp]
  have hcomp := isQuasiLocalAt_comp_contraction hql.star_op hql hstar_norm hYT_norm
  convert hcomp using 1 <;> ring

private theorem exists_orthonormalBasis_extend {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {V W : Submodule ℂ E} [FiniteDimensional ℂ W] (hVW : V ≤ W)
    {m M : ℕ} (hm : Module.finrank ℂ V = m) (hM : Module.finrank ℂ W = M)
    (uV : OrthonormalBasis (Fin m) ℂ V) :
    ∃ u : OrthonormalBasis (Fin M) ℂ W,
      ∀ i : Fin M, (∃ j : Fin m, (u i : E) = (uV j : E)) ∨ (u i : E) ∈ Vᗮ := by
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨(stdOrthonormalBasis ℂ W).reindex (finCongr hM), fun i ↦ i.elim0⟩
  let V' : Submodule ℂ W := V.comap W.subtype
  let eV : V' ≃ₗᵢ[ℂ] V :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hVW y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hm' : Module.finrank ℂ V' = m := by
    rw [eV.toLinearEquiv.finrank_eq, hm]
  let k : ℕ := Module.finrank ℂ V'ᗮ
  have hmk : m + k = M := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V'
    omega
  have : Nonempty (Fin m ⊕ Fin k) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    · exact ⟨Sum.inl ⟨0, hmpos⟩⟩
  let uPerp : OrthonormalBasis (Fin k) ℂ V'ᗮ := stdOrthonormalBasis ℂ V'ᗮ
  let b : Fin m ⊕ Fin k → W :=
    Sum.elim (fun j ↦ (eV.symm (uV j) : W)) (fun l ↦ (uPerp l : W))
  have hb_orth : Orthonormal ℂ b := by
    refine ⟨?_, ?_⟩
    · rintro (j | l)
      · exact uV.orthonormal.1 j
      · exact uPerp.orthonormal.1 l
    · rintro (j₁ | l₁) (j₂ | l₂) hne
      · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inl h)
        exact uV.orthonormal.2 hj
      · exact (uPerp l₂).2 _ (eV.symm (uV j₁)).2
      · rw [← inner_conj_symm]
        have h0 : ⟪b (Sum.inl j₂), b (Sum.inr l₁)⟫_ℂ = 0 :=
          (uPerp l₁).2 _ (eV.symm (uV j₂)).2
        rw [h0, map_zero]
      · have hl : l₁ ≠ l₂ := fun h ↦ hne (congrArg Sum.inr h)
        exact uPerp.orthonormal.2 hl
  have hcard : Fintype.card (Fin m ⊕ Fin k) = Module.finrank ℂ W := by
    simp [hM, hmk]
  let obSum : OrthonormalBasis (Fin m ⊕ Fin k) ℂ W :=
    (basisOfOrthonormalOfCardEqFinrank hb_orth hcard).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hb_orth)
  let eIdx : Fin m ⊕ Fin k ≃ Fin M := finSumFinEquiv.trans (finCongr hmk)
  refine ⟨obSum.reindex eIdx, fun i ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  change (∃ j : Fin m, ((obSum (eIdx.symm i) : W) : E) = (uV j : E)) ∨
    ((obSum (eIdx.symm i) : W) : E) ∈ Vᗮ
  have hob : obSum (eIdx.symm i) = b (eIdx.symm i) := by
    dsimp [obSum]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  rw [hob]
  cases eIdx.symm i with
  | inl j => exact Or.inl ⟨j, rfl⟩
  | inr l =>
    refine Or.inr ?_
    intro v hv
    have hv' : (⟨v, hVW hv⟩ : W) ∈ V' := hv
    exact (uPerp l).2 ⟨v, hVW hv⟩ hv'

omit [CompleteSpace H₀] in
private theorem comp_rankOneProj_eq_comp_id_sub_subspaceProj {V : Submodule ℂ (Ell2 X H₀)}
    [V.HasOrthogonalProjection] {v : Ell2 X H₀} (hv : v ∈ Vᗮ) :
    (ContinuousLinearMap.id ℂ (Ell2 X H₀) - subspaceProj V).comp (rankOneProj v) =
      rankOneProj v := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    rankOneProj_apply]
  have hPv : subspaceProj V v = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact hv
  rw [map_smul, hPv, smul_zero, sub_zero]

private theorem sum_fin_dite_eq {α : Type*} [AddCommMonoid α] {k M : ℕ} (hk : k ≤ M)
    (f : Fin k → α) :
    (∑ j : Fin M, if hj : j.1 < k then f ⟨j.1, hj⟩ else 0) = ∑ i : Fin k, f i := by
  classical
  have hfilter :
      (∑ j : Fin M, if hj : j.1 < k then f ⟨j.1, hj⟩ else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k),
          if hj : j.1 < k then f ⟨j.1, hj⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  rw [hfilter]
  refine (Finset.sum_bij (fun (i : Fin k) _ ↦ Fin.castLE hk i) ?_ ?_ ?_ ?_).symm
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
  · intro j hj
    have hjlt : j.1 < k := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp [i.2]

end Helpers

/-! ## Theorem 2.6: Quantitative Decomposition for Finite-Rank Contractions -/

section Theorem26

/-- **Theorem 2.6** (`thm:quantitative decomposition general case`,
`Quantitative_decomposition.tex`, lines 385–469): for each $M \in \mathbb{N}$, there exist
constants $s_M, \alpha_M \in (0, 1)$ and $A_M, B_M \ge 1$ depending only on $M$ such that
whenever $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ is a contraction of rank $M$ and
$\chi_Y T$ is $(\varepsilon, R)$-quasi-local for $\varepsilon \in (0, s_M)$ and $R > 0$, then
$(\ker T)^\perp$ has an orthonormal basis $\{u^{(1)}, \dots, u^{(M)}\}$ for which each
$\chi_Y T P_{u^{(i)}}$ is $(A_M \varepsilon^{\alpha_M}, B_M R)$-quasi-local. -/
theorem exists_quantitative_decomposition_general (M : ℕ) :
    ∃ s α A B : ℝ,
      s ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioo 0 1 ∧ 1 ≤ A ∧ 1 ≤ B ∧
      ∀ {X : Type u} [PseudoMetricSpace X] {H₀ : Type v}
        [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
        (Y : Set X) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀},
        ‖T‖ ≤ 1 → HasRank M T →
        ∀ {ε R : ℝ}, ε ∈ Set.Ioo 0 s → 0 < R →
          IsQuasiLocalAt ε R ((indicatorProj Y).comp T) →
          ∃ u : OrthonormalBasis (Fin M) ℂ
              (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ,
            ∀ i : Fin M,
              IsQuasiLocalAt (A * ε ^ α) (B * R)
                (((indicatorProj Y).comp T).comp (rankOneProj (u i : Ell2 X H₀))) := by
  by_cases hM0 : M = 0
  · subst hM0
    refine ⟨1 / 2, 1 / 2, 1, 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      le_rfl, le_rfl, ?_⟩
    intro X _ H₀ _ _ _ Y T _ hT_rank ε R _ _ _
    have : FiniteDimensional ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ :=
      finiteDimensional_ker_orthogonal hT_rank
    have hfin : Module.finrank ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ = 0 :=
      finrank_ker_orthogonal hT_rank
    exact ⟨(stdOrthonormalBasis ℂ _).reindex (finCongr hfin), fun i ↦ i.elim0⟩
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    obtain ⟨t, β, C, D, ht, hβ, hC, hD, hsub⟩ :=
      exists_quantitative_decomposition_subspace_le.{u, v} M
    let α : ℝ := β / (2 * (1 + 2 * (M : ℝ) * β))
    let K : ℝ := 4 * (M : ℝ) * ((4 : ℝ) ^ M - 1) * (2 * (M : ℝ) + 2) ^ M / 3
    let γ : ℝ := 1 - 2 * (M : ℝ) * α
    have hdenom_pos : 0 < 1 + 2 * (M : ℝ) * β := by nlinarith [hM1, hβ.1]
    have hα_pos : 0 < α := div_pos hβ.1 (by linarith)
    have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by nlinarith [hM1, hβ.1, hβ.2])
    have hγ_eq : γ = (1 + (M : ℝ) * β) / (1 + 2 * (M : ℝ) * β) := by
      dsimp [γ, α]; field_simp; ring
    have hγ_pos : 0 < γ := hγ_eq ▸ div_pos (by nlinarith [hM1, hβ.1]) hdenom_pos
    have hα_le_βγ : α ≤ β * γ := by
      rw [hγ_eq]
      have hdiff :
          β * ((1 + (M : ℝ) * β) / (1 + 2 * (M : ℝ) * β)) -
            β / (2 * (1 + 2 * (M : ℝ) * β)) =
          β * (1 + 2 * (M : ℝ) * β) / (2 * (1 + 2 * (M : ℝ) * β)) := by
        field_simp; ring
      have hpos := div_pos (mul_pos hβ.1 hdenom_pos) (show (0 : ℝ) < 2 * (1 + 2 * (M : ℝ) * β) by
        linarith)
      linarith [hdiff, hpos]
    have h4M : (1 : ℝ) < (4 : ℝ) ^ M :=
      lt_of_lt_of_le (by norm_num) ((pow_one (4 : ℝ)).symm.trans_le
        (pow_le_pow_right₀ (by norm_num) hMpos))
    have hK_pos : 0 < K := by
      dsimp [K]
      have h4M_sub : 0 < (4 : ℝ) ^ M - 1 := by linarith
      positivity
    let s : ℝ := min (1 / 2) ((t / (2 * K)) ^ (1 / γ))
    have hs_pos : 0 < s :=
      lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos ht.1 (by positivity)) _)
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let A : ℝ := 2 + C * K ^ β
    let B : ℝ := 2 * (M : ℝ) * D + 1
    have hA_ge1 : 1 ≤ A := by
      linarith [mul_nonneg (show (0 : ℝ) ≤ C by linarith) (Real.rpow_pos_of_pos hK_pos β).le]
    have hB_ge1 : 1 ≤ B := by nlinarith [hM1, hD]
    refine ⟨s, α, A, B, ⟨hs_pos, hs_lt1⟩, ⟨hα_pos, hα_lt1⟩, hA_ge1, hB_ge1, ?_⟩
    intro X _ H₀ _ _ _ Y T hT_norm hT_rank ε R hε hR hql_YT
    have hε_lt1 : ε < 1 := hε.2.trans hs_lt1
    have hδ_pos : 0 < ε ^ (2 * α) := Real.rpow_pos_of_pos hε.1 _
    have hδ_le1 : ε ^ (2 * α) ≤ 1 := Real.rpow_le_one hε.1.le hε_lt1.le (by positivity)
    obtain ⟨r, hr, c, V, _, hVW, hfinV_le, hPV_eq, hc_bound, hlow_bound⟩ :=
      exists_spectral_poly_projection Y hT_norm hT_rank hδ_pos hδ_le1
    have hS_norm : ‖localizedGram Y T‖ ≤ 1 := norm_localizedGram_le Y hT_norm
    have hS_ql : IsQuasiLocalAt (2 * ε) (2 * R) (localizedGram Y T) :=
      isQuasiLocalAt_localizedGram Y hT_norm hql_YT
    have hP_ql : IsQuasiLocalAt (K * ε ^ γ) (2 * (M : ℝ) * R) (subspaceProj V) := by
      rw [isQuasiLocalAt_iff]
      intro E F hEF
      have hdecomp :
          (indicatorProj E).comp ((subspaceProj V).comp (indicatorProj F)) =
            ∑ j : Fin r, (c j : ℂ) •
              (indicatorProj E).comp
                (((localizedGram Y T) ^ (j.1 + 1)).comp (indicatorProj F)) := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, hPV_eq, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, map_sum, map_smul]
      rw [hdecomp]
      have htri :
          ‖∑ j : Fin r, (c j : ℂ) •
              (indicatorProj E).comp
                (((localizedGram Y T) ^ (j.1 + 1)).comp (indicatorProj F))‖ ≤
            ∑ j : Fin r, |c j| *
              ‖(indicatorProj E).comp
                (((localizedGram Y T) ^ (j.1 + 1)).comp (indicatorProj F))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, Complex.norm_real]
        rfl
      have hterm_lt : ∀ j : Fin r,
          ‖(indicatorProj E).comp (((localizedGram Y T) ^ (j.1 + 1)).comp (indicatorProj F))‖ <
            2 * (M : ℝ) * ε := by
        intro j
        have hql_pow := isQuasiLocalAt_pow_contraction hS_norm hS_ql j.1
        have hj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le j.2 hr)
        have hε_mono : ((j.1 + 1 : ℕ) : ℝ) * (2 * ε) ≤ 2 * (M : ℝ) * ε := by
          have := mul_le_mul_of_nonneg_right hj_le (mul_nonneg zero_le_two hε.1.le)
          linarith only [this]
        have hR_mono : ((j.1 + 1 : ℕ) : ℝ) * (2 * R) ≤ 2 * (M : ℝ) * R := by
          have := mul_le_mul_of_nonneg_right hj_le (mul_nonneg zero_le_two hR.le)
          linarith only [this]
        exact (isQuasiLocalAt_iff _ _ _).mp (hql_pow.mono hε_mono hR_mono) E F hEF
      have hprod_le : (2 * (M : ℝ) * ε) * ∑ j : Fin r, |c j| ≤ K * ε ^ γ := by
        have h2Mε_nn : 0 ≤ 2 * (M : ℝ) * ε :=
          mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) hε.1.le
        have h1 : (2 * (M : ℝ) * ε) * ∑ j : Fin r, |c j| ≤
            (2 * (M : ℝ) * ε) *
              (((2 * (M : ℝ) + 2) / ε ^ (2 * α)) ^ M * (2 * ((4 : ℝ) ^ M - 1) / 3)) :=
          mul_le_mul_of_nonneg_left hc_bound h2Mε_nn
        refine h1.trans_eq ?_
        have hpow_div :
            ((2 * (M : ℝ) + 2) / ε ^ (2 * α)) ^ M =
              (2 * (M : ℝ) + 2) ^ M / ε ^ (2 * (M : ℝ) * α) := by
          rw [div_pow, ← Real.rpow_natCast (ε ^ (2 * α)) M, ← Real.rpow_mul hε.1.le]
          congr 2
          ring
        have hrpow_sub : ε / ε ^ (2 * (M : ℝ) * α) = ε ^ γ := by
          dsimp [γ]
          rw [Real.rpow_sub hε.1, Real.rpow_one]
        rw [hpow_div]
        calc (2 * (M : ℝ) * ε) *
              ((2 * (M : ℝ) + 2) ^ M / ε ^ (2 * (M : ℝ) * α) * (2 * ((4 : ℝ) ^ M - 1) / 3))
            = (4 * (M : ℝ) * ((4 : ℝ) ^ M - 1) * (2 * (M : ℝ) + 2) ^ M / 3) *
                (ε / ε ^ (2 * (M : ℝ) * α)) := by ring
          _ = K * ε ^ γ := by rw [hrpow_sub]
      by_cases hcz : ∃ j : Fin r, c j ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hcz
        have hsum_lt :
            (∑ j : Fin r, |c j| *
                ‖(indicatorProj E).comp
                  (((localizedGram Y T) ^ (j.1 + 1)).comp (indicatorProj F))‖) <
              ∑ j : Fin r, |c j| * (2 * (M : ℝ) * ε) := by
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · exact mul_le_mul_of_nonneg_left (hterm_lt j).le (abs_nonneg _)
          · exact mul_lt_mul_of_pos_left (hterm_lt j₀) (abs_pos.mpr hj₀)
        rw [← Finset.sum_mul, mul_comm] at hsum_lt
        exact (htri.trans_lt hsum_lt).trans_le hprod_le
      · push Not at hcz
        have hzero : (∑ j : Fin r, |c j| *
            ‖(indicatorProj E).comp
              (((localizedGram Y T) ^ (j.1 + 1)).comp (indicatorProj F))‖) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hcz j]
        rw [hzero] at htri
        exact htri.trans_lt (mul_pos hK_pos (Real.rpow_pos_of_pos hε.1 γ))
    have hKεγ_pos : 0 < K * ε ^ γ := mul_pos hK_pos (Real.rpow_pos_of_pos hε.1 γ)
    have hKεγ_lt_t : K * ε ^ γ < t := by
      have hε_lt_pow : ε < (t / (2 * K)) ^ (1 / γ) := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hrpow_lt : ε ^ γ < t / (2 * K) := by
        calc ε ^ γ < ((t / (2 * K)) ^ (1 / γ)) ^ γ :=
              Real.rpow_lt_rpow hε.1.le hε_lt_pow hγ_pos
          _ = (t / (2 * K)) ^ ((1 / γ) * γ) := by
              rw [← Real.rpow_mul (div_pos ht.1 (by positivity)).le]
          _ = t / (2 * K) := by
              rw [one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
      have hmul_lt : K * ε ^ γ < K * (t / (2 * K)) := mul_lt_mul_of_pos_left hrpow_lt hK_pos
      have hKsimp : K * (t / (2 * K)) = t / 2 := by field_simp
      linarith [ht.1]
    have h2MR_pos : 0 < 2 * (M : ℝ) * R := by positivity
    have hP_ql_univ :
        IsQuasiLocalAt (K * ε ^ γ) (2 * (M : ℝ) * R)
          ((indicatorProj Set.univ).comp (subspaceProj V)) := by
      simpa using hP_ql
    obtain ⟨uV, huV⟩ :=
      hsub Set.univ V hfinV_le ⟨hKεγ_pos, hKεγ_lt_t⟩ h2MR_pos hP_ql_univ
    have : FiniteDimensional ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ :=
      finiteDimensional_ker_orthogonal hT_rank
    have hfinW : Module.finrank ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ = M :=
      finrank_ker_orthogonal hT_rank
    obtain ⟨u, hu_cases⟩ := exists_orthonormalBasis_extend hVW rfl hfinW uV
    refine ⟨u, fun i ↦ ?_⟩
    rcases hu_cases i with ⟨j, hij⟩ | hi_perp
    · rw [hij]
      have hPu_ql :
          IsQuasiLocalAt (C * (K * ε ^ γ) ^ β) (D * (2 * (M : ℝ) * R))
            (rankOneProj (uV j : Ell2 X H₀)) := by
        simpa using huV j
      have hYT_norm : ‖(indicatorProj Y).comp T‖ ≤ 1 := by
        calc ‖(indicatorProj Y).comp T‖
            ≤ ‖(indicatorProj Y : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ * ‖T‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * 1 := mul_le_mul (norm_indicatorProj_le Y) hT_norm (norm_nonneg T) zero_le_one
          _ = 1 := one_mul 1
      have hcomp := isQuasiLocalAt_comp_contraction hql_YT hPu_ql hYT_norm
        (norm_rankOneProj_le (uV j : Ell2 X H₀))
      have hε_bound : ε + C * (K * ε ^ γ) ^ β ≤ A * ε ^ α := by
        have hε_le : ε ≤ ε ^ α := by
          calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
            _ ≤ ε ^ α := Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le hα_lt1.le
        have hpow_eq : (K * ε ^ γ) ^ β = K ^ β * ε ^ (β * γ) := by
          rw [Real.mul_rpow hK_pos.le (Real.rpow_pos_of_pos hε.1 γ).le,
            ← Real.rpow_mul hε.1.le, mul_comm γ β]
        have hβγ_le : ε ^ (β * γ) ≤ ε ^ α :=
          Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le hα_le_βγ
        have hCK_nn : 0 ≤ C * K ^ β :=
          mul_nonneg (by linarith) (Real.rpow_pos_of_pos hK_pos β).le
        rw [hpow_eq]
        calc ε + C * (K ^ β * ε ^ (β * γ))
            = ε + (C * K ^ β) * ε ^ (β * γ) := by ring
          _ ≤ ε ^ α + (C * K ^ β) * ε ^ α :=
              add_le_add hε_le (mul_le_mul_of_nonneg_left hβγ_le hCK_nn)
          _ = (1 + C * K ^ β) * ε ^ α := by ring
          _ ≤ (2 + C * K ^ β) * ε ^ α :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hε.1 α).le
          _ = A * ε ^ α := rfl
      have hR_bound : R + D * (2 * (M : ℝ) * R) ≤ B * R := by
        dsimp [B]
        linarith
      exact hcomp.mono hε_bound hR_bound
    · refine isQuasiLocalAt_of_norm_lt (B * R) ?_
      have hfact :
          ((indicatorProj Y).comp T).comp (rankOneProj (u i : Ell2 X H₀)) =
            (((indicatorProj Y).comp T).comp
              (ContinuousLinearMap.id ℂ (Ell2 X H₀) - subspaceProj V)).comp
                (rankOneProj (u i : Ell2 X H₀)) := by
        symm
        rw [ContinuousLinearMap.comp_assoc, comp_rankOneProj_eq_comp_id_sub_subspaceProj hi_perp]
      have hsqrt_eq : Real.sqrt (2 * ε ^ (2 * α)) = Real.sqrt 2 * ε ^ α := by
        have hsq : (ε ^ α) ^ 2 = ε ^ (2 * α) := by
          rw [← Real.rpow_natCast (ε ^ α) 2, ← Real.rpow_mul hε.1.le]
          congr 1
          push_cast
          ring
        rw [Real.sqrt_mul (by norm_num), ← hsq, Real.sqrt_sq (Real.rpow_pos_of_pos hε.1 α).le]
      have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
        have h : (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
        calc Real.sqrt 2 < Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
          _ = 2 := Real.sqrt_sq (by norm_num)
      have hCK_pos : 0 < C * K ^ β := mul_pos (by linarith) (Real.rpow_pos_of_pos hK_pos β)
      calc ‖((indicatorProj Y).comp T).comp (rankOneProj (u i : Ell2 X H₀))‖
          = ‖((((indicatorProj Y).comp T).comp
                (ContinuousLinearMap.id ℂ (Ell2 X H₀) - subspaceProj V)).comp
                  (rankOneProj (u i : Ell2 X H₀)))‖ := by rw [hfact]
        _ ≤ ‖((indicatorProj Y).comp T).comp
              (ContinuousLinearMap.id ℂ (Ell2 X H₀) - subspaceProj V)‖ *
              ‖rankOneProj (u i : Ell2 X H₀)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Real.sqrt (2 * ε ^ (2 * α)) * 1 :=
            mul_le_mul hlow_bound (norm_rankOneProj_le _) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * ε ^ α := by rw [mul_one, hsqrt_eq]
        _ < 2 * ε ^ α := mul_lt_mul_of_pos_right hsqrt2_lt2 (Real.rpow_pos_of_pos hε.1 α)
        _ < (2 + C * K ^ β) * ε ^ α :=
            mul_lt_mul_of_pos_right (by linarith only [hCK_pos]) (Real.rpow_pos_of_pos hε.1 α)
        _ = A * ε ^ α := rfl

/-- Uniform version of **Theorem 2.6** (`thm:quantitative decomposition general case`,
`Quantitative_decomposition.tex`, lines 385–469 and line 475): for each $M \in \mathbb{N}$,
there exist constants $s_M, \alpha_M \in (0, 1)$ and $A_M, B_M \ge 1$ depending only on $M$
that work simultaneously for all contractions of rank $k \le M$. -/
theorem exists_quantitative_decomposition_general_le (M : ℕ) :
    ∃ s α A B : ℝ,
      s ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioo 0 1 ∧ 1 ≤ A ∧ 1 ≤ B ∧
      ∀ {X : Type u} [PseudoMetricSpace X] {H₀ : Type v}
        [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
        (Y : Set X) {k : ℕ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀},
        k ≤ M → ‖T‖ ≤ 1 → HasRank k T →
        ∀ {ε R : ℝ}, ε ∈ Set.Ioo 0 s → 0 < R →
          IsQuasiLocalAt ε R ((indicatorProj Y).comp T) →
          ∃ u : OrthonormalBasis (Fin k) ℂ
              (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ,
            ∀ i : Fin k,
              IsQuasiLocalAt (A * ε ^ α) (B * R)
                (((indicatorProj Y).comp T).comp (rankOneProj (u i : Ell2 X H₀))) := by
  induction M with
  | zero =>
    obtain ⟨s, α, A, B, hs, hα, hA, hB, hmain⟩ :=
      exists_quantitative_decomposition_general.{u, v} 0
    refine ⟨s, α, A, B, hs, hα, hA, hB, ?_⟩
    intro X _ H₀ _ _ _ Y k T hk hT_norm hT_rank ε R hε hR hql
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact hmain Y hT_norm hT_rank hε hR hql
  | succ M ih =>
    obtain ⟨s₁, α₁, A₁, B₁, hs₁, hα₁, hA₁, hB₁, hmain₁⟩ := ih
    obtain ⟨s₂, α₂, A₂, B₂, hs₂, hα₂, hA₂, hB₂, hmain₂⟩ :=
      exists_quantitative_decomposition_general.{u, v} (M + 1)
    refine ⟨min s₁ s₂, min α₁ α₂, max A₁ A₂, max B₁ B₂,
      ⟨lt_min hs₁.1 hs₂.1, lt_of_le_of_lt (min_le_left _ _) hs₁.2⟩,
      ⟨lt_min hα₁.1 hα₂.1, lt_of_le_of_lt (min_le_left _ _) hα₁.2⟩,
      le_trans hA₁ (le_max_left _ _), le_trans hB₁ (le_max_left _ _), ?_⟩
    intro X _ H₀ _ _ _ Y k T hk hT_norm hT_rank ε R hε hR hql
    have hε1 : ε ∈ Set.Ioo 0 s₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hε2 : ε ∈ Set.Ioo 0 s₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
    have hε_lt1 : ε < 1 := hε1.2.trans hs₁.2
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · obtain ⟨u, hu⟩ := hmain₂ Y hT_norm hT_rank hε2 hR hql
      refine ⟨u, fun i ↦ (hu i).mono ?_ ?_⟩
      · calc A₂ * ε ^ α₂
            ≤ A₂ * ε ^ min α₁ α₂ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le (min_le_right _ _))
                (by linarith)
          _ ≤ max A₁ A₂ * ε ^ min α₁ α₂ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hε.1 _).le
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
    · obtain ⟨u, hu⟩ := hmain₁ Y (Nat.lt_succ_iff.mp hlt) hT_norm hT_rank hε1 hR hql
      refine ⟨u, fun i ↦ (hu i).mono ?_ ?_⟩
      · calc A₁ * ε ^ α₁
            ≤ A₁ * ε ^ min α₁ α₂ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le (min_le_left _ _))
                (by linarith)
          _ ≤ max A₁ A₂ * ε ^ min α₁ α₂ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hε.1 _).le
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le

end Theorem26

/-! ## Theorem B: Quantitative Decomposition for Block-Diagonal Contractions -/

section TheoremB

/-- **Theorem B** (`thm:quantitative decomposition intro`, `Quantitative_decomposition.tex`,
lines 189–191 and 474–480): for each $M \in \mathbb{N}$, there exist constants
$s_M, \alpha_M \in (0, 1)$ and $A_M, B_M \ge 1$ depending only on $M$ such that every
$(\varepsilon, R)$-quasi-local block-diagonal contraction $T \in \mathfrak{B}(\ell^2(X;
\mathcal{H}_0))$ on a coarse disjoint union $X = \bigsqcup_n X_n$ with block-rank at most $M$
and $\varepsilon \in (0, s_M)$, $R > 0$ decomposes as $T = \sum_{j=1}^M T^{(j)}$, where each
$T^{(j)}$ is a block-diagonal contraction with block-rank at most one that is
$(A_M \varepsilon^{\alpha_M}, B_M R)$-quasi-local. -/
theorem exists_quantitative_decomposition_blockDiag (M : ℕ) :
    ∃ s α A B : ℝ,
      s ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioo 0 1 ∧ 1 ≤ A ∧ 1 ≤ B ∧
      ∀ {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]
        [PseudoMetricSpace (Sigma X)]
        {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
        (_ : IsCoarseDisjointUnion X)
        {T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀},
        ‖T‖ ≤ 1 → HasBlockRankAtMost M T →
        ∀ {ε R : ℝ}, ε ∈ Set.Ioo 0 s → 0 < R → IsQuasiLocalAt ε R T →
          ∃ pieces : Fin M → (Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀),
            T = ∑ j : Fin M, pieces j ∧
            ∀ j : Fin M,
              ‖pieces j‖ ≤ 1 ∧
              HasBlockRankAtMost 1 (pieces j) ∧
              IsQuasiLocalAt (A * ε ^ α) (B * R) (pieces j) := by
  obtain ⟨s, α, A, B, hs, hα, hA, hB, hgen⟩ :=
    exists_quantitative_decomposition_general_le.{u, v} M
  refine ⟨s, α, 2 * A, B, hs, hα, by linarith, hB, ?_⟩
  intro X _ _ H₀ _ _ _ hX T hT_norm hT_rank ε R hε hR hql
  obtain ⟨Tn, C, hC, hTC, rfl, hrank⟩ := (hasBlockRankAtMost_iff M T).mp hT_rank
  let kn : ℕ → ℕ := fun n ↦
    Module.finrank ℂ (LinearMap.range (Tn n : Ell2 (X n) H₀ →ₗ[ℂ] Ell2 (X n) H₀))
  have hkn_le : ∀ n : ℕ, kn n ≤ M := fun n ↦ ((hasRankLE_iff M (Tn n)).mp (hrank n)).2
  have hbasis_ex : ∀ n : ℕ,
      ∃ u : OrthonormalBasis (Fin (kn n)) ℂ
          (LinearMap.ker (Tn n : Ell2 (X n) H₀ →ₗ[ℂ] Ell2 (X n) H₀))ᗮ,
        ∀ i : Fin (kn n),
          IsQuasiLocalAt (A * ε ^ α) (B * R)
            ((Tn n).comp (rankOneProj (u i : Ell2 (X n) H₀))) := by
    intro n
    have hTn_norm : ‖Tn n‖ ≤ 1 := (norm_le_norm_blockDiagOp Tn hC hTC n).trans hT_norm
    have hTn_rank : HasRank (kn n) (Tn n) :=
      (hasRank_iff (kn n) (Tn n)).mpr ⟨((hasRankLE_iff M (Tn n)).mp (hrank n)).1, rfl⟩
    have hTn_ql : IsQuasiLocalAt ε R ((indicatorProj Set.univ).comp (Tn n)) := by
      simpa using isQuasiLocalAt_block_of_blockDiagOp X hX Tn hC hTC hql n
    obtain ⟨u, hu⟩ := hgen Set.univ (hkn_le n) hTn_norm hTn_rank hε hR hTn_ql
    exact ⟨u, fun i ↦ by simpa using hu i⟩
  choose u hu using hbasis_ex
  let blockPiece : Fin M → ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀ :=
    fun j n ↦
      if hj : j.1 < kn n then
        (Tn n).comp (rankOneProj (u n ⟨j.1, hj⟩ : Ell2 (X n) H₀))
      else 0
  have hbp_norm : ∀ j n, ‖blockPiece j n‖ ≤ 1 := by
    intro j n
    dsimp [blockPiece]
    split_ifs with hj
    · have hTn_norm : ‖Tn n‖ ≤ 1 := (norm_le_norm_blockDiagOp Tn hC hTC n).trans hT_norm
      calc ‖(Tn n).comp (rankOneProj (u n ⟨j.1, hj⟩ : Ell2 (X n) H₀))‖
          ≤ ‖Tn n‖ * ‖rankOneProj (u n ⟨j.1, hj⟩ : Ell2 (X n) H₀)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul hTn_norm (norm_rankOneProj_le _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · simp
  have hbp_rank : ∀ j n, HasRankLE 1 (blockPiece j n) := by
    intro j n
    dsimp [blockPiece]
    split_ifs with hj
    · exact hasRankLE_one_comp_rankOneProj (Tn n) _
    · have h0 := hasRankLE_zero (X := X n) (H₀ := H₀)
      exact (hasRankLE_iff 1 0).mpr ⟨((hasRankLE_iff 0 0).mp h0).1, by
        have := ((hasRankLE_iff 0 0).mp h0).2; omega⟩
  have hbp_ql : ∀ j n, IsQuasiLocalAt (A * ε ^ α) (B * R) (blockPiece j n) := by
    intro j n
    dsimp [blockPiece]
    split_ifs with hj
    · exact hu n ⟨j.1, hj⟩
    · exact isQuasiLocalAt_zero (mul_pos (by linarith) (Real.rpow_pos_of_pos hε.1 α)) (B * R)
  have hbp_sum : ∀ n : ℕ, Tn n = ∑ j : Fin M, blockPiece j n := by
    intro n
    rw [eq_sum_comp_rankOneProj_of_orthonormalBasis_ker_orthogonal (u n)]
    exact (sum_fin_dite_eq (hkn_le n)
      (fun i : Fin (kn n) ↦ (Tn n).comp (rankOneProj (u n i : Ell2 (X n) H₀)))).symm
  let pieces : Fin M → (Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀) :=
    fun j ↦ blockDiagOp (blockPiece j) zero_le_one (hbp_norm j)
  refine ⟨pieces, ?_, fun j ↦ ⟨?_, ?_, ?_⟩⟩
  · dsimp [pieces]
    rw [blockDiagOp_sum]
    exact blockDiagOp_congr hbp_sum hC hTC _ _
  · exact norm_blockDiagOp_le _ zero_le_one (hbp_norm j)
  · exact (hasBlockRankAtMost_iff 1 (pieces j)).mpr
      ⟨blockPiece j, 1, zero_le_one, hbp_norm j, rfl, hbp_rank j⟩
  · have hAε_pos : 0 < A * ε ^ α := mul_pos (by linarith) (Real.rpow_pos_of_pos hε.1 α)
    have hlt : A * ε ^ α < (2 * A) * ε ^ α := by linarith
    exact isQuasiLocalAt_blockDiagOp X hX (blockPiece j) zero_le_one (hbp_norm j)
      hAε_pos.le hlt (hbp_ql j)

end TheoremB

end Papers.arxiv_2609_23004
