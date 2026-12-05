module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, "Note on adjacency spectra for twice punctured hypercubes",
arXiv:2608.27887 (v1), https://arxiv.org/abs/2608.27887v1. Original paper copyright (c) 2026
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_27887.RadialSubspaces

/-!
# Common Eigenspaces $\hat{\hat{V}}_{n-2k}$ and $S_n$-Representation on $k$-Subsets

This module proves part (vi) of Theorem 4 (`\label{thm:main}`, lines 584–592 and 629–632) of
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *Note on adjacency spectra for twice punctured
hypercubes* (`arXiv:2608.27887v1`), identifying the common $(n - 2k)$-eigenspaces
$\hat{\hat{V}}_{n-2k}$ of $A_{\hat{Q}_n}$ and $A_{\hat{\hat{Q}}_n}$ with the $S_n$-permutation
module on $k$-element subsets of `Fin n` modulo the trivial constant representation:

1. Transported eigenspace inclusions `map_puncturedCommonWeightSpace_le_eigenspace` and
   `map_twicePuncturedCommonWeightSpace_le_eigenspace`, and $S_n$-intertwining of the subspace
   embeddings (`puncturedCommonWeightSpaceEquiv_perm`, `twicePuncturedCommonWeightSpaceEquiv_perm`).
2. Direct-sum decomposition of the $k$-subset permutation module `{S : Finset (Fin n) // S.card = k}
   → ℝ` into the zero-sum hyperplane `powersetCardZeroSumSubspace n k` and the $1$-dimensional
   trivial constant line `powersetCardConstSubspace n k`
   (`permPowersetCardLin_eq_self_iff_mem_constSubspace`).
3. $S_n$-equivariant linear isomorphism `commonWeightSpaceEquivPowersetCardZeroSum n k :
   commonHypercubeWeightSpace n k ≃ₗ[ℝ] powersetCardZeroSumSubspace n k` satisfying
   `commonWeightSpaceEquivPowersetCardZeroSum_perm`.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- `map_puncturedCommonWeightSpace_le_eigenspace`,
  `map_twicePuncturedCommonWeightSpace_le_eigenspace`, `finrank_commonHypercubeWeightSpace_pos`.
- `permCommonHypercubeWeightSpaceLin`, `puncturedCommonWeightSpaceEquiv_perm`,
  `twicePuncturedCommonWeightSpaceEquiv_perm`.
- `powersetCardZeroSumSubspace`, `powersetCardConstSubspace`, `permPowersetCardLin_mem_zeroSum_iff`,
  `permPowersetCardZeroSumLin`, `permPowersetCardLin_eq_self_iff_mem_constSubspace`,
  `disjoint_powersetCardZeroSumSubspace_constSubspace`,
  `powersetCardZeroSumSubspace_sup_constSubspace`.
- `hypercubeWeightSpaceEquivPowersetCard_walshWeightSum`,
  `hypercubeWeightSpaceEquivPowersetCard_mem_zeroSum_iff`,
  `commonWeightSpaceEquivPowersetCardZeroSum`, `commonWeightSpaceEquivPowersetCardZeroSum_perm`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 3 (`\label{thm:main}` part (vi), lines 584–592 and 629–632).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_27887

open Finset Function Matrix Polynomial SimpleGraph

/-! ### Common Eigenspaces $\hat{\hat{V}}_{n-2k}$ and $S_n$-Representation on $k$-Subsets -/

section CommonEigenspaceRepresentation

/-- Transported inclusion of `puncturedCommonWeightSpace n k` into the $(n - 2k)$-eigenspace of
`puncturedHypercubeGraph n`. -/
theorem map_puncturedCommonWeightSpace_le_eigenspace (n k : ℕ) :
    Submodule.map (puncturedCubeSpaceEquiv n).toLinearMap (puncturedCommonWeightSpace n k) ≤
      (puncturedHypercubeGraph n).eigenspace ((n : ℝ) - 2 * (k : ℝ)) := by
  rintro _ ⟨g, hg, rfl⟩
  exact (puncturedCubeSpaceEquiv_mem_eigenspace_iff _ g).mpr
    (puncturedCommonWeightSpace_le_eigenspace n k hg)

/-- Transported inclusion of `twicePuncturedCommonWeightSpace n k` into the $(n - 2k)$-eigenspace
of `twicePuncturedHypercubeGraph n`. -/
theorem map_twicePuncturedCommonWeightSpace_le_eigenspace (n k : ℕ) :
    Submodule.map (twicePuncturedCubeSpaceEquiv n).toLinearMap
        (twicePuncturedCommonWeightSpace n k) ≤
      (twicePuncturedHypercubeGraph n).eigenspace ((n : ℝ) - 2 * (k : ℝ)) := by
  rintro _ ⟨g, hg, rfl⟩
  exact (twicePuncturedCubeSpaceEquiv_mem_eigenspace_iff _ g).mpr
    (twicePuncturedCommonWeightSpace_le_eigenspace n k hg)

/-- For `1 ≤ k ≤ n - 1`, `commonHypercubeWeightSpace n k` ($\hat{\hat{V}}_{n-2k}$) is nontrivial. -/
theorem finrank_commonHypercubeWeightSpace_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    0 < Module.finrank ℝ (commonHypercubeWeightSpace n k) := by
  have hle : k ≤ n := by omega
  rw [finrank_commonHypercubeWeightSpace hle]
  have hpos := Nat.choose_pos hle
  have hne1 : n.choose k ≠ 1 := fun h1 ↦ by
    rcases Nat.choose_eq_one_iff.mp h1 with rfl | rfl <;> omega
  omega

/-- Linear automorphism of `commonHypercubeWeightSpace n k` induced by `permZModCubeLin σ`. -/
noncomputable def permCommonHypercubeWeightSpaceLin {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    commonHypercubeWeightSpace n k ≃ₗ[ℝ] commonHypercubeWeightSpace n k where
  toFun x := ⟨permZModCubeLin σ x.1,
    (permZModCubeLin_mem_commonHypercubeWeightSpace_iff σ x.1).mpr x.2⟩
  invFun x := ⟨permZModCubeLin σ⁻¹ x.1,
    (permZModCubeLin_mem_commonHypercubeWeightSpace_iff σ⁻¹ x.1).mpr x.2⟩
  map_add' x y := Subtype.ext (map_add (permZModCubeLin σ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (permZModCubeLin σ) r x.1)
  left_inv x := Subtype.ext <| by
    dsimp only; rw [← permZModCubeLin_mul_apply, inv_mul_cancel, permZModCubeLin_one]; rfl
  right_inv x := Subtype.ext <| by
    dsimp only; rw [← permZModCubeLin_mul_apply, mul_inv_cancel, permZModCubeLin_one]; rfl

theorem permCommonHypercubeWeightSpaceLin_def {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : commonHypercubeWeightSpace n k) :
    (permCommonHypercubeWeightSpaceLin σ x : (Fin n → ZMod 2) → ℝ) = permZModCubeLin σ x.1 := rfl

@[simp, grind =] theorem permCommonHypercubeWeightSpaceLin_apply_coe {n k : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : commonHypercubeWeightSpace n k) :
    (permCommonHypercubeWeightSpaceLin σ x : (Fin n → ZMod 2) → ℝ) = permZModCubeLin σ x.1 := rfl

/-- `puncturedCommonWeightSpaceEquiv n k` intertwines the $S_n$-action on $\hat{V}$ with
`permCommonHypercubeWeightSpaceLin`. -/
theorem puncturedCommonWeightSpaceEquiv_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : puncturedCommonWeightSpace n k) :
    (puncturedCommonWeightSpaceEquiv n k).symm
        (permCommonHypercubeWeightSpaceLin σ (puncturedCommonWeightSpaceEquiv n k x)) =
      ⟨permPuncturedCubeSpaceLin σ x.1,
        (permZModCubeLin_mem_commonHypercubeWeightSpace_iff σ x.1.1).mpr x.2⟩ := rfl

/-- `twicePuncturedCommonWeightSpaceEquiv n k` intertwines the $S_n$-action on $\hat{\hat{V}}$ with
`permCommonHypercubeWeightSpaceLin`. -/
theorem twicePuncturedCommonWeightSpaceEquiv_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : twicePuncturedCommonWeightSpace n k) :
    (twicePuncturedCommonWeightSpaceEquiv n k).symm
        (permCommonHypercubeWeightSpaceLin σ (twicePuncturedCommonWeightSpaceEquiv n k x)) =
      ⟨permTwicePuncturedCubeSpaceLin σ x.1,
        (permZModCubeLin_mem_commonHypercubeWeightSpace_iff σ x.1.1).mpr x.2⟩ := rfl

/-- The zero-sum hyperplane `{h | ∑ S, h S = 0}` inside the real permutation module on $k$-element
subsets of `Fin n`. -/
def powersetCardZeroSumSubspace (n k : ℕ) :
    Submodule ℝ ({S : Finset (Fin n) // S.card = k} → ℝ) where
  carrier := {h | ∑ S : {S : Finset (Fin n) // S.card = k}, h S = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Pi.add_def, Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c _ hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]

theorem powersetCardZeroSumSubspace_def (n k : ℕ) :
    (powersetCardZeroSumSubspace n k : Set ({S : Finset (Fin n) // S.card = k} → ℝ)) =
      {h | ∑ S : {S : Finset (Fin n) // S.card = k}, h S = 0} := rfl

@[simp, grind =] theorem mem_powersetCardZeroSumSubspace_iff {n k : ℕ}
    {h : {S : Finset (Fin n) // S.card = k} → ℝ} :
    h ∈ powersetCardZeroSumSubspace n k ↔
      ∑ S : {S : Finset (Fin n) // S.card = k}, h S = 0 := Iff.rfl

/-- The trivial constant subrepresentation `span {1}` inside the real permutation module on
$k$-element subsets of `Fin n`. -/
def powersetCardConstSubspace (n k : ℕ) :
    Submodule ℝ ({S : Finset (Fin n) // S.card = k} → ℝ) :=
  Submodule.span ℝ {fun _ ↦ (1 : ℝ)}

theorem powersetCardConstSubspace_def (n k : ℕ) :
    powersetCardConstSubspace n k = Submodule.span ℝ {fun _ ↦ (1 : ℝ)} := rfl

@[simp, grind =] theorem mem_powersetCardConstSubspace_iff {n k : ℕ}
    {h : {S : Finset (Fin n) // S.card = k} → ℝ} :
    h ∈ powersetCardConstSubspace n k ↔ ∃ c : ℝ, ∀ S, h S = c := by
  rw [powersetCardConstSubspace_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun S ↦ by simpa using (congrFun hc S).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun S ↦ by simpa using (hc S).symm⟩⟩

/-- `permPowersetCardLin σ` preserves membership in `powersetCardZeroSumSubspace n k`. -/
theorem permPowersetCardLin_mem_zeroSum_iff {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (h : {S : Finset (Fin n) // S.card = k} → ℝ) :
    permPowersetCardLin σ h ∈ powersetCardZeroSumSubspace n k ↔
      h ∈ powersetCardZeroSumSubspace n k := by
  rw [mem_powersetCardZeroSumSubspace_iff, mem_powersetCardZeroSumSubspace_iff]
  simp only [permPowersetCardLin_apply]; rw [Equiv.sum_comp (permPowersetCard σ⁻¹)]

/-- Induced $S_n$-action on the zero-sum hyperplane `powersetCardZeroSumSubspace n k`. -/
def permPowersetCardZeroSumLin {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    powersetCardZeroSumSubspace n k ≃ₗ[ℝ] powersetCardZeroSumSubspace n k where
  toFun x := ⟨permPowersetCardLin σ x.1, (permPowersetCardLin_mem_zeroSum_iff σ x.1).mpr x.2⟩
  invFun x := ⟨permPowersetCardLin σ⁻¹ x.1, (permPowersetCardLin_mem_zeroSum_iff σ⁻¹ x.1).mpr x.2⟩
  map_add' x y := Subtype.ext (map_add (permPowersetCardLin σ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (permPowersetCardLin σ) r x.1)
  left_inv x := Subtype.ext <| funext fun S ↦ by
    change x.1 (permPowersetCard σ⁻¹ (permPowersetCard σ S)) = x.1 S
    rw [← permPowersetCard_symm, Equiv.symm_apply_apply]
  right_inv x := Subtype.ext <| funext fun S ↦ by
    change x.1 (permPowersetCard σ (permPowersetCard σ⁻¹ S)) = x.1 S
    rw [← permPowersetCard_symm, Equiv.apply_symm_apply]

theorem permPowersetCardZeroSumLin_def {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : powersetCardZeroSumSubspace n k) :
    (permPowersetCardZeroSumLin σ x : {S : Finset (Fin n) // S.card = k} → ℝ) =
      permPowersetCardLin σ x.1 := rfl

@[simp, grind =] theorem permPowersetCardZeroSumLin_apply_coe {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : powersetCardZeroSumSubspace n k) :
    (permPowersetCardZeroSumLin σ x : {S : Finset (Fin n) // S.card = k} → ℝ) =
      permPowersetCardLin σ x.1 := rfl

/-- A function on $k$-subsets of `Fin n` is $S_n$-fixed under `permPowersetCardLin` if and only if
it lies in the trivial constant subspace `powersetCardConstSubspace n k`. -/
theorem permPowersetCardLin_eq_self_iff_mem_constSubspace {n k : ℕ}
    {h : {S : Finset (Fin n) // S.card = k} → ℝ} :
    (∀ σ : Equiv.Perm (Fin n), permPowersetCardLin σ h = h) ↔
      h ∈ powersetCardConstSubspace n k := by
  rw [mem_powersetCardConstSubspace_iff]
  refine ⟨fun hfix ↦ ?_, fun ⟨c, hc⟩ _ ↦ funext fun S ↦ by simp [hc]⟩
  by_cases hne : Nonempty {S : Finset (Fin n) // S.card = k}
  · obtain ⟨S₀⟩ := hne; refine ⟨h S₀, fun S ↦ ?_⟩
    let u₀ := (zmodWeightSliceEquivPowersetCard n k).symm S₀
    let u := (zmodWeightSliceEquivPowersetCard n k).symm S
    obtain ⟨σ, hσ⟩ := exists_permZModCube_eq_iff_zmodHammingWeight_eq.mpr (u.2.trans u₀.2.symm)
    have hperm := zmodWeightSliceEquivPowersetCard_perm σ u
    rw [show permZModWeightSlice σ u = u₀ from Subtype.ext hσ,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hperm
    have heval := congrFun (hfix σ) S₀
    rw [permPowersetCardLin_apply, hperm, ← permPowersetCard_symm, Equiv.symm_apply_apply] at heval
    exact heval.trans (congrArg h hperm.symm)
  · rw [not_nonempty_iff] at hne; exact ⟨0, fun S ↦ (hne.false S).elim⟩

private lemma card_powersetCard_subtype (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
  rw [← Fintype.card_congr (zmodWeightSliceEquivPowersetCard n k), card_zmodWeightSlice]

/-- `powersetCardZeroSumSubspace n k` and `powersetCardConstSubspace n k` are disjoint. -/
theorem disjoint_powersetCardZeroSumSubspace_constSubspace (n k : ℕ) :
    Disjoint (powersetCardZeroSumSubspace n k) (powersetCardConstSubspace n k) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro h hmem
  rcases Submodule.mem_inf.mp hmem with ⟨hz, hc⟩
  rcases mem_powersetCardConstSubspace_iff.mp hc with ⟨c, hconst⟩
  rw [mem_powersetCardZeroSumSubspace_iff] at hz
  have hsum : (∑ S : {S : Finset (Fin n) // S.card = k}, h S) = (n.choose k : ℝ) * c := by
    simp only [hconst, Finset.sum_const, Finset.card_univ, card_powersetCard_subtype, nsmul_eq_mul]
  rw [hsum] at hz
  by_cases hkn : k ≤ n
  · have hc0 := (mul_eq_zero.mp hz).resolve_left (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
    ext S; rw [hconst S, hc0]; rfl
  · have hempty : IsEmpty {S : Finset (Fin n) // S.card = k} := Fintype.card_eq_zero_iff.mp
      (by rw [card_powersetCard_subtype, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hkn)])
    ext S; exact (hempty.false S).elim

/-- The permutation module on $k$-subsets of `Fin n` decomposes as the internal direct sum of
`powersetCardZeroSumSubspace n k` and `powersetCardConstSubspace n k`. -/
theorem powersetCardZeroSumSubspace_sup_constSubspace (n k : ℕ) :
    powersetCardZeroSumSubspace n k ⊔ powersetCardConstSubspace n k = ⊤ := by
  rw [eq_top_iff]; intro h _
  by_cases hkn : k ≤ n
  · have hpos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    let c : ℝ := (∑ S : {S : Finset (Fin n) // S.card = k}, h S) / (n.choose k : ℝ)
    let g : {S : Finset (Fin n) // S.card = k} → ℝ := fun S ↦ h S - c
    have hg : g ∈ powersetCardZeroSumSubspace n k := by
      rw [mem_powersetCardZeroSumSubspace_iff]
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        card_powersetCard_subtype, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hpos.ne', sub_self]
    have hc : (fun _ : {S : Finset (Fin n) // S.card = k} ↦ c) ∈
        powersetCardConstSubspace n k := mem_powersetCardConstSubspace_iff.mpr ⟨c, fun _ ↦ rfl⟩
    rw [show h = g + fun _ ↦ c from funext fun S ↦ by simp [g]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hg) (Submodule.mem_sup_right hc)
  · have hempty : IsEmpty {S : Finset (Fin n) // S.card = k} := Fintype.card_eq_zero_iff.mp
      (by rw [card_powersetCard_subtype, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hkn)])
    rw [show h = 0 from funext fun S ↦ (hempty.false S).elim]; exact Submodule.zero_mem _

@[simp] theorem finrank_powersetCardConstSubspace {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (powersetCardConstSubspace n k) = 1 := by
  rw [powersetCardConstSubspace_def]; refine finrank_span_singleton ?_
  have hpos : 0 < Fintype.card {S : Finset (Fin n) // S.card = k} := by
    rw [card_powersetCard_subtype]; exact Nat.choose_pos hk
  obtain ⟨S₀⟩ := Fintype.card_pos_iff.mp hpos; exact fun h0 ↦ one_ne_zero (congrFun h0 S₀)

@[simp] theorem finrank_powersetCardZeroSumSubspace {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (powersetCardZeroSumSubspace n k) = n.choose k - 1 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (powersetCardZeroSumSubspace n k) (powersetCardConstSubspace n k)
  rw [powersetCardZeroSumSubspace_sup_constSubspace,
    (disjoint_powersetCardZeroSumSubspace_constSubspace n k).eq_bot, finrank_bot, add_zero,
    finrank_top, Module.finrank_pi, card_powersetCard_subtype,
    finrank_powersetCardConstSubspace hk] at hsum
  omega

private lemma hypercubeWeightSpaceEquivPowersetCard_apply_aux (n k : ℕ)
    (x : hypercubeWeightSpace n k) (S : {S : Finset (Fin n) // S.card = k}) :
    hypercubeWeightSpaceEquivPowersetCard n k x S =
      (hypercubeWeightBasis n k).repr x ((zmodWeightSliceEquivPowersetCard n k).symm S) := by
  conv_lhs => rw [← (hypercubeWeightBasis n k).sum_repr x]
  simp only [map_sum, map_smul, hypercubeWeightSpaceEquivPowersetCard_basis,
    Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ((zmodWeightSliceEquivPowersetCard n k).symm S)]
  · simp
  · intro u _ hne
    exact ite_eq_right fun hS ↦ hne ((zmodWeightSliceEquivPowersetCard n k).injective
      (hS.symm.trans ((zmodWeightSliceEquivPowersetCard n k).apply_symm_apply S).symm))
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- Under `hypercubeWeightSpaceEquivPowersetCard n k`, `walshWeightSum n k` ($f_k$) maps to the
constant function `1` on $k$-subsets. -/
theorem hypercubeWeightSpaceEquivPowersetCard_walshWeightSum (n k : ℕ) :
    hypercubeWeightSpaceEquivPowersetCard n k
        ⟨walshWeightSum n k, walshWeightSum_mem_hypercubeWeightSpace n k⟩ = fun _ ↦ 1 := by
  have hsum : (⟨walshWeightSum n k, walshWeightSum_mem_hypercubeWeightSpace n k⟩ :
      hypercubeWeightSpace n k) =
      ∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}, hypercubeWeightBasis n k u := by
    apply Subtype.ext
    change walshWeightSum n k =
      ((∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        hypercubeWeightBasis n k u : hypercubeWeightSpace n k) : (Fin n → ZMod 2) → ℝ)
    rw [Submodule.coe_sum, walshWeightSum_def]; simp only [hypercubeWeightBasis_coe]
    exact Finset.sum_subtype
      (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ zmodHammingWeight u = k)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      hypercubeWalshVec
  rw [hsum, map_sum]; ext S
  simp only [Finset.sum_apply, hypercubeWeightSpaceEquivPowersetCard_basis, Pi.single_apply]
  rw [Finset.sum_eq_single ((zmodWeightSliceEquivPowersetCard n k).symm S)]
  · simp
  · intro u _ hne
    exact ite_eq_right fun hS ↦ hne ((zmodWeightSliceEquivPowersetCard n k).injective
      (hS.symm.trans ((zmodWeightSliceEquivPowersetCard n k).apply_symm_apply S).symm))
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- `x : hypercubeWeightSpace n k` maps into `powersetCardZeroSumSubspace n k` iff
`x.1 ∈ commonHypercubeWeightSpace n k`. -/
theorem hypercubeWeightSpaceEquivPowersetCard_mem_zeroSum_iff {n k : ℕ}
    (x : hypercubeWeightSpace n k) :
    hypercubeWeightSpaceEquivPowersetCard n k x ∈ powersetCardZeroSumSubspace n k ↔
      x.1 ∈ commonHypercubeWeightSpace n k := by
  rw [mem_powersetCardZeroSumSubspace_iff, mem_commonHypercubeWeightSpace_iff]
  simp only [x.2, true_and]
  have hsum_repr : (∑ S : {S : Finset (Fin n) // S.card = k},
      hypercubeWeightSpaceEquivPowersetCard n k x S) =
      ∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        (hypercubeWeightBasis n k).repr x u := by
    simp_rw [hypercubeWeightSpaceEquivPowersetCard_apply_aux]
    exact Equiv.sum_comp (zmodWeightSliceEquivPowersetCard n k).symm
      (fun u ↦ (hypercubeWeightBasis n k).repr x u)
  have hdot : dotProduct x.1 (walshWeightSum n k) =
      (∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        (hypercubeWeightBasis n k).repr x u) * (2 : ℝ) ^ n := by
    have hx_coe : x.1 = ∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        (hypercubeWeightBasis n k).repr x u • hypercubeWalshVec u.1 := by
      have h1 := congrArg Subtype.val ((hypercubeWeightBasis n k).sum_repr x).symm
      rw [Submodule.coe_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun u _ ↦ by
        rw [Submodule.coe_smul_of_tower, hypercubeWeightBasis_coe])
    rw [hx_coe, sum_dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_dotProduct, walshWeightSum_def, dotProduct_sum]
    simp only [dotProduct_hypercubeWalshVec, smul_eq_mul]
    have hu : u.1 ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ zmodHammingWeight w = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
    rw [Finset.sum_ite_eq (Finset.univ.filter fun w : Fin n → ZMod 2 ↦ zmodHammingWeight w = k),
      ite_eq_left hu]
  rw [hsum_repr, hdot]
  exact ⟨fun h0 ↦ by rw [h0, zero_mul], fun h0 ↦ (mul_eq_zero.mp h0).resolve_right (by positivity)⟩

/-- **$S_n$-equivariant linear isomorphism** identifying `commonHypercubeWeightSpace n k`
($\hat{\hat{V}}_{n-2k}$) with `powersetCardZeroSumSubspace n k`. -/
noncomputable def commonWeightSpaceEquivPowersetCardZeroSum (n k : ℕ) :
    commonHypercubeWeightSpace n k ≃ₗ[ℝ] powersetCardZeroSumSubspace n k :=
  let inc := Submodule.inclusion (commonHypercubeWeightSpace_le_hypercubeWeightSpace n k)
  LinearEquiv.ofBijective
    (((hypercubeWeightSpaceEquivPowersetCard n k).toLinearMap.comp inc).codRestrict
      (powersetCardZeroSumSubspace n k) fun x ↦
        (hypercubeWeightSpaceEquivPowersetCard_mem_zeroSum_iff (inc x)).mpr x.2)
    ⟨fun x y hxy ↦ Submodule.inclusion_injective
        (commonHypercubeWeightSpace_le_hypercubeWeightSpace n k)
        ((hypercubeWeightSpaceEquivPowersetCard n k).injective (congrArg Subtype.val hxy)),
      fun h ↦ by
        let u := (hypercubeWeightSpaceEquivPowersetCard n k).symm h.1
        have hm := (hypercubeWeightSpaceEquivPowersetCard_mem_zeroSum_iff u).mp
        rw [LinearEquiv.apply_symm_apply] at hm
        exact ⟨⟨u.1, hm h.2⟩,
          Subtype.ext ((hypercubeWeightSpaceEquivPowersetCard n k).apply_symm_apply h.1)⟩⟩

theorem commonWeightSpaceEquivPowersetCardZeroSum_def (n k : ℕ)
    (x : commonHypercubeWeightSpace n k) :
    (commonWeightSpaceEquivPowersetCardZeroSum n k x : {S : Finset (Fin n) // S.card = k} → ℝ) =
      hypercubeWeightSpaceEquivPowersetCard n k
        ⟨x.1, commonHypercubeWeightSpace_le_hypercubeWeightSpace n k x.2⟩ := rfl

@[simp, grind =] theorem commonWeightSpaceEquivPowersetCardZeroSum_apply_coe (n k : ℕ)
    (x : commonHypercubeWeightSpace n k) :
    (commonWeightSpaceEquivPowersetCardZeroSum n k x : {S : Finset (Fin n) // S.card = k} → ℝ) =
      hypercubeWeightSpaceEquivPowersetCard n k
        ⟨x.1, commonHypercubeWeightSpace_le_hypercubeWeightSpace n k x.2⟩ := rfl

/-- **$S_n$-equivariance of `commonWeightSpaceEquivPowersetCardZeroSum`.** -/
theorem commonWeightSpaceEquivPowersetCardZeroSum_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : commonHypercubeWeightSpace n k) :
    commonWeightSpaceEquivPowersetCardZeroSum n k (permCommonHypercubeWeightSpaceLin σ x) =
      permPowersetCardZeroSumLin σ (commonWeightSpaceEquivPowersetCardZeroSum n k x) := by
  apply Subtype.ext
  rw [commonWeightSpaceEquivPowersetCardZeroSum_apply_coe, permPowersetCardZeroSumLin_apply_coe,
    commonWeightSpaceEquivPowersetCardZeroSum_apply_coe]
  exact hypercubeWeightSpaceEquivPowersetCard_perm σ
    ⟨x.1, commonHypercubeWeightSpace_le_hypercubeWeightSpace n k x.2⟩

end CommonEigenspaceRepresentation

end Papers.arxiv_2608_27887
