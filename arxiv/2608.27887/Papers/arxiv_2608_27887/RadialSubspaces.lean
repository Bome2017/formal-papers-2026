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

public import Papers.arxiv_2608_27887.CommonEigenspaces

/-!
# Radial Subspaces, Orthogonal Decompositions, and Kac Matrix Realizations

This module formalizes the second half of Section 3 (`\label{sec:common-eigensapces}`, lines
440–560) of Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *Note on adjacency spectra for
twice punctured hypercubes* (`arXiv:2608.27887v1`):

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- `walshWeightSum`, `finrank_commonHypercubeWeightSpace`, `finrank_puncturedCommonWeightSpace`,
  `finrank_twicePuncturedCommonWeightSpace`, `mem_span_walshWeightSum_of_perm_fixed`.
- `radialWalshSpace`, `radialWalshBasis`, `puncturedRadialSpace`, `twicePuncturedRadialSpace`,
  `puncturedRadialSubspace`, `twicePuncturedRadialSubspace`, `weightIndicatorVec`,
  `radialIndicatorBasis`, `puncturedIndicatorBasis`, `twicePuncturedIndicatorBasis`.
- `top_eq_iSup_common_sup_radial`, `top_puncturedCubeSpace_eq_iSup_common_sup_radial`,
  `top_twicePuncturedCubeSpace_eq_iSup_common_sup_radial`.
- `radialAdjEnd`, `puncturedRadialAdjEnd`, `twicePuncturedRadialAdjEnd`,
  `toMatrix_radialAdjEnd_radialIndicatorBasis`,
  `toMatrix_puncturedRadialAdjEnd_puncturedIndicatorBasis`,
  `toMatrix_twicePuncturedRadialAdjEnd_twicePuncturedIndicatorBasis`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 3 (`\label{sec:common-eigensapces}`, lines 440–560).

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2608_27887
open Finset Function SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Walsh Weight Sums, Common Eigenspace Dimensions, and Radial Indicator Bases -/

section RadialSpacesAndBases

/-- The weight-$k$ Walsh sum vector $f_k = \sum_{\omega(u) = k} E_u \in V_{n-2k}$. -/
noncomputable def walshWeightSum (n k : ℕ) : (Fin n → ZMod 2) → ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u ↦ zmodHammingWeight u = k), hypercubeWalshVec u

theorem walshWeightSum_def (n k : ℕ) :
    walshWeightSum n k =
      ∑ u ∈ Finset.univ.filter (fun u ↦ zmodHammingWeight u = k), hypercubeWalshVec u := rfl

/-- Membership $f_k \in V_{n-2k}$. -/
theorem walshWeightSum_mem_hypercubeWeightSpace (n k : ℕ) :
    walshWeightSum n k ∈ hypercubeWeightSpace n k :=
  Submodule.sum_mem _ fun _ hu ↦
    hypercubeWalshVec_mem_hypercubeWeightSpace (Finset.mem_filter.mp hu).2

/-- `walshWeightSum n k` is fixed by every coordinate permutation `permZModCubeLin σ`. -/
@[simp]
theorem permZModCubeLin_walshWeightSum {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    permZModCubeLin σ (walshWeightSum n k) = walshWeightSum n k := by
  rw [walshWeightSum_def, map_sum]; simp_rw [permZModCubeLin_hypercubeWalshVec]
  refine Finset.sum_bij (fun u _ ↦ permZModCube σ u) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using congrArg (permZModCube σ⁻¹) h)
    (fun v hv ↦ ⟨permZModCube σ⁻¹ v, ?_, permZModCube_self_inv σ v⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter] at hu ⊢; exact ⟨Finset.mem_univ _, by simp [hu.2]⟩
  · rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, by simp [hv.2]⟩

@[simp, grind =]
theorem walshWeightSum_zeroZModVertex (n k : ℕ) :
    walshWeightSum n k (zeroZModVertex n) = (n.choose k : ℝ) := by
  rw [walshWeightSum_def, Finset.sum_apply]
  simp only [hypercubeWalshVec_zeroZModVertex, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← card_zmodWeightSlice, Fintype.card_subtype]

@[simp, grind =]
theorem walshWeightSum_allOnesZModVertex (n k : ℕ) :
    walshWeightSum n k (allOnesZModVertex n) = (-1 : ℝ) ^ k * (n.choose k : ℝ) := by
  rw [walshWeightSum_def, Finset.sum_apply]
  have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ zmodHammingWeight u = k),
      hypercubeWalshVec u (allOnesZModVertex n) = (-1 : ℝ) ^ k := fun u hu ↦ by
    rw [hypercubeWalshVec_allOnesZModVertex, (Finset.mem_filter.mp hu).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1; rw [← card_zmodWeightSlice, Fintype.card_subtype]

@[simp, grind =]
theorem dotProduct_walshWeightSum (n k l : ℕ) :
    dotProduct (walshWeightSum n k) (walshWeightSum n l) =
      if k = l then (2 : ℝ) ^ n * (n.choose k : ℝ) else 0 := by
  simp only [walshWeightSum_def, sum_dotProduct, dotProduct_sum, dotProduct_hypercubeWalshVec]
  by_cases hkl : k = l
  · subst hkl; rw [ite_eq_left rfl]
    have hinner : ∀ x ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ zmodHammingWeight u = k),
        (∑ y ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 ↦ zmodHammingWeight v = k),
          if y = x then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n := fun x hx ↦ by
      rw [Finset.sum_ite_eq', ite_eq_left hx]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; rw [← card_zmodWeightSlice, Fintype.card_subtype]
  · rw [ite_eq_right hkl]
    refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : u ≠ v := fun huv ↦ hkl ((Finset.mem_filter.mp hu).2.symm.trans
      (huv ▸ (Finset.mem_filter.mp hv).2))
    simp [hne]

/-- `walshWeightSum n k ≠ 0` if and only if $k \le n$. -/
theorem walshWeightSum_ne_zero_iff {n k : ℕ} : walshWeightSum n k ≠ 0 ↔ k ≤ n := by
  refine ⟨fun hne ↦ by_contra fun hgt ↦ hne ?_, fun hk h0 ↦ ?_⟩
  · have hnot : n < k := Nat.lt_of_not_le hgt
    rw [walshWeightSum_def, Finset.sum_eq_zero fun u hu ↦ ?_]
    exfalso; have huw := (Finset.mem_filter.mp hu).2; have hle := zmodHammingWeight_le u; omega
  · have hz := congrFun h0 (zeroZModVertex n)
    rw [walshWeightSum_zeroZModVertex, Pi.zero_apply] at hz
    have hpos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    linarith

/-- Linear independence of `{walshWeightSum n k}_{k : Fin (n + 1)}`. -/
theorem linearIndependent_walshWeightSum (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin (n + 1) ↦ walshWeightSum n k.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hdot : dotProduct (∑ j : Fin (n + 1), c j • walshWeightSum n j.val)
      (walshWeightSum n k.val) = 0 := by rw [hc, zero_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_walshWeightSum,
    Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (n.choose k.val : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)))
  exact (mul_eq_zero.mp hdot).resolve_right hpos.ne'

/-- Orthogonality of `commonHypercubeWeightSpace n k` and `walshWeightSum n l`. -/
theorem dotProduct_eq_zero_of_mem_commonHypercubeWeightSpace {n k l : ℕ}
    {g : (Fin n → ZMod 2) → ℝ} (hg : g ∈ commonHypercubeWeightSpace n k) :
    dotProduct g (walshWeightSum n l) = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, v, hu, hv, rfl⟩
    rw [sub_dotProduct, walshWeightSum_def, dotProduct_sum, dotProduct_sum]
    simp only [dotProduct_hypercubeWalshVec]
    by_cases hkl : k = l
    · subst hkl
      have hu' : u ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ zmodHammingWeight w = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have hv' : v ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ zmodHammingWeight w = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left hu', ite_eq_left hv', sub_self]
    · have h0 : ∀ a, zmodHammingWeight a = k →
          (∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ zmodHammingWeight w = l),
            if a = w then (2 : ℝ) ^ n else 0) = 0 := fun a ha ↦
        Finset.sum_eq_zero fun w hw ↦ ite_eq_right fun haw ↦ by
          subst haw; exact hkl (ha.symm.trans (Finset.mem_filter.mp hw).2)
      rw [h0 u hu, h0 v hv, sub_self]
  | zero => rw [zero_dotProduct]
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

private lemma hypercubeWeightSpace_eq_sum_walsh {n k : ℕ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : g ∈ hypercubeWeightSpace n k) :
    g = ∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
      (hypercubeWeightBasis n k).repr ⟨g, hg⟩ u • hypercubeWalshVec u.1 := by
  have h1 := congrArg Subtype.val (((hypercubeWeightBasis n k).sum_repr ⟨g, hg⟩).symm)
  rw [Submodule.coe_sum] at h1
  refine h1.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [Submodule.coe_smul_of_tower, hypercubeWeightBasis_coe]

/-- Characterization of `commonHypercubeWeightSpace n k` inside `hypercubeWeightSpace n k` via
orthogonality to `walshWeightSum n k`. -/
theorem mem_commonHypercubeWeightSpace_iff {n k : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ commonHypercubeWeightSpace n k ↔
      g ∈ hypercubeWeightSpace n k ∧ dotProduct g (walshWeightSum n k) = 0 := by
  refine ⟨fun hg ↦ ⟨commonHypercubeWeightSpace_le_hypercubeWeightSpace n k hg,
      dotProduct_eq_zero_of_mem_commonHypercubeWeightSpace hg⟩, fun ⟨hg, hdot⟩ ↦ ?_⟩
  let b := hypercubeWeightBasis n k
  have hcoe := hypercubeWeightSpace_eq_sum_walsh hg
  have hcsum : (∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
      b.repr ⟨g, hg⟩ u) = 0 := by
    have hdot' := hdot
    rw [hcoe, sum_dotProduct] at hdot'
    have hterm : ∀ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        dotProduct (b.repr ⟨g, hg⟩ u • hypercubeWalshVec u.1) (walshWeightSum n k) =
          b.repr ⟨g, hg⟩ u * (2 : ℝ) ^ n := fun u ↦ by
      rw [smul_dotProduct, walshWeightSum_def, dotProduct_sum]
      simp only [dotProduct_hypercubeWalshVec, smul_eq_mul]
      have hu : u.1 ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ zmodHammingWeight w = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
      rw [Finset.sum_ite_eq, ite_eq_left hu]
    have hdot'' : (∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        b.repr ⟨g, hg⟩ u) * (2 : ℝ) ^ n = 0 := by
      rw [Finset.sum_mul]; rw [← hdot']; refine Finset.sum_congr rfl fun u _ ↦ (hterm u).symm
    exact (mul_eq_zero.mp hdot'').resolve_right (by positivity)
  by_cases hne : Nonempty {u : Fin n → ZMod 2 // zmodHammingWeight u = k}
  · obtain ⟨u₀⟩ := hne
    have hdiff : g = ∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        b.repr ⟨g, hg⟩ u • (hypercubeWalshVec u.1 - hypercubeWalshVec u₀.1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcsum, zero_smul, sub_zero]
      exact hcoe
    rw [hdiff]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _
      (hypercubeWalshVec_sub_mem_commonHypercubeWeightSpace u.2 u₀.2)
  · rw [not_nonempty_iff] at hne
    rw [hcoe, Finset.univ_eq_empty, Finset.sum_empty]; exact Submodule.zero_mem _

/-- Disjointness of `commonHypercubeWeightSpace n k` and `Submodule.span ℝ {walshWeightSum n k}`.
-/
theorem disjoint_commonHypercubeWeightSpace_span_walshWeightSum (n k : ℕ) :
    Disjoint (commonHypercubeWeightSpace n k) (Submodule.span ℝ {walshWeightSum n k}) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro g ⟨hg1, hg2⟩
  rcases Submodule.mem_span_singleton.mp hg2 with ⟨r, rfl⟩
  have h0 : dotProduct (r • walshWeightSum n k) (walshWeightSum n k) = 0 :=
    dotProduct_eq_zero_of_mem_commonHypercubeWeightSpace hg1
  rw [smul_dotProduct, smul_eq_mul, dotProduct_walshWeightSum, ite_eq_left rfl] at h0
  rcases mul_eq_zero.mp h0 with rfl | h0'
  · simp
  · by_cases hk : k ≤ n
    · exact absurd h0' (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hk))).ne'
    · have hlt : n < k := Nat.lt_of_not_le hk
      have hw : walshWeightSum n k = 0 := by
        by_contra hne'; exact hlt.not_ge (walshWeightSum_ne_zero_iff.mp hne')
      simp [hw]

/-- Orthogonal direct-sum decomposition
$V_{n-2k} = \hat{\hat{V}}_{n-2k} \oplus \mathrm{span}_{\mathbb{R}}\{f_k\}$ for $k \le n$. -/
theorem hypercubeWeightSpace_eq_sup_span_walshWeightSum {n k : ℕ} (hk : k ≤ n) :
    hypercubeWeightSpace n k =
      commonHypercubeWeightSpace n k ⊔ Submodule.span ℝ {walshWeightSum n k} := by
  refine le_antisymm ?_ (sup_le (commonHypercubeWeightSpace_le_hypercubeWeightSpace n k)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (walshWeightSum_mem_hypercubeWeightSpace n k))))
  intro g hg
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (n.choose k : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hk))
  let c : ℝ := dotProduct g (walshWeightSum n k) / ((2 : ℝ) ^ n * (n.choose k : ℝ))
  have hrem : g - c • walshWeightSum n k ∈ commonHypercubeWeightSpace n k := by
    rw [mem_commonHypercubeWeightSpace_iff]
    refine ⟨Submodule.sub_mem _ hg (Submodule.smul_mem _ c
      (walshWeightSum_mem_hypercubeWeightSpace n k)), ?_⟩
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_walshWeightSum, ite_eq_left rfl,
      div_mul_cancel₀ _ hpos.ne', sub_self]
  rw [← sub_add_cancel g (c • walshWeightSum n k)]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hrem)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))

/-- Dimension formula $\dim_{\mathbb{R}} \hat{\hat{V}}_{n-2k} = \binom{n}{k} - 1$ for $k \le n$.
-/
@[simp]
theorem finrank_commonHypercubeWeightSpace {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (commonHypercubeWeightSpace n k) = n.choose k - 1 := by
  have hsup := hypercubeWeightSpace_eq_sup_span_walshWeightSum hk
  have hdisj := disjoint_commonHypercubeWeightSpace_span_walshWeightSum n k
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (commonHypercubeWeightSpace n k)
    (Submodule.span ℝ {walshWeightSum n k})
  rw [← hsup, finrank_hypercubeWeightSpace, hdisj.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (walshWeightSum_ne_zero_iff.mpr hk)] at hsum
  omega

@[simp]
theorem finrank_puncturedCommonWeightSpace {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (puncturedCommonWeightSpace n k) = n.choose k - 1 := by
  rw [(puncturedCommonWeightSpaceEquiv n k).finrank_eq, finrank_commonHypercubeWeightSpace hk]

@[simp]
theorem finrank_twicePuncturedCommonWeightSpace {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (twicePuncturedCommonWeightSpace n k) = n.choose k - 1 := by
  rw [(twicePuncturedCommonWeightSpaceEquiv n k).finrank_eq,
    finrank_commonHypercubeWeightSpace hk]

/-- Any $S_n$-fixed vector in `hypercubeWeightSpace n k` lies in
`Submodule.span ℝ {walshWeightSum n k}`. -/
theorem mem_span_walshWeightSum_of_perm_fixed {n k : ℕ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : g ∈ hypercubeWeightSpace n k)
    (hfix : ∀ σ : Equiv.Perm (Fin n), permZModCubeLin σ g = g) :
    g ∈ Submodule.span ℝ {walshWeightSum n k} := by
  let b := hypercubeWeightBasis n k
  have hcoe := hypercubeWeightSpace_eq_sum_walsh hg
  by_cases hne : Nonempty {u : Fin n → ZMod 2 // zmodHammingWeight u = k}
  · obtain ⟨u₀⟩ := hne
    let c : ℝ := b.repr ⟨g, hg⟩ u₀
    have hconst : ∀ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        b.repr ⟨g, hg⟩ u = c := by
      intro u
      obtain ⟨σ, hσ⟩ := exists_permZModCube_eq_iff_zmodHammingWeight_eq.mpr (u₀.2.trans u.2.symm)
      have hperm : permZModWeightSlice σ u₀ = u := Subtype.ext hσ
      have heq1 : permHypercubeWeightSpaceLin σ ⟨g, hg⟩ = ⟨g, hg⟩ := Subtype.ext (hfix σ)
      have hrepr : (permHypercubeWeightSpaceLin σ ⟨g, hg⟩) =
          ∑ w : {w : Fin n → ZMod 2 // zmodHammingWeight w = k},
            b.repr ⟨g, hg⟩ w • b (permZModWeightSlice σ w) := by
        conv_lhs => rw [← b.sum_repr ⟨g, hg⟩]
        simp only [map_sum, map_smul, permHypercubeWeightSpaceLin_basis, b]
      have hcoeff := congrArg (fun x : hypercubeWeightSpace n k ↦ b.repr x u) heq1
      rw [hrepr, map_sum] at hcoeff
      have huniq : ∑ w : {w : Fin n → ZMod 2 // zmodHammingWeight w = k},
          b.repr ⟨g, hg⟩ w * (if u = permZModWeightSlice σ w then 1 else 0) =
          b.repr ⟨g, hg⟩ u₀ := by
        rw [Finset.sum_eq_single u₀]
        · simp [hperm]
        · intro w _ hne'
          rw [ite_eq_right fun heq ↦ hne' ((permZModWeightSlice (k := k) σ).injective
            (heq.symm.trans hperm.symm)), mul_zero]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      have hcoeff' : (∑ x : {w : Fin n → ZMod 2 // zmodHammingWeight w = k},
          (b.repr ⟨g, hg⟩ x • b.repr (b (permZModWeightSlice σ x))) u) = b.repr ⟨g, hg⟩ u := by
        have hcoe_sum : (∑ x : {w : Fin n → ZMod 2 // zmodHammingWeight w = k},
            b.repr (b.repr ⟨g, hg⟩ x • b (permZModWeightSlice σ x))) u =
            ∑ x : {w : Fin n → ZMod 2 // zmodHammingWeight w = k},
              (b.repr ⟨g, hg⟩ x • b.repr (b (permZModWeightSlice σ x))) u := by
          have h1 : ∀ s : Finset {w : Fin n → ZMod 2 // zmodHammingWeight w = k},
              (∑ x ∈ s, b.repr (b.repr ⟨g, hg⟩ x • b (permZModWeightSlice σ x))) u =
              ∑ x ∈ s, (b.repr ⟨g, hg⟩ x • b.repr (b (permZModWeightSlice σ x))) u := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih, map_smul]
          exact h1 Finset.univ
        exact hcoe_sum.symm.trans hcoeff
      have hlhs : (∑ x : {w : Fin n → ZMod 2 // zmodHammingWeight w = k},
          (b.repr ⟨g, hg⟩ x • b.repr (b (permZModWeightSlice σ x))) u) =
          b.repr ⟨g, hg⟩ u₀ := by
        rw [← huniq]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases h : (permZModWeightSlice σ) w = u
        · simp [h]
        · simp [h, Ne.symm h]
      exact (hlhs.symm.trans hcoeff').symm
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [hcoe, walshWeightSum_def, Finset.smul_sum]
    have hsum_eq : ∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        b.repr ⟨g, hg⟩ u • hypercubeWalshVec u.1 =
        ∑ u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k},
        c • hypercubeWalshVec u.1 := Finset.sum_congr rfl fun u _ ↦ by rw [hconst u]
    rw [hsum_eq]
    exact Finset.sum_subtype (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ zmodHammingWeight u = k)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun u ↦ c • hypercubeWalshVec u)
  · rw [not_nonempty_iff] at hne
    rw [hcoe, Finset.univ_eq_empty, Finset.sum_empty]; exact Submodule.zero_mem _

/-- The radial Walsh subspace $U = \mathrm{span}_{\mathbb{R}}\{f_0, \dots, f_n\} \le V$. -/
noncomputable def radialWalshSpace (n : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ walshWeightSum n k.val)

theorem radialWalshSpace_def (n : ℕ) :
    radialWalshSpace n =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ walshWeightSum n k.val) := rfl

/-- Ordered basis $\{f_k\}_{k : \mathrm{Fin}(n+1)}$ of `radialWalshSpace n`. -/
noncomputable def radialWalshBasis (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (radialWalshSpace n) :=
  Module.Basis.span (linearIndependent_walshWeightSum n)

@[simp, grind =]
theorem radialWalshBasis_apply_coe (n : ℕ) (k : Fin (n + 1)) :
    (radialWalshBasis n k : (Fin n → ZMod 2) → ℝ) = walshWeightSum n k.val :=
  congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_walshWeightSum n) k)

@[simp]
theorem finrank_radialWalshSpace (n : ℕ) :
    Module.finrank ℝ (radialWalshSpace n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (radialWalshBasis n), Fintype.card_fin]

/-- The once-punctured radial subspace $\hat{U} = U \cap \hat{V} \le V$. -/
noncomputable def puncturedRadialSpace (n : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
  radialWalshSpace n ⊓ puncturedCubeSpace n

theorem puncturedRadialSpace_def (n : ℕ) :
    puncturedRadialSpace n = radialWalshSpace n ⊓ puncturedCubeSpace n := rfl

/-- The twice-punctured radial subspace $\hat{\hat{U}} = U \cap \hat{\hat{V}} \le V$. -/
noncomputable def twicePuncturedRadialSpace (n : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
  radialWalshSpace n ⊓ twicePuncturedCubeSpace n

theorem twicePuncturedRadialSpace_def (n : ℕ) :
    twicePuncturedRadialSpace n = radialWalshSpace n ⊓ twicePuncturedCubeSpace n := rfl

/-- Embedded radial subspace inside `puncturedCubeSpace n` ($\hat{V}$). -/
noncomputable def puncturedRadialSubspace (n : ℕ) : Submodule ℝ (puncturedCubeSpace n) :=
  (radialWalshSpace n).comap (puncturedCubeSpace n).subtype

theorem puncturedRadialSubspace_def (n : ℕ) :
    puncturedRadialSubspace n = (radialWalshSpace n).comap (puncturedCubeSpace n).subtype := rfl

@[simp, grind =]
theorem mem_puncturedRadialSubspace_iff {n : ℕ} {g : puncturedCubeSpace n} :
    g ∈ puncturedRadialSubspace n ↔ g.1 ∈ radialWalshSpace n := Iff.rfl

/-- Embedded radial subspace inside `twicePuncturedCubeSpace n` ($\hat{\hat{V}}$). -/
noncomputable def twicePuncturedRadialSubspace (n : ℕ) :
    Submodule ℝ (twicePuncturedCubeSpace n) :=
  (radialWalshSpace n).comap (twicePuncturedCubeSpace n).subtype

theorem twicePuncturedRadialSubspace_def (n : ℕ) :
    twicePuncturedRadialSubspace n =
      (radialWalshSpace n).comap (twicePuncturedCubeSpace n).subtype := rfl

@[simp, grind =]
theorem mem_twicePuncturedRadialSubspace_iff {n : ℕ} {g : twicePuncturedCubeSpace n} :
    g ∈ twicePuncturedRadialSubspace n ↔ g.1 ∈ radialWalshSpace n := Iff.rfl

/-- Linear equivalence identifying `puncturedRadialSubspace n` with `puncturedRadialSpace n`. -/
noncomputable def puncturedRadialSubspaceEquiv (n : ℕ) :
    puncturedRadialSubspace n ≃ₗ[ℝ] puncturedRadialSpace n where
  toFun g := ⟨g.1.1, g.2, g.1.2⟩; invFun g := ⟨⟨g.1, g.2.2⟩, g.2.1⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Linear equivalence identifying `twicePuncturedRadialSubspace n` with
`twicePuncturedRadialSpace n`. -/
noncomputable def twicePuncturedRadialSubspaceEquiv (n : ℕ) :
    twicePuncturedRadialSubspace n ≃ₗ[ℝ] twicePuncturedRadialSpace n where
  toFun g := ⟨g.1.1, g.2, g.1.2⟩; invFun g := ⟨⟨g.1, g.2.2⟩, g.2.1⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Weight-$k$ indicator vector $e_k$ taking value $1$ on $\omega(v) = k$ and $0$ otherwise. -/
def weightIndicatorVec (n k : ℕ) : (Fin n → ZMod 2) → ℝ :=
  fun v ↦ if zmodHammingWeight v = k then 1 else 0

theorem weightIndicatorVec_def (n k : ℕ) :
    weightIndicatorVec n k = fun v ↦ if zmodHammingWeight v = k then 1 else 0 := rfl

@[simp, grind =]
theorem weightIndicatorVec_apply (n k : ℕ) (v : Fin n → ZMod 2) :
    weightIndicatorVec n k v = if zmodHammingWeight v = k then 1 else 0 := rfl

/-- Evaluation of `weightIndicatorVec n k` at `zeroZModVertex n`. -/
@[grind =]
theorem weightIndicatorVec_zeroZModVertex (n k : ℕ) :
    weightIndicatorVec n k (zeroZModVertex n) = if k = 0 then 1 else 0 := by simp [eq_comm]

/-- Evaluation of `weightIndicatorVec n k` at `allOnesZModVertex n`. -/
@[grind =]
theorem weightIndicatorVec_allOnesZModVertex (n k : ℕ) :
    weightIndicatorVec n k (allOnesZModVertex n) = if k = n then 1 else 0 := by simp [eq_comm]

@[simp]
theorem permZModCubeLin_weightIndicatorVec {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    permZModCubeLin σ (weightIndicatorVec n k) = weightIndicatorVec n k := by ext v; simp

/-- `weightIndicatorVec n (k + 1)` lies in `puncturedCubeSpace n` ($\hat{V}$). -/
theorem weightIndicatorVec_succ_mem_puncturedCubeSpace (n k : ℕ) :
    weightIndicatorVec n (k + 1) ∈ puncturedCubeSpace n := by simp [mem_puncturedCubeSpace_iff]

/-- For $1 \le k \le n - 1$, `weightIndicatorVec n k` lies in `twicePuncturedCubeSpace n`. -/
theorem weightIndicatorVec_mem_twicePuncturedCubeSpace {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    weightIndicatorVec n k ∈ twicePuncturedCubeSpace n := by
  rw [mem_twicePuncturedCubeSpace_iff, weightIndicatorVec_zeroZModVertex,
    weightIndicatorVec_allOnesZModVertex]
  exact ⟨ite_eq_right (by omega), ite_eq_right (by omega)⟩

@[simp, grind =]
theorem dotProduct_weightIndicatorVec (n k l : ℕ) :
    dotProduct (weightIndicatorVec n k) (weightIndicatorVec n l) =
      if k = l then (n.choose k : ℝ) else 0 := by
  simp only [dotProduct, weightIndicatorVec_apply]
  by_cases hkl : k = l
  · subst hkl
    have hprod : ∀ v : Fin n → ZMod 2,
        (if zmodHammingWeight v = k then (1 : ℝ) else 0) *
          (if zmodHammingWeight v = k then 1 else 0) =
          if zmodHammingWeight v = k then 1 else 0 := fun v ↦ by
      by_cases hv : zmodHammingWeight v = k <;> simp [hv]
    simp_rw [hprod, ← Finset.sum_filter]
    simp [← card_zmodWeightSlice, Fintype.card_subtype]
  · rw [ite_eq_right hkl]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hk : zmodHammingWeight v = k
    · have hnl : zmodHammingWeight v ≠ l := hk ▸ hkl
      rw [ite_eq_left hk, ite_eq_right hnl, mul_zero]
    · rw [ite_eq_right hk, zero_mul]

/-- Linear independence of $\{e_k\}_{k : \mathrm{Fin}(n+1)}$. -/
theorem linearIndependent_weightIndicatorVec (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin (n + 1) ↦ weightIndicatorVec n k.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hdot : dotProduct (∑ j : Fin (n + 1), c j • weightIndicatorVec n j.val)
      (weightIndicatorVec n k.val) = 0 := by rw [hc, zero_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_weightIndicatorVec,
    Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt))).ne'

/-- Any vector $g \in \mathbb{R}^{\mathbb{Z}_2^n}$ whose coordinates depend only on $\omega(v)$
is a linear combination of $\{e_k\}_{k : \mathrm{Fin}(n+1)}$. -/
theorem eq_sum_weightIndicatorVec_of_radial {n : ℕ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : ∀ u v : Fin n → ZMod 2, zmodHammingWeight u = zmodHammingWeight v → g u = g v) :
    g = ∑ k : Fin (n + 1),
      g (fun i : Fin n ↦ if (i : ℕ) < k.val then 1 else 0) • weightIndicatorVec n k.val := by
  let rep : Fin (n + 1) → Fin n → ZMod 2 := fun k i ↦ if (i : ℕ) < k.val then 1 else 0
  have hwt : ∀ k : Fin (n + 1), zmodHammingWeight (rep k) = k.val := fun k ↦ by
    rw [zmodHammingWeight_eq_card_ones]
    have hflt : (Finset.univ.filter fun i : Fin n ↦ rep k i = 1) =
        Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k.val := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rep]
      split_ifs <;> simp_all
    rw [hflt]
    have hbij : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k.val) =
        Finset.univ.map ⟨Fin.castLE (Nat.le_of_lt_succ k.isLt), Fin.castLE_injective _⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  ext v; rw [Finset.sum_apply]
  let k : Fin (n + 1) := ⟨zmodHammingWeight v, Nat.lt_succ_of_le (zmodHammingWeight_le v)⟩
  rw [Finset.sum_eq_single k]
  · simp only [Pi.smul_apply, smul_eq_mul, weightIndicatorVec_apply, k, ↓reduceIte, mul_one]
    exact hg v (rep k) (hwt k).symm
  · intro j _ hj
    have hne : zmodHammingWeight v ≠ j.val := fun h ↦ hj (Fin.ext h).symm
    simp [weightIndicatorVec_apply, hne]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

/-- Every `walshWeightSum n k` ($f_k$) depends only on $\omega(v)$. -/
theorem walshWeightSum_eq_of_zmodHammingWeight_eq {n k : ℕ} {u v : Fin n → ZMod 2}
    (hw : zmodHammingWeight u = zmodHammingWeight v) :
    walshWeightSum n k u = walshWeightSum n k v := by
  obtain ⟨σ, hσ⟩ := exists_permZModCube_eq_iff_zmodHammingWeight_eq.mpr hw
  have hfix := congrFun (permZModCubeLin_walshWeightSum (n := n) (k := k) σ⁻¹) u
  simpa [permZModCubeLin_apply, hσ] using hfix.symm

/-- Every vector in `radialWalshSpace n` is $S_n$-fixed. -/
theorem permZModCubeLin_eq_self_of_mem_radialWalshSpace {n : ℕ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : g ∈ radialWalshSpace n) (σ : Equiv.Perm (Fin n)) : permZModCubeLin σ g = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨k, rfl⟩; exact permZModCubeLin_walshWeightSum σ
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]
  | smul r _ _ hx => rw [map_smul, hx]

/-- Every $S_n$-fixed vector in $\mathbb{R}^{\mathbb{Z}_2^n}$ has coordinates depending only on
$\omega(v)$. -/
theorem eq_of_zmodHammingWeight_eq_of_perm_fixed {n : ℕ} {g : (Fin n → ZMod 2) → ℝ}
    (hfix : ∀ σ : Equiv.Perm (Fin n), permZModCubeLin σ g = g) {u v : Fin n → ZMod 2}
    (hw : zmodHammingWeight u = zmodHammingWeight v) : g u = g v := by
  obtain ⟨σ, hσ⟩ := exists_permZModCube_eq_iff_zmodHammingWeight_eq.mpr hw
  have heq := congrFun (hfix σ⁻¹) u
  simpa [permZModCubeLin_apply, hσ] using heq.symm

/-- Weight-indicator basis realization for the ambient radial space $U$:
`radialWalshSpace n` equals $\mathrm{span}_{\mathbb{R}}\{e_0, \dots, e_n\}$. -/
theorem radialWalshSpace_eq_span_weightIndicatorVec (n : ℕ) :
    radialWalshSpace n =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ weightIndicatorVec n k.val) := by
  let W : Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
    Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ weightIndicatorVec n k.val)
  have hle : radialWalshSpace n ≤ W := by
    rw [radialWalshSpace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hsum : walshWeightSum n k.val = ∑ k_1 : Fin (n + 1),
        walshWeightSum n k.val (fun i : Fin n ↦ if (i : ℕ) < k_1.val then 1 else 0) •
          weightIndicatorVec n k_1.val :=
      eq_sum_weightIndicatorVec_of_radial
        (fun (_ _ : Fin n → ZMod 2) hw ↦ walshWeightSum_eq_of_zmodHammingWeight_eq (k := k.val) hw)
    change walshWeightSum n k.val ∈ W
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfinW : Module.finrank ℝ W = n + 1 := by
    let bW : Module.Basis (Fin (n + 1)) ℝ W :=
      Module.Basis.span (linearIndependent_weightIndicatorVec n)
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_radialWalshSpace, hfinW])

/-- Characterization of `radialWalshSpace n` by radial constancy. -/
theorem mem_radialWalshSpace_iff {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ radialWalshSpace n ↔
      ∀ u v : Fin n → ZMod 2, zmodHammingWeight u = zmodHammingWeight v → g u = g v := by
  refine ⟨fun hg u v hw ↦ eq_of_zmodHammingWeight_eq_of_perm_fixed
      (permZModCubeLin_eq_self_of_mem_radialWalshSpace hg) hw, fun hrad ↦ ?_⟩
  rw [radialWalshSpace_eq_span_weightIndicatorVec, eq_sum_weightIndicatorVec_of_radial hrad]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Characterization of `radialWalshSpace n` by $S_n$-invariance. -/
theorem mem_radialWalshSpace_iff_perm_fixed {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ radialWalshSpace n ↔ ∀ σ : Equiv.Perm (Fin n), permZModCubeLin σ g = g :=
  ⟨permZModCubeLin_eq_self_of_mem_radialWalshSpace, fun hfix ↦
    mem_radialWalshSpace_iff.mpr fun _ _ hw ↦ eq_of_zmodHammingWeight_eq_of_perm_fixed hfix hw⟩

/-- Ordered basis $(e_0, e_1, \dots, e_n)$ of `radialWalshSpace n` ($U$). -/
noncomputable def radialIndicatorBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (radialWalshSpace n) :=
  (Module.Basis.span (linearIndependent_weightIndicatorVec n)).map
    (LinearEquiv.ofEq _ _ (radialWalshSpace_eq_span_weightIndicatorVec n).symm)

@[simp, grind =]
theorem radialIndicatorBasis_apply_coe (n : ℕ) (k : Fin (n + 1)) :
    (radialIndicatorBasis n k : (Fin n → ZMod 2) → ℝ) = weightIndicatorVec n k.val := by
  simp [radialIndicatorBasis]

/-- Weight-indicator basis realization for the once-punctured radial space $\hat{U}$:
`puncturedRadialSpace n` equals $\mathrm{span}_{\mathbb{R}}\{e_1, \dots, e_n\}$. -/
theorem puncturedRadialSpace_eq_span_weightIndicatorVec (n : ℕ) :
    puncturedRadialSpace n =
      Submodule.span ℝ (Set.range fun k : Fin n ↦ weightIndicatorVec n (k.val + 1)) := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [puncturedRadialSpace_def, Submodule.mem_inf, mem_radialWalshSpace_iff,
      mem_puncturedCubeSpace_iff] at hg
    rw [eq_sum_weightIndicatorVec_of_radial hg.1]
    rcases n with _ | m
    · rw [Fin.sum_univ_one]
      have hz : g (fun i : Fin 0 ↦ if (i : ℕ) < (0 : Fin 1).val then 1 else 0) = 0 := by
        convert hg.2 using 2
      rw [hz, zero_smul]; exact Submodule.zero_mem _
    · rw [Fin.sum_univ_succ]
      have hz : g (fun i : Fin (m + 1) ↦ if (i : ℕ) < (0 : Fin (m + 2)).val then 1 else 0) = 0 := by
        convert hg.2 using 2; ext i; rw [zeroZModVertex_apply]; simp
      rw [hz, zero_smul, zero_add]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, weightIndicatorVec_succ_mem_puncturedCubeSpace n k.val⟩
    rw [radialWalshSpace_eq_span_weightIndicatorVec]
    exact Submodule.subset_span ⟨k.succ, rfl⟩

theorem mem_puncturedRadialSpace_iff {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ puncturedRadialSpace n ↔ g ∈ puncturedCubeSpace n ∧
      ∀ u v : Fin n → ZMod 2, zmodHammingWeight u = zmodHammingWeight v → g u = g v := by
  rw [puncturedRadialSpace_def, Submodule.mem_inf, mem_radialWalshSpace_iff, and_comm]

theorem mem_puncturedRadialSpace_iff_perm_fixed {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ puncturedRadialSpace n ↔
      g ∈ puncturedCubeSpace n ∧ ∀ σ : Equiv.Perm (Fin n), permZModCubeLin σ g = g := by
  rw [puncturedRadialSpace_def, Submodule.mem_inf, mem_radialWalshSpace_iff_perm_fixed, and_comm]

/-- Ordered basis $(e_1, \dots, e_n)$ of `puncturedRadialSubspace n` ($\hat{U} \le \hat{V}$). -/
noncomputable def puncturedIndicatorBasis (n : ℕ) :
    Module.Basis (Fin n) ℝ (puncturedRadialSubspace n) :=
  let f : Fin n → puncturedCubeSpace n := fun k ↦
    ⟨weightIndicatorVec n (k.val + 1), weightIndicatorVec_succ_mem_puncturedCubeSpace n k.val⟩
  have hli : LinearIndependent ℝ f := by
    refine LinearIndependent.of_comp (puncturedCubeSpace n).subtype ?_
    exact (linearIndependent_weightIndicatorVec n).comp Fin.succ (Fin.succ_injective n)
  have hspan : Submodule.span ℝ (Set.range f) = puncturedRadialSubspace n := by
    apply Submodule.map_injective_of_injective (puncturedCubeSpace n).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp]
    have hsub : Submodule.map (puncturedCubeSpace n).subtype (puncturedRadialSubspace n) =
        puncturedRadialSpace n := by
      ext x; simp [puncturedRadialSubspace_def, puncturedRadialSpace_def, and_comm]
    rw [hsub, puncturedRadialSpace_eq_span_weightIndicatorVec]; rfl
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

@[simp, grind =]
theorem puncturedIndicatorBasis_apply_coe (n : ℕ) (k : Fin n) :
    ((puncturedIndicatorBasis n k : puncturedCubeSpace n) : (Fin n → ZMod 2) → ℝ) =
      weightIndicatorVec n (k.val + 1) := by simp [puncturedIndicatorBasis]

@[simp]
theorem finrank_puncturedRadialSubspace (n : ℕ) :
    Module.finrank ℝ (puncturedRadialSubspace n) = n := by
  rw [Module.finrank_eq_card_basis (puncturedIndicatorBasis n), Fintype.card_fin]

/-- Weight-indicator basis realization for the twice-punctured radial space $\hat{\hat{U}}$:
for $1 \le n$, `twicePuncturedRadialSpace n` equals
$\mathrm{span}_{\mathbb{R}}\{e_1, \dots, e_{n-1}\}$. -/
theorem twicePuncturedRadialSpace_eq_span_weightIndicatorVec {n : ℕ} (hn : 1 ≤ n) :
    twicePuncturedRadialSpace n =
      Submodule.span ℝ (Set.range fun k : Fin (n - 1) ↦ weightIndicatorVec n (k.val + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [twicePuncturedRadialSpace_def, Submodule.mem_inf, mem_radialWalshSpace_iff,
      mem_twicePuncturedCubeSpace_iff] at hg
    rw [eq_sum_weightIndicatorVec_of_radial hg.1, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hz : g (fun i : Fin (m + 1) ↦ if (i : ℕ) < (0 : Fin (m + 2)).val then 1 else 0) = 0 := by
      convert hg.2.1 using 2; ext i; rw [zeroZModVertex_apply]; simp
    have ho : g (fun i : Fin (m + 1) ↦
        if (i : ℕ) < (Fin.last m).succ.val then 1 else 0) = 0 := by
      convert hg.2.2 using 2; ext i; have : (i : ℕ) < m + 1 := i.isLt
      rw [allOnesZModVertex_apply]; simp [this]
    rw [hz, zero_smul, zero_add, ho, zero_smul, add_zero]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, weightIndicatorVec_mem_twicePuncturedCubeSpace (by omega) (by omega)⟩
    rw [radialWalshSpace_eq_span_weightIndicatorVec]
    exact Submodule.subset_span ⟨⟨k.val + 1, by omega⟩, rfl⟩

theorem mem_twicePuncturedRadialSpace_iff {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ twicePuncturedRadialSpace n ↔ g ∈ twicePuncturedCubeSpace n ∧
      ∀ u v : Fin n → ZMod 2, zmodHammingWeight u = zmodHammingWeight v → g u = g v := by
  rw [twicePuncturedRadialSpace_def, Submodule.mem_inf, mem_radialWalshSpace_iff, and_comm]

theorem mem_twicePuncturedRadialSpace_iff_perm_fixed {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ twicePuncturedRadialSpace n ↔
      g ∈ twicePuncturedCubeSpace n ∧ ∀ σ : Equiv.Perm (Fin n), permZModCubeLin σ g = g := by
  rw [twicePuncturedRadialSpace_def, Submodule.mem_inf, mem_radialWalshSpace_iff_perm_fixed,
    and_comm]

/-- Ordered basis $(e_1, \dots, e_{n-1})$ of `twicePuncturedRadialSubspace n` for $1 \le n$. -/
noncomputable def twicePuncturedIndicatorBasis (n : ℕ) (hn : 1 ≤ n) :
    Module.Basis (Fin (n - 1)) ℝ (twicePuncturedRadialSubspace n) :=
  let f : Fin (n - 1) → twicePuncturedCubeSpace n := fun k ↦
    ⟨weightIndicatorVec n (k.val + 1),
      weightIndicatorVec_mem_twicePuncturedCubeSpace (by omega) (by omega)⟩
  have hli : LinearIndependent ℝ f := by
    refine LinearIndependent.of_comp (twicePuncturedCubeSpace n).subtype ?_
    exact (linearIndependent_weightIndicatorVec n).comp
      (fun k : Fin (n - 1) ↦ ⟨k.val + 1, by omega⟩) (fun a b h ↦ Fin.ext (by simp_all))
  have hspan : Submodule.span ℝ (Set.range f) = twicePuncturedRadialSubspace n := by
    apply Submodule.map_injective_of_injective (twicePuncturedCubeSpace n).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp]
    have hsub : Submodule.map (twicePuncturedCubeSpace n).subtype
        (twicePuncturedRadialSubspace n) = twicePuncturedRadialSpace n := by
      ext x; simp [twicePuncturedRadialSubspace_def, twicePuncturedRadialSpace_def, and_comm]
    rw [hsub, twicePuncturedRadialSpace_eq_span_weightIndicatorVec hn]; rfl
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

@[simp, grind =]
theorem twicePuncturedIndicatorBasis_apply_coe (n : ℕ) (hn : 1 ≤ n) (k : Fin (n - 1)) :
    ((twicePuncturedIndicatorBasis n hn k : twicePuncturedCubeSpace n) :
        (Fin n → ZMod 2) → ℝ) = weightIndicatorVec n (k.val + 1) := by
  simp [twicePuncturedIndicatorBasis]

@[simp]
theorem finrank_twicePuncturedRadialSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (twicePuncturedRadialSubspace n) = n - 1 := by
  rw [Module.finrank_eq_card_basis (twicePuncturedIndicatorBasis n hn), Fintype.card_fin]

end RadialSpacesAndBases

/-! ### 2. Full Orthogonal Decompositions of $V, \hat{V}, \hat{\hat{V}}$ -/

section OrthogonalDecompositions

/-- Mutual `dotProduct` orthogonality of `commonHypercubeWeightSpace n k` and
`radialWalshSpace n`. -/
theorem dotProduct_eq_zero_of_mem_common_of_mem_radial {n k : ℕ}
    {g r : (Fin n → ZMod 2) → ℝ} (hg : g ∈ commonHypercubeWeightSpace n k)
    (hr : r ∈ radialWalshSpace n) : dotProduct g r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩; exact dotProduct_eq_zero_of_mem_commonHypercubeWeightSpace hg
  | zero => rw [dotProduct_zero]
  | add _ _ _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c _ _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- Mutual `dotProduct` orthogonality between `commonHypercubeWeightSpace n k` and
`commonHypercubeWeightSpace n l` for $k \neq l$. -/
theorem dotProduct_eq_zero_of_mem_common_ne {n k l : ℕ} (hkl : k ≠ l)
    {f g : (Fin n → ZMod 2) → ℝ} (hf : f ∈ commonHypercubeWeightSpace n k)
    (hg : g ∈ commonHypercubeWeightSpace n l) : dotProduct f g = 0 := by
  have hfV : f ∈ hypercubeWeightSpace n k :=
    commonHypercubeWeightSpace_le_hypercubeWeightSpace n k hf
  have hgV : g ∈ hypercubeWeightSpace n l :=
    commonHypercubeWeightSpace_le_hypercubeWeightSpace n l hg
  have hbasis : ∀ x ∈ hypercubeWeightSpace n k, ∀ y ∈ hypercubeWeightSpace n l,
      dotProduct x y = 0 := by
    intro x hx y hy
    induction hx using Submodule.span_induction generalizing y with
    | mem x' hx' =>
      rcases hx' with ⟨u, hu, rfl⟩
      induction hy using Submodule.span_induction with
      | mem y' hy' =>
        rcases hy' with ⟨v, hv, rfl⟩
        rw [dotProduct_hypercubeWalshVec, ite_eq_right fun huv ↦ by
          subst huv; exact hkl (hu.symm.trans hv)]
      | zero => rw [dotProduct_zero]
      | add _ _ _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
      | smul c _ _ h1 => rw [dotProduct_smul, h1, smul_zero]
    | zero => rw [zero_dotProduct]
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1 _ hy, h2 _ hy, add_zero]
    | smul c _ _ h1 => rw [smul_dotProduct, h1 _ hy, smul_zero]
  exact hbasis f hfV g hgV

/-- Independence of `commonHypercubeWeightSpace n` across $k \in \mathbb{N}$. -/
theorem iSupIndep_commonHypercubeWeightSpace (n : ℕ) :
    iSupIndep (commonHypercubeWeightSpace n) := by
  have hle : commonHypercubeWeightSpace n ≤ fun k : ℕ ↦
      Module.End.eigenspace ((zmodHypercubeGraph n).adjMatrix ℝ).toLin'
        ((n : ℝ) - 2 * (k : ℝ)) := fun k ↦ by
    have hsub : commonHypercubeWeightSpace n k ≤ (zmodHypercubeGraph n).eigenspace
        ((n : ℝ) - 2 * (k : ℝ)) := by
      rw [eigenspace_zmodHypercubeGraph_eq]
      exact commonHypercubeWeightSpace_le_hypercubeWeightSpace n k
    intro x hx; rw [Module.End.mem_eigenspace_iff]; exact (mem_eigenspace_iff _ _ _).mp (hsub hx)
  have hinj : Function.Injective fun k : ℕ ↦ (n : ℝ) - 2 * (k : ℝ) := fun a b hab ↦ by
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  exact ((Module.End.eigenspaces_iSupIndep
    (((zmodHypercubeGraph n).adjMatrix ℝ).toLin')).comp hinj).mono hle

/-- Disjointness of `⨆ k, commonHypercubeWeightSpace n k` and `radialWalshSpace n`. -/
theorem disjoint_iSup_common_radial (n : ℕ) :
    Disjoint (⨆ k : ℕ, commonHypercubeWeightSpace n k) (radialWalshSpace n) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro g ⟨hg1, hg2⟩
  have hdot0 : dotProduct g g = 0 := by
    have hmem : ∀ h ∈ ⨆ k : ℕ, commonHypercubeWeightSpace n k, dotProduct h g = 0 := by
      intro h hh
      let K : Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
        { carrier := {x | dotProduct x g = 0}
          add_mem' ha hb := by
            simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_dotProduct, ha, hb, add_zero]
          zero_mem' := zero_dotProduct g
          smul_mem' r _ hx := by
            simp only [Set.mem_ofPred_eq] at hx ⊢; rw [smul_dotProduct, hx, smul_zero] }
      rw [Submodule.mem_iSup] at hh
      exact hh K (fun k x hx ↦ dotProduct_eq_zero_of_mem_common_of_mem_radial hx hg2)
    exact hmem g hg1
  ext v; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sq_nonneg (g w)).mp
    (by simpa [dotProduct, sq] using hdot0) v (Finset.mem_univ v))

/-- Full orthogonal direct-sum decomposition
$V = \left(\bigoplus_{1 \le k < n} \hat{\hat{V}}_{n-2k}\right) \oplus U$. -/
theorem top_eq_iSup_common_sup_radial (n : ℕ) :
    (⊤ : Submodule ℝ ((Fin n → ZMod 2) → ℝ)) =
      (⨆ k ∈ Finset.Ico 1 n, commonHypercubeWeightSpace n k) ⊔ radialWalshSpace n := by
  symm; rw [eq_top_iff]; intro f _
  let b := hypercubeWalshBasis n
  have hf : f = ∑ u : Fin n → ZMod 2, b.repr f u • hypercubeWalshVec u := by
    simpa [b, hypercubeWalshBasis_apply] using (b.sum_repr f).symm
  rw [hf]; refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ ?_
  let k := zmodHammingWeight u
  have hk : k ≤ n := zmodHammingWeight_le u
  have huV : hypercubeWalshVec u ∈ hypercubeWeightSpace n k :=
    hypercubeWalshVec_mem_hypercubeWeightSpace rfl
  rw [hypercubeWeightSpace_eq_sup_span_walshWeightSum hk] at huV
  rcases Submodule.mem_sup.mp huV with ⟨c, hc, r, hr, hcr⟩
  rw [← hcr]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · by_cases hk0 : k = 0
    · rw [hk0, commonHypercubeWeightSpace_zero, Submodule.mem_bot] at hc
      rw [hc]; exact Submodule.zero_mem _
    · by_cases hkn : k = n
      · rw [hkn, commonHypercubeWeightSpace_self, Submodule.mem_bot] at hc
        rw [hc]; exact Submodule.zero_mem _
      · have hmem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hmem hc)
  · exact Submodule.span_mono (by rintro _ rfl; exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) hr

/-- Independence of `puncturedCommonWeightSpace n` across $k \in \mathbb{N}$. -/
theorem iSupIndep_puncturedCommonWeightSpace (n : ℕ) :
    iSupIndep (puncturedCommonWeightSpace n) := by
  intro k; rw [disjoint_iff, Submodule.eq_bot_iff]; intro g ⟨hg1, hg2⟩; apply Subtype.ext
  have hg2' : g.1 ∈ ⨆ j : ℕ, ⨆ (_ : j ≠ k), commonHypercubeWeightSpace n j := by
    have hmap : Submodule.map (puncturedCubeSpace n).subtype
        (⨆ j : ℕ, ⨆ (_ : j ≠ k), puncturedCommonWeightSpace n j) ≤
        ⨆ j : ℕ, ⨆ (_ : j ≠ k), commonHypercubeWeightSpace n j := by
      rw [Submodule.map_iSup]; refine iSup_mono fun j ↦ ?_; rw [Submodule.map_iSup]
      exact iSup_mono fun _ _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hy
    exact hmap (Submodule.mem_map_of_mem hg2)
  exact (Submodule.eq_bot_iff _).mp (iSupIndep_commonHypercubeWeightSpace n k).eq_bot g.1
    ⟨hg1, hg2'⟩

/-- Independence of `twicePuncturedCommonWeightSpace n` across $k \in \mathbb{N}$. -/
theorem iSupIndep_twicePuncturedCommonWeightSpace (n : ℕ) :
    iSupIndep (twicePuncturedCommonWeightSpace n) := by
  intro k; rw [disjoint_iff, Submodule.eq_bot_iff]; intro g ⟨hg1, hg2⟩; apply Subtype.ext
  have hg2' : g.1 ∈ ⨆ j : ℕ, ⨆ (_ : j ≠ k), commonHypercubeWeightSpace n j := by
    have hmap : Submodule.map (twicePuncturedCubeSpace n).subtype
        (⨆ j : ℕ, ⨆ (_ : j ≠ k), twicePuncturedCommonWeightSpace n j) ≤
        ⨆ j : ℕ, ⨆ (_ : j ≠ k), commonHypercubeWeightSpace n j := by
      rw [Submodule.map_iSup]; refine iSup_mono fun j ↦ ?_; rw [Submodule.map_iSup]
      exact iSup_mono fun _ _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hy
    exact hmap (Submodule.mem_map_of_mem hg2)
  exact (Submodule.eq_bot_iff _).mp (iSupIndep_commonHypercubeWeightSpace n k).eq_bot g.1
    ⟨hg1, hg2'⟩

/-- Orthogonal direct-sum decomposition of $\hat{V}$:
$\hat{V} = \left(\bigoplus_{1 \le k < n} \hat{\hat{V}}_{n-2k}\right) \oplus \hat{U}$. -/
theorem top_puncturedCubeSpace_eq_iSup_common_sup_radial (n : ℕ) :
    (⊤ : Submodule ℝ (puncturedCubeSpace n)) =
      (⨆ k ∈ Finset.Ico 1 n, puncturedCommonWeightSpace n k) ⊔ puncturedRadialSubspace n := by
  symm; rw [eq_top_iff]; intro g _
  have hgtop : g.1 ∈ (⊤ : Submodule ℝ ((Fin n → ZMod 2) → ℝ)) := Submodule.mem_top
  rw [top_eq_iSup_common_sup_radial n] at hgtop
  rcases Submodule.mem_sup.mp hgtop with ⟨c, hc, r, hr, hcr⟩
  have hleV : (⨆ k ∈ Finset.Ico 1 n, commonHypercubeWeightSpace n k) ≤ puncturedCubeSpace n :=
    iSup₂_le fun k _ ↦ commonHypercubeWeightSpace_le_puncturedCubeSpace n k
  have hcV : c ∈ puncturedCubeSpace n := hleV hc
  have hrV : r ∈ puncturedCubeSpace n := by
    have heq : r = g.1 - c := eq_sub_of_add_eq' hcr
    rw [heq]; exact Submodule.sub_mem _ g.2 hcV
  have hcsub : (⟨c, hcV⟩ : puncturedCubeSpace n) ∈
      ⨆ k ∈ Finset.Ico 1 n, puncturedCommonWeightSpace n k := by
    have hmap : Submodule.map (puncturedCubeSpace n).subtype
        (⨆ k ∈ Finset.Ico 1 n, puncturedCommonWeightSpace n k) =
        ⨆ k ∈ Finset.Ico 1 n, commonHypercubeWeightSpace n k := by
      simp only [Submodule.map_iSup]; refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
      ext x
      simp only [Submodule.mem_map, Submodule.coe_subtype, mem_puncturedCommonWeightSpace_iff]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨⟨x, commonHypercubeWeightSpace_le_puncturedCubeSpace n k hx⟩, hx, rfl⟩⟩
    rw [← hmap] at hc; rcases hc with ⟨y, hy, hyc⟩
    have hy' : y = ⟨c, hcV⟩ := Subtype.ext hyc
    rwa [← hy']
  exact Submodule.mem_sup.mpr ⟨⟨c, hcV⟩, hcsub, ⟨r, hrV⟩, hr, Subtype.ext hcr⟩

/-- Disjointness of `⨆ k, puncturedCommonWeightSpace n k` and `puncturedRadialSubspace n`. -/
theorem disjoint_iSup_puncturedCommon_radial (n : ℕ) :
    Disjoint (⨆ k : ℕ, puncturedCommonWeightSpace n k) (puncturedRadialSubspace n) := by
  have hdisj := disjoint_iSup_common_radial n
  rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj ⊢
  intro g ⟨hg1, hg2⟩; apply Subtype.ext; apply hdisj g.1; refine ⟨?_, hg2⟩
  have hmap : Submodule.map (puncturedCubeSpace n).subtype
      (⨆ k : ℕ, puncturedCommonWeightSpace n k) ≤
      ⨆ k : ℕ, commonHypercubeWeightSpace n k := by
    rw [Submodule.map_iSup]
    exact iSup_mono fun k _ ⟨y, hy, hyx⟩ ↦ hyx ▸ (hy : y.1 ∈ commonHypercubeWeightSpace n k)
  exact hmap (Submodule.mem_map_of_mem hg1)

/-- Orthogonal direct-sum decomposition of $\hat{\hat{V}}$:
$\hat{\hat{V}} = \left(\bigoplus_{1 \le k < n} \hat{\hat{V}}_{n-2k}\right) \oplus
\hat{\hat{U}}$. -/
theorem top_twicePuncturedCubeSpace_eq_iSup_common_sup_radial (n : ℕ) :
    (⊤ : Submodule ℝ (twicePuncturedCubeSpace n)) =
      (⨆ k ∈ Finset.Ico 1 n, twicePuncturedCommonWeightSpace n k) ⊔
        twicePuncturedRadialSubspace n := by
  symm; rw [eq_top_iff]; intro g _
  have hgtop : g.1 ∈ (⊤ : Submodule ℝ ((Fin n → ZMod 2) → ℝ)) := Submodule.mem_top
  rw [top_eq_iSup_common_sup_radial n] at hgtop
  rcases Submodule.mem_sup.mp hgtop with ⟨c, hc, r, hr, hcr⟩
  have hleV : (⨆ k ∈ Finset.Ico 1 n, commonHypercubeWeightSpace n k) ≤
      twicePuncturedCubeSpace n :=
    iSup₂_le fun k _ ↦ commonHypercubeWeightSpace_le_twicePuncturedCubeSpace n k
  have hcV : c ∈ twicePuncturedCubeSpace n := hleV hc
  have hrV : r ∈ twicePuncturedCubeSpace n := by
    have heq : r = g.1 - c := eq_sub_of_add_eq' hcr
    rw [heq]; exact Submodule.sub_mem _ g.2 hcV
  have hcsub : (⟨c, hcV⟩ : twicePuncturedCubeSpace n) ∈
      ⨆ k ∈ Finset.Ico 1 n, twicePuncturedCommonWeightSpace n k := by
    have hmap : Submodule.map (twicePuncturedCubeSpace n).subtype
        (⨆ k ∈ Finset.Ico 1 n, twicePuncturedCommonWeightSpace n k) =
        ⨆ k ∈ Finset.Ico 1 n, commonHypercubeWeightSpace n k := by
      simp only [Submodule.map_iSup]; refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
      ext x
      simp only [Submodule.mem_map, Submodule.coe_subtype, mem_twicePuncturedCommonWeightSpace_iff]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨⟨x, commonHypercubeWeightSpace_le_twicePuncturedCubeSpace n k hx⟩, hx, rfl⟩⟩
    rw [← hmap] at hc; rcases hc with ⟨y, hy, hyc⟩
    have hy' : y = ⟨c, hcV⟩ := Subtype.ext hyc
    rwa [← hy']
  exact Submodule.mem_sup.mpr ⟨⟨c, hcV⟩, hcsub, ⟨r, hrV⟩, hr, Subtype.ext hcr⟩

/-- Disjointness of `⨆ k, twicePuncturedCommonWeightSpace n k` and
`twicePuncturedRadialSubspace n`. -/
theorem disjoint_iSup_twicePuncturedCommon_radial (n : ℕ) :
    Disjoint (⨆ k : ℕ, twicePuncturedCommonWeightSpace n k) (twicePuncturedRadialSubspace n) := by
  have hdisj := disjoint_iSup_common_radial n
  rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj ⊢
  intro g ⟨hg1, hg2⟩; apply Subtype.ext; apply hdisj g.1; refine ⟨?_, hg2⟩
  have hmap : Submodule.map (twicePuncturedCubeSpace n).subtype
      (⨆ k : ℕ, twicePuncturedCommonWeightSpace n k) ≤
      ⨆ k : ℕ, commonHypercubeWeightSpace n k := by
    rw [Submodule.map_iSup]
    exact iSup_mono fun k _ ⟨y, hy, hyx⟩ ↦ hyx ▸ (hy : y.1 ∈ commonHypercubeWeightSpace n k)
  exact hmap (Submodule.mem_map_of_mem hg1)

end OrthogonalDecompositions

end Papers.arxiv_2608_27887
