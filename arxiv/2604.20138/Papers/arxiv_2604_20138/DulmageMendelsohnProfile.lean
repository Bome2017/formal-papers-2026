module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ketan M. Patel, "Graph-theoretic
   determination of massless modes in latticized theory-space models", arXiv:2604.20138 (v2),
   https://arxiv.org/abs/2604.20138, DOI: https://doi.org/10.1007/JHEP10(2026)201. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20138.DulmageMendelsohn
public import Papers.arxiv_2604_20138.MasslessModeCount

/-!
# Wave-Function Profile and Localization of Massless Modes

This module formalizes the bipartite Dulmage–Mendelsohn block-matrix decomposition and wave-function
localization of massless modes in Section 4 (Eqs. `(10)`–`(17)`, `\label{A_DM}`–`\label{re_cond1}`)
of Ketan M. Patel, *Graph-theoretic determination of massless modes in latticized theory-space
models* (`arXiv:2604.20138v2`), under standard Lean axioms:

1. **Balanced bipartite DM cardinality relations** (`dm_balanced_matching_parts`,
   `dm_even_add_odd_card_eq`): proves `|𝒪_R| ≤ |ℰ_L|`, `|𝒪_L| ≤ |ℰ_R|`, `|𝒰_L| = |𝒰_R|`, and
   `|ℰ_L| + |𝒪_L| = |ℰ_R| + |𝒪_R|` (`p + q = p' + q'`).
2. **Block-zero structure of the mass matrix** (`dm_zero_blocks`, `\label{A_DM}`): proves that
   `A_{ℰℰ} = 0`, `A_{ℰ𝒰} = 0`, and `A_{𝒰ℰ} = 0` for every matrix supported on `G`.
3. **Deterministic, Zariski-generic, and symbolic zero-mode localization**
   (`masslessMode_support_subset_evenR`, `leftMasslessMode_support_subset_evenL`,
   `adjointMasslessMode_support_subset_evenL`, `exists_generic_couplings_masslessMode_support`,
   `symbolic_masslessMode_support`, `\label{ev_0}`–`\label{re_cond1}`): proves that whenever the
   `(𝒪_R → ℰ_L)` and `(𝒰_R → 𝒰_L)` matching minors are nonsingular (in particular on a nonempty
   Zariski-open locus of couplings and symbolically over `FractionRing (MvPolynomial (ι × ι) K)`),
   every right zero-mode `r ∈ ker A` has support contained in `ℰ_R` and every left/adjoint
   zero-mode in `ker Aᵀ` / `ker Aᴴ` has support contained in `ℰ_L`.

## Main declarations

- `dm_balanced_matching_parts`, `dm_even_add_odd_card_eq`: bipartite DM cardinality laws.
- `dm_zero_blocks`: vanishing of `A_{ℰℰ}`, `A_{ℰ𝒰}`, and `A_{𝒰ℰ}` (`\label{A_DM}`).
- `masslessMode_support_subset_evenR`, `leftMasslessMode_support_subset_evenL`,
  `adjointMasslessMode_support_subset_evenL`: deterministic zero-mode localization
  (`\label{ro_res1}`, `\label{ru_res1}`).
- `exists_generic_couplings_masslessMode_support`, `symbolic_masslessMode_support`:
  Zariski-generic and symbolic wave-function localization (`\label{ev_0}`–`\label{re_cond1}`).

## Source correspondence

Corresponds to `matching_v2.tex`, Section 4 (Eqs. `(10)`–`(17)`),
formalized under standard Lean axioms:
- `\label{A_DM}`: `dm_zero_blocks`.
- `\label{ro_res1}`, `\label{ru_res1}`: `masslessMode_support_subset_evenR`,
  `leftMasslessMode_support_subset_evenL`, `adjointMasslessMode_support_subset_evenL`.
- `\label{ev_0}`–`\label{re_cond1}`: `exists_generic_couplings_masslessMode_support`,
  `symbolic_masslessMode_support`.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset Matrix Module SimpleGraph


section BalancedDMAndWaveFunction

variable {ι K : Type*}

/-- **Bipartite Lemma 5 cardinality relations**: on a balanced bipartite graph `G` with maximum
matching `m`,
1. `m` injects `𝒪_R` into `ℰ_L` (so `|𝒪_R| ≤ |ℰ_L|`),
2. `m` injects `𝒪_L` into `ℰ_R` (so `|𝒪_L| ≤ |ℰ_R|`), and
3. `m` bijects `𝒰_L` onto `𝒰_R` (so `|𝒰_L| = |𝒰_R|`). -/
theorem dm_balanced_matching_parts [Fintype ι] {G : SimpleGraph (ι ⊕ ι)}
    (hG : IsBalancedBipartite G) {m : ι ⊕ ι → Option (ι ⊕ ι)}
    (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    (∀ j ∈ dmOddR (G := G) m, ∃ i ∈ dmEvenL (G := G) m, m (Sum.inr j) = some (Sum.inl i)) ∧
      (∀ i ∈ dmOddL (G := G) m, ∃ j ∈ dmEvenR (G := G) m, m (Sum.inl i) = some (Sum.inr j)) ∧
      (∀ i ∈ dmUnreachableL (G := G) m,
        ∃ j ∈ dmUnreachableR (G := G) m, m (Sum.inl i) = some (Sum.inr j)) ∧
      (∀ j ∈ dmUnreachableR (G := G) m,
        ∃ i ∈ dmUnreachableL (G := G) m, m (Sum.inr j) = some (Sum.inl i)) ∧
      (dmOddR (G := G) m).card ≤ (dmEvenL (G := G) m).card ∧
      (dmOddL (G := G) m).card ≤ (dmEvenR (G := G) m).card ∧
      (dmUnreachableL (G := G) m).card = (dmUnreachableR (G := G) m).card := by
  have hm_d := (isMatchOn_def G Finset.univ m |>.mp hm).1
  have hm_symm := (isMatchOn_def G Finset.univ m |>.mp hm).2
  have hbip : G.IsBipartite := hG.isBipartite
  obtain ⟨hO_match, hU_match⟩ := dm_matching_structure hbip hm hmax
  have h1 : ∀ j ∈ dmOddR (G := G) m, ∃ i ∈ dmEvenL (G := G) m,
      m (Sum.inr j) = some (Sum.inl i) := by
    intro j hj
    obtain ⟨e, heE, hmje⟩ := hO_match (Sum.inr j) (by simpa using hj)
    have hadj : G.Adj (Sum.inr j) e := (hm_d _ _ hmje).2.2
    cases e with
    | inr k => exact False.elim ((isBalancedBipartite_iff.mp hG).2 j k hadj)
    | inl i => exact ⟨i, by simpa using heE, hmje⟩
  have h2 : ∀ i ∈ dmOddL (G := G) m, ∃ j ∈ dmEvenR (G := G) m,
      m (Sum.inl i) = some (Sum.inr j) := by
    intro i hi
    obtain ⟨e, heE, hmie⟩ := hO_match (Sum.inl i) (by simpa using hi)
    have hadj : G.Adj (Sum.inl i) e := (hm_d _ _ hmie).2.2
    cases e with
    | inl k => exact False.elim ((isBalancedBipartite_iff.mp hG).1 i k hadj)
    | inr j => exact ⟨j, by simpa using heE, hmie⟩
  have h3 : ∀ i ∈ dmUnreachableL (G := G) m,
      ∃ j ∈ dmUnreachableR (G := G) m, m (Sum.inl i) = some (Sum.inr j) := by
    intro i hi
    obtain ⟨u', hu'U, hmiu'⟩ := hU_match (Sum.inl i) (by simpa using hi)
    have hadj : G.Adj (Sum.inl i) u' := (hm_d _ _ hmiu').2.2
    cases u' with
    | inl k => exact False.elim ((isBalancedBipartite_iff.mp hG).1 i k hadj)
    | inr j => exact ⟨j, by simpa using hu'U, hmiu'⟩
  have h4 : ∀ j ∈ dmUnreachableR (G := G) m,
      ∃ i ∈ dmUnreachableL (G := G) m, m (Sum.inr j) = some (Sum.inl i) := by
    intro j hj
    obtain ⟨u', hu'U, hmju'⟩ := hU_match (Sum.inr j) (by simpa using hj)
    have hadj : G.Adj (Sum.inr j) u' := (hm_d _ _ hmju').2.2
    cases u' with
    | inr k => exact False.elim ((isBalancedBipartite_iff.mp hG).2 j k hadj)
    | inl i => exact ⟨i, by simpa using hu'U, hmju'⟩
  have h5 : (dmOddR (G := G) m).card ≤ (dmEvenL (G := G) m).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ (m (Sum.inr j)).getD (Sum.inl j) |>.elim id id)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    · obtain ⟨i, hi, hmj⟩ := h1 j hj
      simpa [hmj] using hi
    · obtain ⟨i₁, _, h1'⟩ := h1 j₁ hj₁
      obtain ⟨i₂, _, h2'⟩ := h1 j₂ hj₂
      simp only [h1', h2', Option.getD_some, Sum.elim_inl, id_eq] at heq
      subst heq
      exact Sum.inr.inj (Option.some.inj ((hm_symm _ _ h1').symm.trans (hm_symm _ _ h2')))
  have h6 : (dmOddL (G := G) m).card ≤ (dmEvenR (G := G) m).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (m (Sum.inl i)).getD (Sum.inr i) |>.elim id id)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    · obtain ⟨j, hj, hmi⟩ := h2 i hi
      simpa [hmi] using hj
    · obtain ⟨j₁, _, h1'⟩ := h2 i₁ hi₁
      obtain ⟨j₂, _, h2'⟩ := h2 i₂ hi₂
      simp only [h1', h2', Option.getD_some, Sum.elim_inr, id_eq] at heq
      subst heq
      exact Sum.inl.inj (Option.some.inj ((hm_symm _ _ h1').symm.trans (hm_symm _ _ h2')))
  have h7 : (dmUnreachableL (G := G) m).card = (dmUnreachableR (G := G) m).card := by
    refine Finset.card_bij (fun i hi ↦ (h3 i hi).choose) (fun i hi ↦ (h3 i hi).choose_spec.1)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · have h1' := hm_symm _ _ (h3 i₁ hi₁).choose_spec.2
      have h2' := hm_symm _ _ (h3 i₂ hi₂).choose_spec.2
      rw [heq] at h1'
      exact Sum.inl.inj (Option.some.inj (h1'.symm.trans h2'))
    · obtain ⟨i, hi, hmji⟩ := h4 j hj
      have hmij : m (Sum.inl i) = some (Sum.inr j) := hm_symm _ _ hmji
      exact ⟨i, hi, Sum.inr.inj (Option.some.inj ((h3 i hi).choose_spec.2.symm.trans hmij))⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **DM block-zero equations** (`\label{A_DM}`): for any matrix `A` supported on a balanced
bipartite graph `G` with maximum matching `m`, the blocks `A_{ℰℰ}`, `A_{ℰ𝒰}`, and `A_{𝒰ℰ}`
vanish identically. -/
theorem dm_zero_blocks [Fintype ι] [Zero K] {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {m : ι ⊕ ι → Option (ι ⊕ ι)} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
    {A : Matrix ι ι K} (hsupp : IsSupportedOnBipartite G A) :
    (∀ i ∈ dmEvenL (G := G) m, ∀ j ∈ dmEvenR (G := G) m, A i j = 0) ∧
      (∀ i ∈ dmEvenL (G := G) m, ∀ j ∈ dmUnreachableR (G := G) m, A i j = 0) ∧
      (∀ i ∈ dmUnreachableL (G := G) m, ∀ j ∈ dmEvenR (G := G) m, A i j = 0) := by
  have hbip : G.IsBipartite := hG.isBipartite
  refine ⟨fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · by_contra hne
    exact dm_no_edge_even_even_or_unreachable hbip hm hmax
      (by simpa using hi) (Or.inl (by simpa using hj))
      ((isSupportedOnBipartite_iff.mp hsupp) i j hne)
  · by_contra hne
    exact dm_no_edge_even_even_or_unreachable hbip hm hmax
      (by simpa using hi) (Or.inr (by simpa using hj))
      ((isSupportedOnBipartite_iff.mp hsupp) i j hne)
  · by_contra hne
    exact dm_no_edge_even_even_or_unreachable hbip hm hmax
      (by simpa using hj) (Or.inr (by simpa using hi))
      ((isSupportedOnBipartite_iff.mp hsupp) i j hne).symm

private lemma det_submatrix_nonzero_ker_zero [Fintype ι] [Field K] {A : Matrix ι ι K}
    {k : ℕ} {f g : Fin k → ι} (hdet : (A.submatrix f g).det ≠ 0)
    {v : ι → K} (hv_supp : ∀ j, j ∉ Set.range g → v j = 0)
    (hv_row : ∀ a : Fin k, ∑ j : ι, A (f a) j * v j = 0) :
    ∀ t : Fin k, v (g t) = 0 := by
  classical
  have hmul : (A.submatrix f g).mulVec (fun t ↦ v (g t)) = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
    have hsub : (Finset.image g Finset.univ) ⊆ Finset.univ := Finset.subset_univ _
    have hsum : ∑ j : ι, A (f a) j * v j =
        ∑ t : Fin k, A (f a) (g t) * v (g t) := by
      have hg_inj : Function.Injective g := by
        intro t₁ t₂ heq
        by_contra hne
        have hzero : (A.submatrix f g).det = 0 := by
          apply Matrix.det_zero_of_column_eq hne
          intro i
          simp [Matrix.submatrix_apply, heq]
        exact hdet hzero
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_image (fun x _ y _ hxy ↦ hg_inj hxy)
      · intro j _ hj
        have hnot : j ∉ Set.range g := fun ⟨t, ht⟩ ↦
          hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
        simp [hv_supp j hnot]
    rw [← hsum, hv_row a]
  have hzero_vec : (fun t ↦ v (g t)) = 0 := by
    have h := congrArg (fun u ↦ ((A.submatrix f g)⁻¹).mulVec u) hmul
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using h
  exact fun t ↦ congrFun hzero_vec t

/-- **Deterministic wave-function localization for right massless modes**
(`\label{ro_res1}`, `\label{ru_res1}`): if `A` is supported on `G` and has nonsingular matching
minors along the `𝒪_R → ℰ_L` matching (`(A.submatrix fEO gOR).det ≠ 0`) and the `𝒰_R → 𝒰_L`
matching (`(A.submatrix fUL gUR).det ≠ 0`), then every right zero-mode `r ∈ masslessModeSpace A`
vanishes outside `ℰ_R` (`∀ j, r j ≠ 0 → j ∈ dmEvenR m`). -/
theorem masslessMode_support_subset_evenR [Fintype ι] [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {m : ι ⊕ ι → Option (ι ⊕ ι)} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
    {A : Matrix ι ι K} (hsupp : IsSupportedOnBipartite G A)
    {kO kU : ℕ} {fEO : Fin kO → ι} {gOR : Fin kO → ι}
    (hfEO : ∀ t, fEO t ∈ dmEvenL (G := G) m)
    (hgOR_bij : Set.range gOR = (dmOddR (G := G) m : Set ι))
    (hdetEO : (A.submatrix fEO gOR).det ≠ 0)
    {fUL : Fin kU → ι} {gUR : Fin kU → ι}
    (hfUL : ∀ t, fUL t ∈ dmUnreachableL (G := G) m)
    (hgUR_bij : Set.range gUR = (dmUnreachableR (G := G) m : Set ι))
    (hdetUL : (A.submatrix fUL gUR).det ≠ 0)
    {r : ι → K} (hr : r ∈ masslessModeSpace A) :
    ∀ j : ι, r j ≠ 0 → j ∈ dmEvenR (G := G) m := by
  classical
  have hr_mul : A.mulVec r = 0 := (mem_masslessModeSpace_iff).mp hr
  obtain ⟨hZ_EE, hZ_EU, hZ_UE⟩ := dm_zero_blocks hG hm hmax hsupp
  obtain ⟨hEO, hOU, hUE, hunion, _⟩ :=
    dm_partition_disjoint_and_indep hG.isBipartite hm hmax
  have hO_zero : ∀ j ∈ dmOddR (G := G) m, r j = 0 := by
    have hrow : ∀ a : Fin kO, ∑ j : ι, A (fEO a) j * r j = 0 := fun a ↦ by
      have ha := congrFun hr_mul (fEO a)
      simpa [Matrix.mulVec, dotProduct] using ha
    have hsum_OR : ∀ a : Fin kO,
        ∑ j : ι, A (fEO a) j * (if j ∈ dmOddR (G := G) m then r j else 0) = 0 := by
      intro a
      refine Eq.trans ?_ (hrow a)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjO
      · rfl
      · have hj_uni :
            Sum.inr j ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
          hunion ▸ Finset.mem_univ _
        simp only [Finset.mem_union] at hj_uni
        rcases hj_uni with (hjE | hjO') | hjU
        · rw [hZ_EE (fEO a) (hfEO a) j (by simpa using hjE), zero_mul, zero_mul]
        · exact False.elim (hjO (by simpa using hjO'))
        · rw [hZ_EU (fEO a) (hfEO a) j (by simpa using hjU), zero_mul, zero_mul]
    have hdet_vec := det_submatrix_nonzero_ker_zero hdetEO
      (v := fun j ↦ if j ∈ dmOddR (G := G) m then r j else 0)
      (fun j hj ↦ by simp [show j ∉ dmOddR (G := G) m from fun h ↦ hj (hgOR_bij ▸ h)])
      hsum_OR
    intro j hj
    have hj_rng : j ∈ Set.range gOR := hgOR_bij.symm ▸ hj
    obtain ⟨t, rfl⟩ := hj_rng
    have := hdet_vec t
    simpa [hj] using this
  have hU_zero : ∀ j ∈ dmUnreachableR (G := G) m, r j = 0 := by
    have hrow : ∀ a : Fin kU, ∑ j : ι, A (fUL a) j * r j = 0 := fun a ↦ by
      have ha := congrFun hr_mul (fUL a)
      simpa [Matrix.mulVec, dotProduct] using ha
    have hsum_UR : ∀ a : Fin kU,
        ∑ j : ι, A (fUL a) j * (if j ∈ dmUnreachableR (G := G) m then r j else 0) = 0 := by
      intro a
      refine Eq.trans ?_ (hrow a)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjU
      · rfl
      · have hj_uni :
            Sum.inr j ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
          hunion ▸ Finset.mem_univ _
        simp only [Finset.mem_union] at hj_uni
        rcases hj_uni with (hjE | hjO) | hjU'
        · rw [hZ_UE (fUL a) (hfUL a) j (by simpa using hjE), zero_mul, zero_mul]
        · rw [hO_zero j (by simpa using hjO), mul_zero]
        · exact False.elim (hjU (by simpa using hjU'))
    have hdet_vec := det_submatrix_nonzero_ker_zero hdetUL
      (v := fun j ↦ if j ∈ dmUnreachableR (G := G) m then r j else 0)
      (fun j hj ↦ by simp [show j ∉ dmUnreachableR (G := G) m from fun h ↦ hj (hgUR_bij ▸ h)])
      hsum_UR
    intro j hj
    have hj_rng : j ∈ Set.range gUR := hgUR_bij.symm ▸ hj
    obtain ⟨t, rfl⟩ := hj_rng
    have := hdet_vec t
    simpa [hj] using this
  intro j hrj
  have hj_uni : Sum.inr j ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
    hunion ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at hj_uni
  rcases hj_uni with (hjE | hjO) | hjU
  · simpa using hjE
  · exact False.elim (hrj (hO_zero j (by simpa using hjO)))
  · exact False.elim (hrj (hU_zero j (by simpa using hjU)))

/-- **Deterministic wave-function localization for left zero-modes (`ker Aᵀ`)**: dualizing along
`𝒪_L → ℰ_R` and `𝒰_L → 𝒰_R` matching minors forces every `l ∈ leftMasslessModeSpace A` to be
supported inside `ℰ_L`. -/
theorem leftMasslessMode_support_subset_evenL [Fintype ι] [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {m : ι ⊕ ι → Option (ι ⊕ ι)} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
    {A : Matrix ι ι K} (hsupp : IsSupportedOnBipartite G A)
    {kO kU : ℕ} {fOL : Fin kO → ι} {gER : Fin kO → ι}
    (hgER : ∀ t, gER t ∈ dmEvenR (G := G) m)
    (hfOL_bij : Set.range fOL = (dmOddL (G := G) m : Set ι))
    (hdetOE : (A.submatrix fOL gER).det ≠ 0)
    {fUL : Fin kU → ι} {gUR : Fin kU → ι}
    (hgUR : ∀ t, gUR t ∈ dmUnreachableR (G := G) m)
    (hfUL_bij : Set.range fUL = (dmUnreachableL (G := G) m : Set ι))
    (hdetUU : (A.submatrix fUL gUR).det ≠ 0)
    {l : ι → K} (hl : l ∈ leftMasslessModeSpace A) :
    ∀ i : ι, l i ≠ 0 → i ∈ dmEvenL (G := G) m := by
  classical
  have hl_mul : Aᵀ.mulVec l = 0 := (mem_leftMasslessModeSpace_iff).mp hl
  obtain ⟨hZ_EE, hZ_EU, hZ_UE⟩ := dm_zero_blocks hG hm hmax hsupp
  obtain ⟨_, _, _, hunion, _⟩ := dm_partition_disjoint_and_indep hG.isBipartite hm hmax
  have hdetOE_T : (Aᵀ.submatrix gER fOL).det ≠ 0 := by
    have heq : Aᵀ.submatrix gER fOL = (A.submatrix fOL gER)ᵀ := by ext a b; rfl
    rw [heq, Matrix.det_transpose]
    exact hdetOE
  have hdetUU_T : (Aᵀ.submatrix gUR fUL).det ≠ 0 := by
    have heq : Aᵀ.submatrix gUR fUL = (A.submatrix fUL gUR)ᵀ := by ext a b; rfl
    rw [heq, Matrix.det_transpose]
    exact hdetUU
  have hO_zero : ∀ i ∈ dmOddL (G := G) m, l i = 0 := by
    have hrow : ∀ a : Fin kO, ∑ i : ι, Aᵀ (gER a) i * l i = 0 := fun a ↦ by
      have ha := congrFun hl_mul (gER a)
      simpa [Matrix.mulVec, dotProduct] using ha
    have hsum_OL : ∀ a : Fin kO,
        ∑ i : ι, Aᵀ (gER a) i * (if i ∈ dmOddL (G := G) m then l i else 0) = 0 := by
      intro a
      refine Eq.trans ?_ (hrow a)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hiO
      · rfl
      · have hi_uni :
            Sum.inl i ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
          hunion ▸ Finset.mem_univ _
        simp only [Finset.mem_union, Matrix.transpose_apply] at hi_uni ⊢
        rcases hi_uni with (hiE | hiO') | hiU
        · rw [hZ_EE i (by simpa using hiE) (gER a) (hgER a), zero_mul, zero_mul]
        · exact False.elim (hiO (by simpa using hiO'))
        · rw [hZ_UE i (by simpa using hiU) (gER a) (hgER a), zero_mul, zero_mul]
    have hdet_vec := det_submatrix_nonzero_ker_zero hdetOE_T
      (v := fun i ↦ if i ∈ dmOddL (G := G) m then l i else 0)
      (fun i hi ↦ by simp [show i ∉ dmOddL (G := G) m from fun h ↦ hi (hfOL_bij ▸ h)])
      hsum_OL
    intro i hi
    obtain ⟨t, rfl⟩ := (hfOL_bij.symm ▸ hi : i ∈ Set.range fOL)
    simpa [hi] using hdet_vec t
  have hU_zero : ∀ i ∈ dmUnreachableL (G := G) m, l i = 0 := by
    have hrow : ∀ a : Fin kU, ∑ i : ι, Aᵀ (gUR a) i * l i = 0 := fun a ↦ by
      have ha := congrFun hl_mul (gUR a)
      simpa [Matrix.mulVec, dotProduct] using ha
    have hsum_UL : ∀ a : Fin kU,
        ∑ i : ι, Aᵀ (gUR a) i * (if i ∈ dmUnreachableL (G := G) m then l i else 0) = 0 := by
      intro a
      refine Eq.trans ?_ (hrow a)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hiU
      · rfl
      · have hi_uni :
            Sum.inl i ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
          hunion ▸ Finset.mem_univ _
        simp only [Finset.mem_union, Matrix.transpose_apply] at hi_uni ⊢
        rcases hi_uni with (hiE | hiO) | hiU'
        · rw [hZ_EU i (by simpa using hiE) (gUR a) (hgUR a), zero_mul, zero_mul]
        · rw [hO_zero i (by simpa using hiO), mul_zero]
        · exact False.elim (hiU (by simpa using hiU'))
    have hdet_vec := det_submatrix_nonzero_ker_zero hdetUU_T
      (v := fun i ↦ if i ∈ dmUnreachableL (G := G) m then l i else 0)
      (fun i hi ↦ by simp [show i ∉ dmUnreachableL (G := G) m from fun h ↦ hi (hfUL_bij ▸ h)])
      hsum_UL
    intro i hi
    obtain ⟨t, rfl⟩ := (hfUL_bij.symm ▸ hi : i ∈ Set.range fUL)
    simpa [hi] using hdet_vec t
  intro i hli
  have hi_uni : Sum.inl i ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
    hunion ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at hi_uni
  rcases hi_uni with (hiE | hiO) | hiU
  · simpa using hiE
  · exact False.elim (hli (hO_zero i (by simpa using hiO)))
  · exact False.elim (hli (hU_zero i (by simpa using hiU)))

/-- **Deterministic wave-function localization for Hermitian-adjoint left zero-modes (`ker Aᴴ`)**:
derived immediately via star conjugation from `leftMasslessMode_support_subset_evenL`. -/
theorem adjointMasslessMode_support_subset_evenL [Fintype ι] [Field K] [StarRing K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {m : ι ⊕ ι → Option (ι ⊕ ι)} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
    {A : Matrix ι ι K} (hsupp : IsSupportedOnBipartite G A)
    {kO kU : ℕ} {fOL : Fin kO → ι} {gER : Fin kO → ι}
    (hgER : ∀ t, gER t ∈ dmEvenR (G := G) m)
    (hfOL_bij : Set.range fOL = (dmOddL (G := G) m : Set ι))
    (hdetOE : (A.submatrix fOL gER).det ≠ 0)
    {fUL : Fin kU → ι} {gUR : Fin kU → ι}
    (hgUR : ∀ t, gUR t ∈ dmUnreachableR (G := G) m)
    (hfUL_bij : Set.range fUL = (dmUnreachableL (G := G) m : Set ι))
    (hdetUU : (A.submatrix fUL gUR).det ≠ 0)
    {l : ι → K} (hl : l ∈ adjointMasslessModeSpace A) :
    ∀ i : ι, l i ≠ 0 → i ∈ dmEvenL (G := G) m := by
  have hl' := mem_adjointMasslessModeSpace_iff_star_mem_left.mp hl
  intro i hli
  have hstar_ne : (star l) i ≠ 0 := by simpa using fun h ↦ hli (by simpa using congrArg star h)
  exact leftMasslessMode_support_subset_evenL hG hm hmax hsupp hgER hfOL_bij hdetOE
    hgUR hfUL_bij hdetUU hl' i hstar_ne

/-- Helper extracting the four injective matching minor index tuples `(fEO, gOR)`, `(fOL, gER)`,
and `(fUL, gUR)` from a maximum matching `m` of a balanced bipartite graph `G`. -/
private lemma exists_dm_matching_minors [Fintype ι] {G : SimpleGraph (ι ⊕ ι)}
    (hG : IsBalancedBipartite G) :
    ∃ (m : ι ⊕ ι → Option (ι ⊕ ι))
      (_hm : G.IsMatchOn Finset.univ m)
      (_hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
      (fEO gOR : Fin (dmOddR (G := G) m).card → ι)
      (fOL gER : Fin (dmOddL (G := G) m).card → ι)
      (fUL gUR : Fin (dmUnreachableL (G := G) m).card → ι),
      (Function.Injective fEO ∧ Function.Injective gOR ∧
        (∀ t, fEO t ∈ dmEvenL (G := G) m) ∧ Set.range gOR = (dmOddR (G := G) m : Set ι) ∧
        (∀ t, G.Adj (Sum.inl (fEO t)) (Sum.inr (gOR t)))) ∧
      (Function.Injective fOL ∧ Function.Injective gER ∧
        (∀ t, gER t ∈ dmEvenR (G := G) m) ∧ Set.range fOL = (dmOddL (G := G) m : Set ι) ∧
        (∀ t, G.Adj (Sum.inl (fOL t)) (Sum.inr (gER t)))) ∧
      (Function.Injective fUL ∧ Function.Injective gUR ∧
        (∀ t, fUL t ∈ dmUnreachableL (G := G) m) ∧
        (∀ t, gUR t ∈ dmUnreachableR (G := G) m) ∧
        Set.range gUR = (dmUnreachableR (G := G) m : Set ι) ∧
        Set.range fUL = (dmUnreachableL (G := G) m : Set ι) ∧
        (∀ t, G.Adj (Sum.inl (fUL t)) (Sum.inr (gUR t)))) := by
  classical
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  have hm_d := (isMatchOn_def G Finset.univ m |>.mp hm).1
  have hm_symm := (isMatchOn_def G Finset.univ m |>.mp hm).2
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := dm_balanced_matching_parts hG hm hmax
  let eOR : Fin (dmOddR (G := G) m).card ≃ dmOddR (G := G) m :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (dmOddR (G := G) m))).symm
  let gOR : Fin (dmOddR (G := G) m).card → ι := fun t ↦ (eOR t).1
  let fEO : Fin (dmOddR (G := G) m).card → ι := fun t ↦ (h1 (gOR t) (eOR t).2).choose
  let eOL : Fin (dmOddL (G := G) m).card ≃ dmOddL (G := G) m :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (dmOddL (G := G) m))).symm
  let fOL : Fin (dmOddL (G := G) m).card → ι := fun t ↦ (eOL t).1
  let gER : Fin (dmOddL (G := G) m).card → ι := fun t ↦ (h2 (fOL t) (eOL t).2).choose
  let eUL : Fin (dmUnreachableL (G := G) m).card ≃ dmUnreachableL (G := G) m :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (dmUnreachableL (G := G) m))).symm
  let fUL : Fin (dmUnreachableL (G := G) m).card → ι := fun t ↦ (eUL t).1
  let gUR : Fin (dmUnreachableL (G := G) m).card → ι := fun t ↦ (h3 (fUL t) (eUL t).2).choose
  refine ⟨m, hm, hmax, fEO, gOR, fOL, gER, fUL, gUR, ?_, ?_, ?_⟩
  · refine ⟨fun t₁ t₂ heq ↦ ?_, fun t₁ t₂ heq ↦ eOR.injective (Subtype.ext heq),
      fun t ↦ (h1 (gOR t) (eOR t).2).choose_spec.1, ?_, fun t ↦ ?_⟩
    · have ha1 := hm_symm _ _ (h1 (gOR t₁) (eOR t₁).2).choose_spec.2
      have ha2 := hm_symm _ _ (h1 (gOR t₂) (eOR t₂).2).choose_spec.2
      change m (Sum.inl (fEO t₁)) = some (Sum.inr (gOR t₁)) at ha1
      change m (Sum.inl (fEO t₂)) = some (Sum.inr (gOR t₂)) at ha2
      rw [heq] at ha1
      exact eOR.injective (Subtype.ext (Sum.inr.inj (Option.some.inj (ha1.symm.trans ha2))))
    · ext j; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eOR t).2, fun hj ↦ ⟨eOR.symm ⟨j, hj⟩, by simp [gOR]⟩⟩
    · exact ((hm_d _ _ (h1 (gOR t) (eOR t).2).choose_spec.2).2.2).symm
  · refine ⟨fun t₁ t₂ heq ↦ eOL.injective (Subtype.ext heq), fun t₁ t₂ heq ↦ ?_,
      fun t ↦ (h2 (fOL t) (eOL t).2).choose_spec.1, ?_, fun t ↦ ?_⟩
    · have ha1 := hm_symm _ _ (h2 (fOL t₁) (eOL t₁).2).choose_spec.2
      have ha2 := hm_symm _ _ (h2 (fOL t₂) (eOL t₂).2).choose_spec.2
      change m (Sum.inr (gER t₁)) = some (Sum.inl (fOL t₁)) at ha1
      change m (Sum.inr (gER t₂)) = some (Sum.inl (fOL t₂)) at ha2
      rw [heq] at ha1
      exact eOL.injective (Subtype.ext (Sum.inl.inj (Option.some.inj (ha1.symm.trans ha2))))
    · ext i; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eOL t).2, fun hi ↦ ⟨eOL.symm ⟨i, hi⟩, by simp [fOL]⟩⟩
    · exact (hm_d _ _ (h2 (fOL t) (eOL t).2).choose_spec.2).2.2
  · refine ⟨fun t₁ t₂ heq ↦ eUL.injective (Subtype.ext heq), fun t₁ t₂ heq ↦ ?_,
      fun t ↦ (eUL t).2, fun t ↦ (h3 (fUL t) (eUL t).2).choose_spec.1, ?_, ?_, fun t ↦ ?_⟩
    · have ha1 := hm_symm _ _ (h3 (fUL t₁) (eUL t₁).2).choose_spec.2
      have ha2 := hm_symm _ _ (h3 (fUL t₂) (eUL t₂).2).choose_spec.2
      change m (Sum.inr (gUR t₁)) = some (Sum.inl (fUL t₁)) at ha1
      change m (Sum.inr (gUR t₂)) = some (Sum.inl (fUL t₂)) at ha2
      rw [heq] at ha1
      exact eUL.injective (Subtype.ext (Sum.inl.inj (Option.some.inj (ha1.symm.trans ha2))))
    · ext j; simp only [Set.mem_range, Finset.mem_coe]
      refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ (h3 (fUL t) (eUL t).2).choose_spec.1, fun hj ↦ ?_⟩
      obtain ⟨i, hi, hmji⟩ := h4 j hj
      have hmij : m (Sum.inl i) = some (Sum.inr j) := hm_symm _ _ hmji
      refine ⟨eUL.symm ⟨i, hi⟩, ?_⟩
      have hspec := (h3 i hi).choose_spec.2
      have hf_eq : fUL (eUL.symm ⟨i, hi⟩) = i := by simp [fUL]
      have hmem : fUL (eUL.symm ⟨i, hi⟩) ∈ dmUnreachableL (G := G) m :=
        (eUL (eUL.symm ⟨i, hi⟩)).2
      change (h3 (fUL (eUL.symm ⟨i, hi⟩)) hmem).choose = j
      have hchoose : (h3 (fUL (eUL.symm ⟨i, hi⟩)) hmem).choose = (h3 i hi).choose := by
        have : ∀ (x : ι) (hx : x ∈ dmUnreachableL (G := G) m),
            x = i → (h3 x hx).choose = (h3 i hi).choose := by
          rintro x hx rfl; rfl
        exact this _ hmem hf_eq
      rw [hchoose]
      exact Sum.inr.inj (Option.some.inj (hspec.symm.trans hmij))
    · ext i; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eUL t).2, fun hi ↦ ⟨eUL.symm ⟨i, hi⟩, by simp [fUL]⟩⟩
    · exact (hm_d _ _ (h3 (fUL t) (eUL t).2).choose_spec.2).2.2

/-- **Zariski-generic wave-function localization** (`\label{ev_0}`–`\label{re_cond1}`): for every
balanced bipartite graph `G` on finite `ι` and any field `K`, there exists a maximum matching `m`
and a nonzero polynomial `P : MvPolynomial (ι × ι) K` such that whenever
`MvPolynomial.eval (fun p ↦ μ p.1 p.2) P ≠ 0`, the weighted biadjacency matrix
`A = weightedBiadjMatrix G μ` has `rank A = ν(G)`, `masslessModeCount A = |ι| - ν(G)`, every
right zero-mode `r ∈ ker A` has support contained in `dmEvenR m`, and every left zero-mode
`l ∈ ker Aᵀ` (and, when `[StarRing K]`, `l ∈ ker Aᴴ`) has support contained in `dmEvenL m`. -/
theorem exists_generic_couplings_masslessMode_support [Fintype ι] (K : Type*) [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) :
    ∃ (m : ι ⊕ ι → Option (ι ⊕ ι)),
      G.IsMatchOn Finset.univ m ∧ matchedOn Finset.univ m = G.maxMatchedOn Finset.univ ∧
      ∃ P : MvPolynomial (ι × ι) K,
        P ≠ 0 ∧
        (∀ μ : ι → ι → K,
          MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) P ≠ 0 →
          (weightedBiadjMatrix G μ).rank = G.matchingNumber ∧
            masslessModeCount (weightedBiadjMatrix G μ) = Fintype.card ι - G.matchingNumber ∧
            (∀ r ∈ masslessModeSpace (weightedBiadjMatrix G μ),
              ∀ j : ι, r j ≠ 0 → j ∈ dmEvenR (G := G) m) ∧
            (∀ l ∈ leftMasslessModeSpace (weightedBiadjMatrix G μ),
              ∀ i : ι, l i ≠ 0 → i ∈ dmEvenL (G := G) m)) ∧
        (Infinite K → ∃ μ : ι → ι → K,
          MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) P ≠ 0) := by
  obtain ⟨m, hm, hmax, fEO, gOR, fOL, gER, fUL, gUR,
    ⟨hfEO_inj, hgOR_inj, hfEO_mem, hgOR_bij, hadjEO⟩,
    ⟨hfOL_inj, hgER_inj, hgER_mem, hfOL_bij, hadjOL⟩,
    ⟨hfUL_inj, hgUR_inj, hfUL_mem, hgUR_mem, hgUR_bij, hfUL_bij, hadjUL⟩⟩ :=
    exists_dm_matching_minors hG
  obtain ⟨fM, gM, hfM_inj, hgM_inj, hadjM⟩ := exists_balanced_maxMatching_indices hG
  let P0 := matchingMinorPoly K G fM gM
  let PEO := matchingMinorPoly K G fEO gOR
  let POL := matchingMinorPoly K G fOL gER
  let PU := matchingMinorPoly K G fUL gUR
  let P : MvPolynomial (ι × ι) K := P0 * PEO * POL * PU
  have hP0_ne : P0 ≠ 0 := matchingMinorPoly_ne_zero K hfM_inj hgM_inj hadjM
  have hPEO_ne : PEO ≠ 0 := matchingMinorPoly_ne_zero K hfEO_inj hgOR_inj hadjEO
  have hPOL_ne : POL ≠ 0 := matchingMinorPoly_ne_zero K hfOL_inj hgER_inj hadjOL
  have hPU_ne : PU ≠ 0 := matchingMinorPoly_ne_zero K hfUL_inj hgUR_inj hadjUL
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hP0_ne hPEO_ne) hPOL_ne) hPU_ne
  refine ⟨m, hm, hmax, P, hP_ne, fun μ hμ ↦ ?_, fun _ ↦ ?_⟩
  · have hμ' : MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) P0 ≠ 0 ∧
        MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) PEO ≠ 0 ∧
        MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) POL ≠ 0 ∧
        MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) PU ≠ 0 := by
      simp only [P, map_mul, mul_ne_zero_iff] at hμ
      exact ⟨hμ.1.1.1, hμ.1.1.2, hμ.1.2, hμ.2⟩
    have hcount := masslessModeCount_eq_of_matchingMinor_ne_zero hG hμ'.1
    have hdetEO : ((weightedBiadjMatrix G μ).submatrix fEO gOR).det ≠ 0 := by
      rw [← eval_matchingMinorPoly]; exact hμ'.2.1
    have hdetOL : ((weightedBiadjMatrix G μ).submatrix fOL gER).det ≠ 0 := by
      rw [← eval_matchingMinorPoly]; exact hμ'.2.2.1
    have hdetU : ((weightedBiadjMatrix G μ).submatrix fUL gUR).det ≠ 0 := by
      rw [← eval_matchingMinorPoly]; exact hμ'.2.2.2
    have hsupp := weightedBiadjMatrix_isSupportedOnBipartite G μ
    refine ⟨hcount.1, hcount.2,
      fun r hr ↦ masslessMode_support_subset_evenR hG hm hmax hsupp
        hfEO_mem hgOR_bij hdetEO hfUL_mem hgUR_bij hdetU hr,
      fun l hl ↦ leftMasslessMode_support_subset_evenL hG hm hmax hsupp
        hgER_mem hfOL_bij hdetOL hgUR_mem hfUL_bij hdetU hl⟩
  · by_contra! hall
    exact hP_ne (MvPolynomial.funext fun x ↦ by simpa using hall (fun i j ↦ x (i, j)))

/-- **Symbolic wave-function localization**: over the rational function field
`FractionRing (MvPolynomial (ι × ι) K)` of independent symbolic couplings, every right zero-mode
in `ker A_sym` has support contained in `dmEvenR m` and every left zero-mode in `ker A_symᵀ` has
support contained in `dmEvenL m`. -/
theorem symbolic_masslessMode_support [Fintype ι] (K : Type*) [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) :
    let F := FractionRing (MvPolynomial (ι × ι) K)
    let A_sym := weightedBiadjMatrix G
      (fun i j ↦ (algebraMap (MvPolynomial (ι × ι) K) F) (MvPolynomial.X (i, j)))
    ∃ (m : ι ⊕ ι → Option (ι ⊕ ι)),
      G.IsMatchOn Finset.univ m ∧ matchedOn Finset.univ m = G.maxMatchedOn Finset.univ ∧
      (∀ r ∈ masslessModeSpace A_sym, ∀ j : ι, r j ≠ 0 → j ∈ dmEvenR (G := G) m) ∧
      (∀ l ∈ leftMasslessModeSpace A_sym, ∀ i : ι, l i ≠ 0 → i ∈ dmEvenL (G := G) m) := by
  intro F A_sym
  classical
  obtain ⟨m, hm, hmax, fEO, gOR, fOL, gER, fUL, gUR,
    ⟨hfEO_inj, hgOR_inj, hfEO_mem, hgOR_bij, hadjEO⟩,
    ⟨hfOL_inj, hgER_inj, hgER_mem, hfOL_bij, hadjOL⟩,
    ⟨hfUL_inj, hgUR_inj, hfUL_mem, hgUR_mem, hgUR_bij, hfUL_bij, hadjUL⟩⟩ :=
    exists_dm_matching_minors hG
  have hdet_alg : ∀ {k : ℕ} (f g : Fin k → ι),
      Function.Injective f → Function.Injective g →
      (∀ t, G.Adj (Sum.inl (f t)) (Sum.inr (g t))) →
      (A_sym.submatrix f g).det ≠ 0 := by
    intro k f g hf hg hadj
    have hpoly_ne : matchingMinorPoly K G f g ≠ 0 := matchingMinorPoly_ne_zero K hf hg hadj
    have hdet_eq : (A_sym.submatrix f g).det =
        (algebraMap (MvPolynomial (ι × ι) K) F) (matchingMinorPoly K G f g) := by
      rw [matchingMinorPoly_def, RingHom.map_det]
      congr 1
      ext a b
      simp only [A_sym, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        weightedBiadjMatrix_apply]
      split_ifs <;> simp
    rw [hdet_eq]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hpoly_ne)
  have hdetEO := hdet_alg fEO gOR hfEO_inj hgOR_inj hadjEO
  have hdetOL := hdet_alg fOL gER hfOL_inj hgER_inj hadjOL
  have hdetU := hdet_alg fUL gUR hfUL_inj hgUR_inj hadjUL
  have hsupp := weightedBiadjMatrix_isSupportedOnBipartite G
    (fun i j ↦ (algebraMap (MvPolynomial (ι × ι) K) F) (MvPolynomial.X (i, j)))
  refine ⟨m, hm, hmax,
    fun r hr ↦ masslessMode_support_subset_evenR hG hm hmax hsupp
      hfEO_mem hgOR_bij hdetEO hfUL_mem hgUR_bij hdetU hr,
    fun l hl ↦ leftMasslessMode_support_subset_evenL hG hm hmax hsupp
      hgER_mem hfOL_bij hdetOL hgUR_mem hfUL_bij hdetU hl⟩

/-- **Left-right DM dimension identity** (`p + q = p' + q'` in `\label{ru_cond1}`): on a balanced
bipartite graph `G` with maximum matching `m`, `|ℰ_L| + |𝒪_L| = |ℰ_R| + |𝒪_R|`. -/
theorem dm_even_add_odd_card_eq [Fintype ι] {G : SimpleGraph (ι ⊕ ι)}
    (hG : IsBalancedBipartite G) {m : ι ⊕ ι → Option (ι ⊕ ι)}
    (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    (dmEvenL (G := G) m).card + (dmOddL (G := G) m).card =
      (dmEvenR (G := G) m).card + (dmOddR (G := G) m).card := by
  classical
  obtain ⟨hEO, hOU, hUE, hunion, _⟩ := dm_partition_disjoint_and_indep hG.isBipartite hm hmax
  obtain ⟨_, _, _, _, _, _, hU_eq⟩ := dm_balanced_matching_parts hG hm hmax
  have hpartL : (dmEvenL (G := G) m).card + (dmOddL (G := G) m).card +
      (dmUnreachableL (G := G) m).card = Fintype.card ι := by
    have hd1 : Disjoint (dmEvenL (G := G) m) (dmOddL (G := G) m) :=
      Finset.disjoint_left.mpr fun i hiE hiO ↦
        Finset.disjoint_left.mp hEO (by simpa using hiE) (by simpa using hiO)
    have hd2 : Disjoint (dmEvenL (G := G) m ∪ dmOddL (G := G) m) (dmUnreachableL (G := G) m) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_left.mpr fun i hiE hiU ↦
          Finset.disjoint_left.mp hUE (by simpa using hiU) (by simpa using hiE),
        Finset.disjoint_left.mpr fun i hiO hiU ↦
          Finset.disjoint_left.mp hOU (by simpa using hiO) (by simpa using hiU)⟩
    have hunL :
        dmEvenL (G := G) m ∪ dmOddL (G := G) m ∪ dmUnreachableL (G := G) m = Finset.univ := by
      ext i
      have hi : Sum.inl i ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
        hunion ▸ Finset.mem_univ _
      simpa [Finset.mem_union] using hi
    calc (dmEvenL (G := G) m).card + (dmOddL (G := G) m).card +
          (dmUnreachableL (G := G) m).card
        = (dmEvenL (G := G) m ∪ dmOddL (G := G) m ∪ dmUnreachableL (G := G) m).card := by
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      _ = Fintype.card ι := by rw [hunL, Finset.card_univ]
  have hpartR : (dmEvenR (G := G) m).card + (dmOddR (G := G) m).card +
      (dmUnreachableR (G := G) m).card = Fintype.card ι := by
    have hd1 : Disjoint (dmEvenR (G := G) m) (dmOddR (G := G) m) :=
      Finset.disjoint_left.mpr fun j hjE hjO ↦
        Finset.disjoint_left.mp hEO (by simpa using hjE) (by simpa using hjO)
    have hd2 : Disjoint (dmEvenR (G := G) m ∪ dmOddR (G := G) m) (dmUnreachableR (G := G) m) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_left.mpr fun j hjE hjU ↦
          Finset.disjoint_left.mp hUE (by simpa using hjU) (by simpa using hjE),
        Finset.disjoint_left.mpr fun j hjO hjU ↦
          Finset.disjoint_left.mp hOU (by simpa using hjO) (by simpa using hjU)⟩
    have hunR :
        dmEvenR (G := G) m ∪ dmOddR (G := G) m ∪ dmUnreachableR (G := G) m = Finset.univ := by
      ext j
      have hj : Sum.inr j ∈ dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m :=
        hunion ▸ Finset.mem_univ _
      simpa [Finset.mem_union] using hj
    calc (dmEvenR (G := G) m).card + (dmOddR (G := G) m).card +
          (dmUnreachableR (G := G) m).card
        = (dmEvenR (G := G) m ∪ dmOddR (G := G) m ∪ dmUnreachableR (G := G) m).card := by
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      _ = Fintype.card ι := by rw [hunR, Finset.card_univ]
  omega

end BalancedDMAndWaveFunction

end Papers.arxiv_2604_20138
