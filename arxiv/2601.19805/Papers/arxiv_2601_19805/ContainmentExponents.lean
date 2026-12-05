module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_19805.Contraction
public import Papers.arxiv_2601_19805.PlaneTrees
public import Papers.arxiv_2601_19805.PosetCovers

/-!
# Containment Lemmas and Tensor Network Exponents

Containment theorems and containment exponents from Sections 2.3, 2.4, 3, 4, and 5.2 of Sofía
Garzón Mora and Christian Haase, *Containments of Tensor Network Varieties* (`arXiv:2601.19805v1`):
leaf-matching transport `mapTensorNetwork`, unit-network tree independence, DOAD-cover flattening
product bounds, asymptotic containment, `TriviallyContained` and `TriviallyContainedBounded`,
inverse Hackbusch inclusions, `IsTensorNetworkExponent` (`⌊|L| / 2⌋`, `posetExponent`, exactness of
`posetCoverBound`, multiplicative transitivity, plane-tree height and train-track `2`-exponents),
and `IPSolution` exponents.

## Main declarations

* `Papers.arxiv_2601_19805.mapTensorNetwork`, `Papers.arxiv_2601_19805.tns_unitNetwork_eq`,
  `Papers.arxiv_2601_19805.mem_tns_mapTensorNetwork_braidCongr_iff`,
  `Papers.arxiv_2601_19805.tprod_mem_tns_unitNetwork`,
  `Papers.arxiv_2601_19805.tns_unitNetwork_eq_flatteningRank_singleton_le_one`.
* `Papers.arxiv_2601_19805.flatteningRank_le_of_doad_cover`,
  `Papers.arxiv_2601_19805.asymptotic_tns_containment_rpow`,
  `Papers.arxiv_2601_19805.asymptotic_tns_containment`.
* `Papers.arxiv_2601_19805.TriviallyContained`,
  `Papers.arxiv_2601_19805.TriviallyContainedBounded`,
  `Papers.arxiv_2601_19805.tns_subset_of_triviallyContained`,
  `Papers.arxiv_2601_19805.tns_scaleNetwork_subset_of_triviallyContainedBounded`,
  `Papers.arxiv_2601_19805.tns_trainTrack_subset_hierarchical`,
  `Papers.arxiv_2601_19805.tns_hierarchical_subset_trainTrack`.
* `Papers.arxiv_2601_19805.IsTensorNetworkExponent`,
  `Papers.arxiv_2601_19805.IsTensorNetworkExponent.mul`,
  `Papers.arxiv_2601_19805.isTensorNetworkExponent_posetExponent`,
  `Papers.arxiv_2601_19805.posetCoverBound_le_of_isDoadCoverable`,
  `Papers.arxiv_2601_19805.isTensorNetworkExponent_trainTrack_two`,
  `Papers.arxiv_2601_19805.isTensorNetworkExponent_two_add_two_mul_symmetricHeightMax`,
  `Papers.arxiv_2601_19805.IPSolution.isTensorNetworkExponent`.

## Source correspondence

* Section 2.3 (`main.tex` lines 405–448: `prop:HackbuschInverse1`, `prop:HackbuschInverse2`),
  Section 2.4 (`main.tex` lines 568–670: `lemma:asymptotic-containment`, `lemma:trivial`,
  `lemma:containment`), Section 3 (`main.tex` lines 679–785: `prop:trivial-exponent`,
  `thm:exponents-from-poset`), Section 4 (`main.tex` lines 839–846, 1042–1102: `rk:transitive`,
  `cor:exponent-via-heights-symmetric`, `thm:TT-exponent-2`, `cor:exponent-plane-general`), and
  Section 5.2 (`main.tex` lines 1394–1395).

## Formalization Notes

* In `lemma:containment` (`main.tex` lines 658–670), the size-`≤ c` DOAD cover at each `v'` must
  simultaneously witness `∏ i, f(v_i) ≤ f'(v')` (`TriviallyContainedBounded`);
  `thm:exponents-from-poset` uses `posetExponent` from `PosetCovers.lean`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_19805

open scoped TensorProduct

universe u v w w'

/-! ### 1. Leaf-Matching Transport and Unit Tensor Networks -/

/-- Preimage membership form for descendant leaves of `T.mapLeaves π` (`main.tex` lines 405–408). -/
theorem FullBinaryTree.mem_descendantLeaves_mapLeaves_iff {L L' : Type u} (T : FullBinaryTree L)
    (π : L ≃ L') (v : T.Vertex) (x : L') :
    x ∈ (T.mapLeaves π).descendantLeaves v ↔ π.symm x ∈ T.descendantLeaves v := by
  simp [T.descendantLeaves_mapLeaves π v]

section TransportAndUnit

variable {𝕜 : Type v} [Field 𝕜] {L L' : Type u} {T : FullBinaryTree L}
  {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]

/-- Transport `N` on `T` along `π : L ≃ L'` to leaf spaces `V'` (`main.tex` lines 405–408). -/
def mapTensorNetwork (N : TensorNetwork 𝕜 T V) (π : L ≃ L') (V' : L' → Type w')
    [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')] : TensorNetwork 𝕜 (T.mapLeaves π) V' :=
  ⟨N.dimensionVec⟩

theorem mapTensorNetwork_def (N : TensorNetwork 𝕜 T V) (π : L ≃ L') (V' : L' → Type w')
    [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')] :
    mapTensorNetwork N π V' = ⟨N.dimensionVec⟩ := by rfl

@[simp] theorem mapTensorNetwork_dimensionVec (N : TensorNetwork 𝕜 T V) (π : L ≃ L')
    (V' : L' → Type w') [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')]
    (v : (T.mapLeaves π).Vertex) :
    (mapTensorNetwork N π V').dimensionVec v = N.dimensionVec v := by rfl

/-- Equivariance of `tns` under leaf bijections and slotwise linear equivalences (`main.tex` lines
405–408). -/
theorem mem_tns_mapTensorNetwork_braidCongr_iff (N : TensorNetwork 𝕜 T V) (π : L ≃ L')
    (V' : L' → Type w') [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')]
    (ϕ : ∀ ℓ' : L', V (π.symm ℓ') ≃ₗ[𝕜] V' ℓ') (t : ⨂[𝕜] ℓ : L, V ℓ) :
    PiTensorProduct.braidCongr 𝕜 V V' π.symm ϕ t ∈ tns (mapTensorNetwork N π V') ↔ t ∈ tns N := by
  rw [mem_tns_iff_flatteningRank_le, mem_tns_iff_flatteningRank_le]
  exact forall_congr' fun v ↦ by rw [T.descendantLeaves_mapLeaves π v,
    mapTensorNetwork_dimensionVec, flatteningRank_braidCongr V V' π ϕ (T.descendantLeaves v) t]

/-- Outer characterization of the unit tensor network variety `tns (unitNetwork 𝕜 T V)`. -/
theorem mem_tns_unitNetwork_iff (t : ⨂[𝕜] ℓ : L, V ℓ) :
    t ∈ tns (unitNetwork 𝕜 T V) ↔ ∀ v : T.Vertex, flatteningRank 𝕜 V (T.descendantLeaves v) t ≤ 1 :=
  by simpa using mem_tns_iff_flatteningRank_le (unitNetwork 𝕜 T V) t

variable (T) in
/-- Every decomposable tensor `⨂ₜ[𝕜] ℓ, x ℓ` belongs to `tns (unitNetwork 𝕜 T V)` (`main.tex` lines
649–650). -/
theorem tprod_mem_tns_unitNetwork (x : ∀ ℓ : L, V ℓ) :
    (⨂ₜ[𝕜] ℓ, x ℓ) ∈ tns (unitNetwork 𝕜 T V) := by
  rw [mem_tns_iff]
  refine ⟨fun v ↦ Submodule.span 𝕜 {⨂ₜ[𝕜] ℓ : T.descendantLeaves v, x ℓ.1},
    fun v ↦ by simpa using rank_span_le ({⨂ₜ[𝕜] ℓ : T.descendantLeaves v, x ℓ.1} : Set _), ?_,
    fun v c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
  · have hroot : (rootSpaceEquiv 𝕜 T V).symm (⨂ₜ[𝕜] ℓ, x ℓ) =
        ⨂ₜ[𝕜] ℓ : T.descendantLeaves T.root, x ℓ.1 :=
      (rootSpaceEquiv 𝕜 T V).injective (by rw [LinearEquiv.apply_symm_apply, rootSpaceEquiv_tprod])
    exact hroot ▸ Submodule.subset_span rfl
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_map.mpr ⟨(⨂ₜ[𝕜] ℓ : T.descendantLeaves c₁, x ℓ.1) ⊗ₜ[𝕜]
      (⨂ₜ[𝕜] ℓ : T.descendantLeaves c₂, x ℓ.1),
      ⟨⟨_, Submodule.subset_span rfl⟩ ⊗ₜ[𝕜] ⟨_, Submodule.subset_span rfl⟩, rfl⟩, ?_⟩
    simpa using childSplitEquiv_tmul_tprod 𝕜 T V hc₁ hc₂ hne (fun ℓ ↦ x ℓ.1) (fun ℓ ↦ x ℓ.1)

variable (T) in
/-- Singleton-flattening description of `tns (unitNetwork 𝕜 T V)` (`main.tex` lines 649–650). -/
theorem tns_unitNetwork_eq_flatteningRank_singleton_le_one (t : ⨂[𝕜] ℓ : L, V ℓ) :
    t ∈ tns (unitNetwork 𝕜 T V) ↔ ∀ ℓ : L, flatteningRank 𝕜 V {ℓ} t ≤ 1 := by
  classical
  rw [mem_tns_unitNetwork_iff]
  refine ⟨fun h ℓ ↦ by simpa [T.descendantLeaves_leafVertex ℓ] using h (T.leafVertex ℓ),
    fun h v ↦ ?_⟩
  let _ : Fintype L := Fintype.ofEquiv _ T.leafEquiv.symm
  let A : Finset L := Finset.univ.filter (· ∈ T.descendantLeaves v)
  have hunion : T.descendantLeaves v = ⋃ ℓ ∈ A, ({ℓ} : Set L) := by ext x; simp [A]
  have hdisj : (A : Set L).PairwiseDisjoint (fun ℓ : L ↦ ({ℓ} : Set L)) :=
    fun ℓ₁ _ ℓ₂ _ hne ↦ Set.disjoint_singleton.mpr hne
  exact hunion ▸ (flatteningRank_biUnion_le_prod A _ hdisj t).trans
    (Finset.prod_le_one fun ℓ _ ↦ h ℓ)

/-- Tree independence of `tns (unitNetwork 𝕜 T V)` (`main.tex` lines 649–650). -/
theorem tns_unitNetwork_eq (T T' : FullBinaryTree L) (V : L → Type w)
    [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    tns (unitNetwork 𝕜 T V) = tns (unitNetwork 𝕜 T' V) := by
  ext t; simp only [tns_unitNetwork_eq_flatteningRank_singleton_le_one]

end TransportAndUnit

/-! ### 2. DOAD-Cover Flattening Bounds and Asymptotic Containment -/

private theorem floor_natCast_rpow_natCast (r c : ℕ) : ⌊(r : ℝ) ^ (c : ℝ)⌋₊ = r ^ c := by
  rw [Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]

private theorem exists_rpow_floor_ge_pow_mul {c₀ : ℕ} {c : ℝ} (hc : (c₀ : ℝ) < c) (M : ℕ) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → r ^ c₀ * M ≤ ⌊(r : ℝ) ^ c⌋₊ := by
  have hδ : 0 < c - (c₀ : ℝ) := sub_pos.mpr hc
  let k : ℕ := ⌊1 / (c - (c₀ : ℝ))⌋₊ + 1
  have hk : 1 ≤ (k : ℝ) * (c - (c₀ : ℝ)) :=
    ((div_lt_iff₀ hδ).mp (by dsimp only [k]; exact_mod_cast Nat.lt_floor_add_one _)).le
  refine ⟨max 1 ((M + 1) ^ k), le_max_left _ _, fun r hr ↦ Nat.le_floor ?_⟩
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hr
  have hpow_le : (M + 1 : ℝ) ^ (k : ℝ) ≤ (r : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast le_trans (le_max_right _ _) hr
  have hM_le : (M : ℝ) ≤ (r : ℝ) ^ (c - (c₀ : ℝ)) := calc
    (M : ℝ) ≤ (M + 1 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    _ ≤ (M + 1 : ℝ) ^ ((k : ℝ) * (c - (c₀ : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos M) hk
    _ = ((M + 1 : ℝ) ^ (k : ℝ)) ^ (c - (c₀ : ℝ)) := Real.rpow_mul (by positivity) _ _
    _ ≤ (r : ℝ) ^ (c - (c₀ : ℝ)) := Real.rpow_le_rpow (by positivity) hpow_le hδ.le
  calc
    ((r ^ c₀ * M : ℕ) : ℝ) = (r : ℝ) ^ (c₀ : ℝ) * (M : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (r : ℝ) ^ (c₀ : ℝ) * (r : ℝ) ^ (c - (c₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hr_pos.le _)
    _ = (r : ℝ) ^ c := by rw [← Real.rpow_add hr_pos, add_sub_cancel]

section ContainmentLemmas

variable {𝕜 : Type v} [Field 𝕜] {L : Type u} {T T' : FullBinaryTree L}
  {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]

/-- Core DOAD-cover flattening-rank product bound (`main.tex` lines 594–617). -/
theorem flatteningRank_le_of_doad_cover {N : TensorNetwork 𝕜 T V} {t : ⨂[𝕜] ℓ : L, V ℓ}
    (ht : t ∈ tns N) {v' : T'.Vertex} {k : ℕ} (v : Fin k → T.Vertex) (useDesc : Fin k → Bool)
    (hcov : (T'.descendantLeaves v' = ⋃ i : Fin k,
        if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) ∨
      (T'.antiDescendantLeaves v' = ⋃ i : Fin k,
        if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i))) :
    flatteningRank 𝕜 V (T'.descendantLeaves v') t ≤ ∏ i : Fin k, N.dimensionVec (v i) := by
  by_cases hzero : ∃ u : T.Vertex, N.dimensionVec u = 0
  · have ht0 : t = 0 := by
      simpa [tns_eq_singleton_zero_of_exists_dimensionVec_eq_zero hzero] using ht
    rw [ht0, (flatteningRank_eq_zero_iff _ 0).mpr rfl]; exact Nat.zero_le _
  · push Not at hzero
    have hpos : ∀ u : T.Vertex, 1 ≤ N.dimensionVec u := fun u ↦ Nat.pos_of_ne_zero (hzero u)
    let F : Fin k → Set L :=
      fun i ↦ if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)
    suffices ∀ S : Set L, S = (⋃ i : Fin k, F i) →
        flatteningRank 𝕜 V S t ≤ ∏ i : Fin k, N.dimensionVec (v i) from
      hcov.elim (this _) fun hanti ↦ (flatteningRank_antiDescendantLeaves v' t) ▸ this _ hanti
    intro S hS_eq
    by_cases hSuniv : S = Set.univ
    · exact hSuniv ▸ (flatteningRank_univ_le_one t).trans (Finset.one_le_prod fun i _ ↦ hpos (v i))
    · obtain ⟨I, hSI, hdisj⟩ := T.exists_disjoint_subcover_of_doad_cover hSuniv v useDesc hS_eq
      change S = ⋃ i ∈ I, F i at hSI; rw [hSI]
      refine (flatteningRank_biUnion_le_prod I F hdisj t).trans ((Finset.prod_le_prod fun i _ ↦
        flatteningRank_le_of_mem_tns_of_doad ht (by cases h : useDesc i <;> simp [F, h])).trans
        (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ I) fun i _ _ ↦ hpos (v i)))

private theorem tns_scaleNetwork_subset_of_pow_mul_le (f : T.Vertex → ℕ) (f' : T'.Vertex → ℕ)
    (hf' : ∀ v' : T'.Vertex, 0 < f' v') {c₀ : ℕ}
    (hcov : ∀ v' : T'.Vertex, T.IsDoadCoverable c₀ (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c₀ (T'.antiDescendantLeaves v'))
    {r R : ℕ} (hrR : r ^ c₀ * (Finset.univ.sup f) ^ c₀ ≤ R) :
    tns (scaleNetwork r (⟨f⟩ : TensorNetwork 𝕜 T V)) ⊆
      tns (scaleNetwork R (⟨f'⟩ : TensorNetwork 𝕜 T' V)) := by
  intro t ht; rw [mem_tns_iff_flatteningRank_le]; intro v'
  have hprod : ∀ v : Fin c₀ → T.Vertex,
      (∏ i : Fin c₀, (scaleNetwork r (⟨f⟩ : TensorNetwork 𝕜 T V)).dimensionVec (v i)) ≤
        R * f' v' := fun v ↦ calc
    (∏ i : Fin c₀, (scaleNetwork r (⟨f⟩ : TensorNetwork 𝕜 T V)).dimensionVec (v i))
      = r ^ c₀ * ∏ i : Fin c₀, f (v i) := by
        simp [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ r ^ c₀ * (Finset.univ.sup f) ^ c₀ := Nat.mul_le_mul_left _
      ((Finset.prod_le_prod fun i _ ↦ Finset.le_sup (Finset.mem_univ (v i))).trans
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]))
    _ ≤ R * f' v' := hrR.trans (Nat.le_mul_of_pos_right R (hf' v'))
  rw [scaleNetwork_dimensionVec]
  rcases hcov v' with h1 | h2
  · obtain ⟨v, b, h⟩ := (T.isDoadCoverable_iff_fin_cover c₀ _).mp h1
    exact (flatteningRank_le_of_doad_cover ht v b (Or.inl h)).trans (hprod v)
  · obtain ⟨v, b, h⟩ := (T.isDoadCoverable_iff_fin_cover c₀ _).mp h2
    exact (flatteningRank_le_of_doad_cover ht v b (Or.inr h)).trans (hprod v)

/-- Asymptotic containment with real exponent `c > c₀` (`lemma:asymptotic-containment`, `main.tex`
lines 568–619). -/
theorem asymptotic_tns_containment_rpow (N : TensorNetwork 𝕜 T V) (N' : TensorNetwork 𝕜 T' V)
    (hN' : ∀ v' : T'.Vertex, 0 < N'.dimensionVec v') {c₀ : ℕ}
    (hcov : ∀ v' : T'.Vertex, T.IsDoadCoverable c₀ (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c₀ (T'.antiDescendantLeaves v')) {c : ℝ} (hc : (c₀ : ℝ) < c) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → tns (scaleNetwork r N) ⊆ tns (scaleNetwork ⌊(r : ℝ) ^ c⌋₊ N') :=
  let ⟨r₀, _, hr₀⟩ := exists_rpow_floor_ge_pow_mul hc ((Finset.univ.sup N.dimensionVec) ^ c₀)
  ⟨r₀, fun r hr ↦ tns_scaleNetwork_subset_of_pow_mul_le N.dimensionVec N'.dimensionVec hN' hcov
    (hr₀ r hr)⟩

/-- Asymptotic containment with natural exponent `c > c₀` (`lemma:asymptotic-containment`,
`main.tex` lines 568–619). -/
theorem asymptotic_tns_containment (N : TensorNetwork 𝕜 T V) (N' : TensorNetwork 𝕜 T' V)
    (hN' : ∀ v' : T'.Vertex, 0 < N'.dimensionVec v') {c₀ : ℕ}
    (hcov : ∀ v' : T'.Vertex, T.IsDoadCoverable c₀ (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c₀ (T'.antiDescendantLeaves v')) {c : ℕ} (hc : c₀ < c) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → tns (scaleNetwork r N) ⊆ tns (scaleNetwork (r ^ c) N') :=
  let ⟨r₀, hr₀⟩ := asymptotic_tns_containment_rpow N N' hN' hcov (Nat.cast_lt.mpr hc)
  ⟨r₀, fun r hr ↦ floor_natCast_rpow_natCast r c ▸ hr₀ r hr⟩

/-! ### 3. Trivial Containment, Non-Asymptotic Containment, and Hackbusch Inverse Bounds -/

/-- `tns N` is *trivially contained* in `tns N'` (`main.tex` lines 625–645) if every `v'` of `𝒯'`
admits a DOAD cover of `↓^{𝒯'} v'` or `↑_{𝒯'} v'` with product bound `≤ N'.dimensionVec v'`. -/
def TriviallyContained (N : TensorNetwork 𝕜 T V) (N' : TensorNetwork 𝕜 T' V) : Prop :=
  ∀ v' : T'.Vertex, ∃ (k : ℕ) (v : Fin k → T.Vertex) (b : Fin k → Bool),
    ((T'.descendantLeaves v' =
        ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) ∨
      (T'.antiDescendantLeaves v' =
        ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i))) ∧
    (∏ i : Fin k, N.dimensionVec (v i)) ≤ N'.dimensionVec v'

theorem triviallyContained_def (N : TensorNetwork 𝕜 T V) (N' : TensorNetwork 𝕜 T' V) :
    TriviallyContained N N' ↔ ∀ v' : T'.Vertex, ∃ (k : ℕ) (v : Fin k → T.Vertex) (b : Fin k → Bool),
      ((T'.descendantLeaves v' =
          ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) ∨
        (T'.antiDescendantLeaves v' =
          ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i))) ∧
      (∏ i : Fin k, N.dimensionVec (v i)) ≤ N'.dimensionVec v' := by rfl

/-- Size-`c`-bounded trivial containment (`lemma:containment`, `main.tex` lines 658–670; see
`README.md#formalization-notes`): every `v'` of `𝒯'` admits a DOAD cover of size `k ≤ c` with
`∏ i, N.dimensionVec (v i) ≤ N'.dimensionVec v'`. -/
def TriviallyContainedBounded (c : ℕ) (N : TensorNetwork 𝕜 T V) (N' : TensorNetwork 𝕜 T' V) :
    Prop :=
  ∀ v' : T'.Vertex, ∃ (k : ℕ) (v : Fin k → T.Vertex) (b : Fin k → Bool), k ≤ c ∧
    ((T'.descendantLeaves v' =
        ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) ∨
      (T'.antiDescendantLeaves v' =
        ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i))) ∧
    (∏ i : Fin k, N.dimensionVec (v i)) ≤ N'.dimensionVec v'

theorem triviallyContainedBounded_def (c : ℕ) (N : TensorNetwork 𝕜 T V)
    (N' : TensorNetwork 𝕜 T' V) :
    TriviallyContainedBounded c N N' ↔
      ∀ v' : T'.Vertex, ∃ (k : ℕ) (v : Fin k → T.Vertex) (b : Fin k → Bool), k ≤ c ∧
        ((T'.descendantLeaves v' =
            ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) ∨
          (T'.antiDescendantLeaves v' =
            ⋃ i, if b i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i))) ∧
        (∏ i : Fin k, N.dimensionVec (v i)) ≤ N'.dimensionVec v' := by rfl

/-- `TriviallyContainedBounded c N N'` implies `TriviallyContained N N'`. -/
theorem TriviallyContainedBounded.triviallyContained {c : ℕ} {N : TensorNetwork 𝕜 T V}
    {N' : TensorNetwork 𝕜 T' V} (h : TriviallyContainedBounded c N N') : TriviallyContained N N' :=
  fun v' ↦ let ⟨k, v, useDesc, _, hcov, hprod⟩ := h v'; ⟨k, v, useDesc, hcov, hprod⟩

/-- For `unitNetwork 𝕜 T V` and any `N'` with positive dimension vector, size-`c` DOAD coverability
implies `TriviallyContainedBounded c (unitNetwork 𝕜 T V) N'`. -/
theorem triviallyContainedBounded_of_unitNetwork {c : ℕ} {N' : TensorNetwork 𝕜 T' V}
    (hN' : ∀ v' : T'.Vertex, 0 < N'.dimensionVec v')
    (hcov : ∀ v' : T'.Vertex, T.IsDoadCoverable c (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c (T'.antiDescendantLeaves v')) :
    TriviallyContainedBounded c (unitNetwork 𝕜 T V) N' := fun v' ↦ by
  rcases hcov v' with h1 | h2
  · obtain ⟨v, b, h⟩ := (T.isDoadCoverable_iff_fin_cover c _).mp h1
    exact ⟨c, v, b, le_rfl, Or.inl h,
      by simp only [unitNetwork_dimensionVec, Finset.prod_const_one]; exact hN' v'⟩
  · obtain ⟨v, b, h⟩ := (T.isDoadCoverable_iff_fin_cover c _).mp h2
    exact ⟨c, v, b, le_rfl, Or.inr h,
      by simp only [unitNetwork_dimensionVec, Finset.prod_const_one]; exact hN' v'⟩

variable (T) in
/-- Every `unitNetwork 𝕜 T V` is trivially contained in any `N'` with positive dimension vector
(`main.tex` lines 647–648). -/
theorem unitNetwork_triviallyContained (N' : TensorNetwork 𝕜 T' V)
    (hN' : ∀ v' : T'.Vertex, 0 < N'.dimensionVec v') : TriviallyContained (unitNetwork 𝕜 T V) N' :=
  let _ : Fintype L := Fintype.ofEquiv _ T.leafEquiv.symm
  (triviallyContainedBounded_of_unitNetwork hN' (T.trivial_doad_cover T')).triviallyContained

/-- Trivial containment implies `tns N ⊆ tns N'` (`lemma:trivial`, `main.tex` lines 652–656). -/
theorem tns_subset_of_triviallyContained {N : TensorNetwork 𝕜 T V} {N' : TensorNetwork 𝕜 T' V}
    (h : TriviallyContained N N') : tns N ⊆ tns N' := fun t ht ↦
  (mem_tns_iff_flatteningRank_le N' t).mpr fun v' ↦
    let ⟨_, v, b, hcov, hprod⟩ := h v'; (flatteningRank_le_of_doad_cover ht v b hcov).trans hprod

/-- Non-asymptotic scaled containment (`lemma:containment`, `main.tex` lines 658–670; see
`README.md#formalization-notes`): `TriviallyContainedBounded c N N'` implies
`tns (scaleNetwork r N) ⊆ tns (scaleNetwork (r ^ c) N')` for all `r : ℕ`. -/
theorem tns_scaleNetwork_subset_of_triviallyContainedBounded {c : ℕ}
    {N : TensorNetwork 𝕜 T V} {N' : TensorNetwork 𝕜 T' V}
    (h : TriviallyContainedBounded c N N') (r : ℕ) :
    tns (scaleNetwork r N) ⊆ tns (scaleNetwork (r ^ c) N') := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [tns_eq_singleton_zero_of_exists_dimensionVec_eq_zero ⟨T.root, by simp⟩]
    rintro _ rfl; exact zero_mem_tns _
  · intro t ht; rw [mem_tns_iff_flatteningRank_le]; intro v'
    obtain ⟨k, v, useDesc, hkc, hcov, hprod⟩ := h v'
    rw [scaleNetwork_dimensionVec]
    refine (flatteningRank_le_of_doad_cover ht v useDesc hcov).trans (calc
      (∏ i : Fin k, (scaleNetwork r N).dimensionVec (v i))
        = r ^ k * ∏ i : Fin k, N.dimensionVec (v i) := by
          simp [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ r ^ c * N'.dimensionVec v' := Nat.mul_le_mul (Nat.pow_le_pow_right hr hkc) hprod)

end ContainmentLemmas

private theorem isDoadCoverable_or_of_exists_cover {L : Type u} {T T' : FullBinaryTree L}
    {c : ℕ} {v' : T'.Vertex} (h : ∃ (m : ℕ) (S : Fin m → Set L), m ≤ c ∧ (∀ i, S i ∈ T.doadSets) ∧
      (T'.descendantLeaves v' = ⋃ i, S i ∨ T'.antiDescendantLeaves v' = ⋃ i, S i)) :
    T.IsDoadCoverable c (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c (T'.antiDescendantLeaves v') := by
  rcases h with ⟨m, S, hmc, hdoad, hdesc | hanti⟩
  · exact Or.inl ((T.IsDoadCoverable_def c _).mpr ⟨m, hmc, S, hdoad, hdesc⟩)
  · exact Or.inr ((T.IsDoadCoverable_def c _).mpr ⟨m, hmc, S, hdoad, hanti⟩)

/-- Inverse Hackbusch inclusion (`prop:HackbuschInverse1`, `main.tex` lines 430–437):
`tns (scaleNetwork r (trainTrackNetwork 𝕜 (2 ^ k) _ V)) ⊆
  tns (scaleNetwork (r ^ 2) (hierarchicalNetwork 𝕜 k V))`. -/
theorem tns_trainTrack_subset_hierarchical (𝕜 : Type v) [Field 𝕜] (k : ℕ)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] (r : ℕ) :
    tns (scaleNetwork r (trainTrackNetwork 𝕜 (2 ^ k) (Nat.two_pow_pos k) V)) ⊆
      tns (scaleNetwork (r ^ 2) (hierarchicalNetwork 𝕜 k V)) := by
  rw [trainTrackNetwork_def, hierarchicalNetwork_def]
  refine tns_scaleNetwork_subset_of_triviallyContainedBounded
    (triviallyContainedBounded_of_unitNetwork (by simp) ?_) r
  rw [hierarchicalTree_def]
  exact fun v' ↦ isDoadCoverable_or_of_exists_cover (tt_doad_cover_of_isOrderedPlaneTree
    (Nat.two_pow_pos k) (isOrderedPlaneTree_hierarchicalPlaneTree k) v')

/-- Inverse Hackbusch inclusion (`prop:HackbuschInverse2`, `main.tex` lines 439–448):
`tns (scaleNetwork r (hierarchicalNetwork 𝕜 k V)) ⊆
  tns (scaleNetwork (r ^ ((k + 1) / 2)) (trainTrackNetwork 𝕜 (2 ^ k) _ V))`. -/
theorem tns_hierarchical_subset_trainTrack (𝕜 : Type v) [Field 𝕜] (k : ℕ)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] (r : ℕ) :
    tns (scaleNetwork r (hierarchicalNetwork 𝕜 k V)) ⊆
      tns (scaleNetwork (r ^ ((k + 1) / 2)) (trainTrackNetwork 𝕜 (2 ^ k) (Nat.two_pow_pos k) V)) :=
  by
  rw [hierarchicalNetwork_def, trainTrackNetwork_def]
  refine tns_scaleNetwork_subset_of_triviallyContainedBounded
    (triviallyContainedBounded_of_unitNetwork (by simp) ?_) r
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro w
    have hcard : Fintype.card (trainTrackTree (2 ^ 0) (Nat.two_pow_pos 0)).Vertex = 1 := by
      rw [(trainTrackTree (2 ^ 0) (Nat.two_pow_pos 0)).card_vertex_eq, Fintype.card_fin]
    have hw : w = (trainTrackTree (2 ^ 0) (Nat.two_pow_pos 0)).root :=
      @Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp hcard.le) _ _
    rw [hw, (trainTrackTree (2 ^ 0) (Nat.two_pow_pos 0)).antiDescendantLeaves_root]
    exact Or.inr ((hierarchicalTree 0).isDoadCoverable_empty _)
  · exact fun w ↦ isDoadCoverable_or_of_exists_cover (tt_doad_covered_by_hierarchicalTree hk w)

/-! ### 4. Tensor Network Containment Exponents -/

/-- A positive real `E` is a *tensor network exponent* for `𝒯` in `𝒯'` over `𝕜` (`main.tex` lines
679–689) if for all dimension vectors `f`, positive `f'`, and reals `c > E`, some `r₀ : ℕ` gives
`tns (scaleNetwork r ⟨f⟩) ⊆ tns (scaleNetwork ⌊(r : ℝ) ^ c⌋₊ ⟨f'⟩)` for all `V` and `r ≥ r₀`. -/
def IsTensorNetworkExponent (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T T' : FullBinaryTree L) (E : ℝ) : Prop :=
  0 < E ∧ ∀ (f : T.Vertex → ℕ) (f' : T'.Vertex → ℕ), (∀ v', 0 < f' v') → ∀ c : ℝ, E < c →
    ∃ r₀ : ℕ, ∀ (V : L → Type v) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] (r : ℕ), r₀ ≤ r →
      tns (scaleNetwork r (⟨f⟩ : TensorNetwork 𝕜 T V)) ⊆
        tns (scaleNetwork ⌊(r : ℝ) ^ c⌋₊ (⟨f'⟩ : TensorNetwork 𝕜 T' V))

theorem isTensorNetworkExponent_iff (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T T' : FullBinaryTree L) (E : ℝ) :
    IsTensorNetworkExponent 𝕜 T T' E ↔
      0 < E ∧ ∀ (f : T.Vertex → ℕ) (f' : T'.Vertex → ℕ), (∀ v', 0 < f' v') → ∀ c : ℝ, E < c →
        ∃ r₀ : ℕ, ∀ (V : L → Type v) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] (r : ℕ),
          r₀ ≤ r → tns (scaleNetwork r (⟨f⟩ : TensorNetwork 𝕜 T V)) ⊆
            tns (scaleNetwork ⌊(r : ℝ) ^ c⌋₊ (⟨f'⟩ : TensorNetwork 𝕜 T' V)) := by rfl

section ExponentAPI

variable {𝕜 : Type v} [Field 𝕜] {L : Type u} {T T' T'' : FullBinaryTree L}

/-- Every tensor network exponent is strictly positive. -/
theorem IsTensorNetworkExponent.pos {E : ℝ} (h : IsTensorNetworkExponent 𝕜 T T' E) : 0 < E := h.1

/-- Upward monotonicity of tensor network exponents (`E₁ ≤ E₂`). -/
theorem IsTensorNetworkExponent.mono {E₁ E₂ : ℝ} (h : IsTensorNetworkExponent 𝕜 T T' E₁)
    (hle : E₁ ≤ E₂) : IsTensorNetworkExponent 𝕜 T T' E₂ :=
  ⟨lt_of_lt_of_le h.1 hle, fun f f' hf' c hc ↦ h.2 f f' hf' c (lt_of_le_of_lt hle hc)⟩

/-- Natural-exponent specialization: for `c : ℕ` with `E < c`,
`tns (scaleNetwork r ⟨f⟩) ⊆ tns (scaleNetwork (r ^ c) ⟨f'⟩)` for all `r ≥ r₀`. -/
theorem IsTensorNetworkExponent.subset_nat_pow {E : ℝ} (h : IsTensorNetworkExponent 𝕜 T T' E)
    (f : T.Vertex → ℕ) (f' : T'.Vertex → ℕ) (hf' : ∀ v', 0 < f' v') {c : ℕ} (hc : E < (c : ℝ)) :
    ∃ r₀ : ℕ, ∀ (V : L → Type v) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] (r : ℕ),
      r₀ ≤ r → tns (scaleNetwork r (⟨f⟩ : TensorNetwork 𝕜 T V)) ⊆
        tns (scaleNetwork (r ^ c) (⟨f'⟩ : TensorNetwork 𝕜 T' V)) :=
  let ⟨r₀, hr₀⟩ := h.2 f f' hf' (c : ℝ) hc
  ⟨r₀, fun V _ _ r hr ↦ floor_natCast_rpow_natCast r c ▸ hr₀ V r hr⟩

/-- Multiplicative transitivity of tensor network exponents (`rk:transitive`, `main.tex` lines
839–846): exponents `E₁` for `𝒯` in `𝒯'` and `E₂` for `𝒯'` in `𝒯''` yield `E₁ * E₂` for `𝒯` in
`𝒯''`. -/
theorem IsTensorNetworkExponent.mul {E₁ E₂ : ℝ}
    (h₁ : IsTensorNetworkExponent 𝕜 T T' E₁) (h₂ : IsTensorNetworkExponent 𝕜 T' T'' E₂) :
    IsTensorNetworkExponent 𝕜 T T'' (E₁ * E₂) := by
  refine ⟨mul_pos h₁.1 h₂.1, fun f f'' hf'' c hc ↦ ?_⟩
  obtain ⟨c₁, hc₁_gt, hc₁_div⟩ := exists_between ((lt_div_iff₀ h₂.1).mpr hc)
  have hc₁_pos : 0 < c₁ := lt_trans h₁.1 hc₁_gt
  have hc₁_lt : E₂ * c₁ < c := by have := (lt_div_iff₀ h₂.1).mp hc₁_div; linarith
  obtain ⟨c₂, hc₂_gt, hc₂_div⟩ := exists_between ((lt_div_iff₀ hc₁_pos).mpr hc₁_lt)
  have hc₂_pos : 0 < c₂ := lt_trans h₂.1 hc₂_gt
  have hprod_lt : c₁ * c₂ < c := by have := (lt_div_iff₀ hc₁_pos).mp hc₂_div; linarith
  obtain ⟨r₁, hr₁⟩ := h₁.2 f (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) c₁ hc₁_gt
  obtain ⟨r₂, hr₂⟩ := h₂.2 (fun _ ↦ 1) f'' hf'' c₂ hc₂_gt
  obtain ⟨r₃, hr₃_one, hr₃⟩ :=
    exists_rpow_floor_ge_pow_mul (by simpa using hc₁_pos : ((0 : ℕ) : ℝ) < c₁) r₂
  refine ⟨max r₁ r₃, fun V _ _ r hr ↦ ?_⟩
  let R : ℕ := ⌊(r : ℝ) ^ c₁⌋₊
  have hR_ge : r₂ ≤ R := by simpa [R] using hr₃ r (le_trans (le_max_right _ _) hr)
  have hr_one : 1 ≤ r := le_trans hr₃_one (le_trans (le_max_right _ _) hr)
  have hfloor_le : ⌊(R : ℝ) ^ c₂⌋₊ ≤ ⌊(r : ℝ) ^ c⌋₊ := Nat.floor_mono <| calc
    (R : ℝ) ^ c₂ ≤ ((r : ℝ) ^ c₁) ^ c₂ := Real.rpow_le_rpow (Nat.cast_nonneg R)
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg r) c₁)) hc₂_pos.le
    _ = (r : ℝ) ^ (c₁ * c₂) := (Real.rpow_mul (Nat.cast_nonneg r) c₁ c₂).symm
    _ ≤ (r : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr_one) hprod_lt.le
  refine (hr₁ V r (le_trans (le_max_left _ _) hr)).trans ((hr₂ V R hR_ge).trans (tns_mono ?_))
  intro v''; simpa using Nat.mul_le_mul_right (f'' v'') hfloor_le

end ExponentAPI

/-- Any positive DOAD-cover bound `c₀ > 0` for `𝒯'` in `𝒯` is a tensor network exponent (`main.tex`
lines 691–692). -/
theorem isTensorNetworkExponent_of_doad_cover (𝕜 : Type v) [Field 𝕜] {L : Type u}
    {T T' : FullBinaryTree L} {c₀ : ℕ} (hc₀ : 0 < c₀)
    (hcov : ∀ v' : T'.Vertex, T.IsDoadCoverable c₀ (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c₀ (T'.antiDescendantLeaves v')) :
    IsTensorNetworkExponent 𝕜 T T' (c₀ : ℝ) :=
  ⟨Nat.cast_pos.mpr hc₀, fun f f' hf' _ hc ↦
    let ⟨r₀, _, hr₀⟩ := exists_rpow_floor_ge_pow_mul hc ((Finset.univ.sup f) ^ c₀)
    ⟨r₀, fun _ _ _ r hr ↦ tns_scaleNetwork_subset_of_pow_mul_le f f' hf' hcov (hr₀ r hr)⟩⟩

/-- Trivial containment exponent `⌊|L| / 2⌋` for `2 ≤ |L|` (`prop:trivial-exponent`, `main.tex`
lines 706–718). -/
theorem isTensorNetworkExponent_half_card (𝕜 : Type v) [Field 𝕜] {L : Type u} [Fintype L]
    (hL : 2 ≤ Fintype.card L) (T T' : FullBinaryTree L) :
    IsTensorNetworkExponent 𝕜 T T' ((Fintype.card L / 2 : ℕ) : ℝ) :=
  isTensorNetworkExponent_of_doad_cover 𝕜 (by omega) (T.trivial_doad_cover T')

/-- Poset containment exponent `posetExponent T T'` for `2 ≤ |L|` (`thm:exponents-from-poset`,
`main.tex` lines 739–784). -/
theorem isTensorNetworkExponent_posetExponent (𝕜 : Type v) [Field 𝕜] {L : Type u} [Fintype L]
    (hL : 2 ≤ Fintype.card L) (T T' : FullBinaryTree L) :
    IsTensorNetworkExponent 𝕜 T T' (posetExponent T T' : ℝ) :=
  isTensorNetworkExponent_of_doad_cover 𝕜 (one_le_posetExponent hL T T') (posetExponent_covers T T')

private theorem numMaxima_le_card_of_descendant_cover {L : Type u} (T : FullBinaryTree L)
    (P : Finset T.Vertex) {ι : Type*} (K : Finset ι) (u : ι → T.Vertex)
    (hcov : ∀ m ∈ P, ∃ ℓ ∈ T.descendantLeaves m, ∃ i ∈ K, ℓ ∈ T.descendantLeaves (u i) ∧ u i ∈ P) :
    numMaxima P ≤ K.card := by
  classical
  let M := P.filter fun x ↦ ∀ y ∈ P, x ≤ y → x = y
  rw [numMaxima_eq_card_filter P]
  have hex : ∀ m : T.Vertex, m ∈ M → ∃ i ∈ K, u i ≤ m := fun m hm ↦ by
    obtain ⟨hmP, hmax⟩ := Finset.mem_filter.mp hm
    obtain ⟨ℓ, hℓm, i, hiK, hℓu, huiP⟩ := hcov m hmP
    exact (T.le_total_of_ge ((T.mem_descendantLeaves_iff _ _).mp hℓu)
      ((T.mem_descendantLeaves_iff _ _).mp hℓm)).elim (⟨i, hiK, ·⟩)
      fun hm_ui ↦ ⟨i, hiK, (hmax (u i) huiP hm_ui) ▸ le_rfl⟩
  rcases M.eq_empty_or_nonempty with hMe | ⟨m₀, hm₀⟩
  · change M.card ≤ K.card; simp [hMe]
  · let g : T.Vertex → ι := fun m ↦ if hm : m ∈ M then (hex m hm).choose else (hex m₀ hm₀).choose
    have hg : ∀ m (hm : m ∈ M), g m = (hex m hm).choose := fun m hm ↦ by
      dsimp only [g]; split_ifs; rfl
    refine Finset.card_le_card_of_injOn g
      (fun m hm ↦ hg m hm ▸ (hex m hm).choose_spec.1) fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
    rw [hg m₁ hm₁, hg m₂ hm₂] at heq
    exact (T.le_total_of_ge (hex m₁ hm₁).choose_spec.2 (heq ▸ (hex m₂ hm₂).choose_spec.2)).elim
      (fun hle ↦ (Finset.mem_filter.mp hm₁).2 m₂ (Finset.mem_filter.mp hm₂).1 hle)
      (fun hge ↦ ((Finset.mem_filter.mp hm₂).2 m₁ (Finset.mem_filter.mp hm₁).1 hge).symm)

private theorem posetCoverBound_le_of_isDoadCoverable_left {L : Type u} (T : FullBinaryTree L)
    {S : Set L} (hSuniv : S ≠ Set.univ) {k : ℕ} (hcov : T.IsDoadCoverable k S) :
    posetCoverBound T S ≤ k := by
  classical
  obtain ⟨v, useDesc, hS_eq⟩ := (T.isDoadCoverable_iff_fin_cover k S).mp hcov
  obtain ⟨I, hSI, hdisj⟩ := T.exists_disjoint_subcover_of_doad_cover hSuniv v useDesc hS_eq
  let F : Fin k → Set L :=
    fun i ↦ if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)
  change S = ⋃ i ∈ I, F i at hSI
  let J : Finset (Fin k) := I.filter fun i ↦ (F i).Nonempty
  have hJ_le : J.card ≤ k := (Finset.card_le_card (Finset.filter_subset _ I)).trans
    ((Finset.card_le_univ I).trans (Fintype.card_fin k).le)
  have hSJ : S = ⋃ i ∈ J, F i := hSI.trans <| Set.Subset.antisymm
    (Set.iUnion₂_subset fun i hi x hxi ↦ Set.mem_biUnion (Finset.mem_filter.mpr ⟨hi, ⟨x, hxi⟩⟩) hxi)
    (Set.iUnion₂_subset fun i hi ↦ Set.subset_biUnion_of_mem (Finset.mem_filter.mp hi).1)
  have hJ_disj : (J : Set (Fin k)).PairwiseDisjoint F := hdisj.subset (Finset.filter_subset _ I)
  have hF_sub : ∀ i ∈ J, F i ⊆ S := fun i hi ↦ hSJ ▸ Set.subset_biUnion_of_mem hi
  by_cases hall : ∀ i ∈ J, ∃ u : T.Vertex, F i = T.descendantLeaves u
  · let u : Fin k → T.Vertex := fun i ↦ if hi : i ∈ J then (hall i hi).choose else T.root
    have hu_eq : ∀ i (hi : i ∈ J), F i = T.descendantLeaves (u i) := fun i hi ↦ by
      dsimp only [u]; split_ifs; exact (hall i hi).choose_spec
    have hnum := numMaxima_le_card_of_descendant_cover T
      (Finset.univ \ T.ancestorsOfLeaves Sᶜ) J u fun m hm ↦ by
        obtain ⟨ℓ, hℓm⟩ := T.descendantLeaves_nonempty m
        have hℓS : ℓ ∈ S := by_contra fun hns ↦ (Finset.mem_sdiff.mp hm).2
          ((T.mem_ancestorsOfLeaves_iff Sᶜ m).mpr ⟨ℓ, hns, (T.mem_descendantLeaves_iff _ _).mp hℓm⟩)
        obtain ⟨i, hiJ, hℓi⟩ := Set.mem_iUnion₂.mp (hSJ ▸ hℓS)
        refine ⟨ℓ, hℓm, i, hiJ, hu_eq i hiJ ▸ hℓi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [T.mem_ancestorsOfLeaves_iff]; rintro ⟨s, hs, hle⟩
        exact hs (hF_sub i hiJ (hu_eq i hiJ ▸ (T.mem_descendantLeaves_iff _ _).mpr hle))
    rw [posetCoverBound_def]; exact (min_le_of_left_le (min_le_right _ _)).trans (hnum.trans hJ_le)
  · push Not at hall; rcases hall with ⟨i₀, hi₀J, hni₀⟩
    have hi₀_anti : F i₀ = T.antiDescendantLeaves (v i₀) := by
      cases h : useDesc i₀
      · simp [F, h]
      · exact False.elim (hni₀ (v i₀) (by simp [F, h]))
    have herase_desc : ∀ i ∈ J.erase i₀, ∃ u : T.Vertex, F i = T.descendantLeaves u := by
      intro i hi; obtain ⟨hne, hiJ⟩ := Finset.mem_erase.mp hi
      cases h : useDesc i
      · exfalso
        have hdisj_i : Disjoint (T.antiDescendantLeaves (v i₀)) (T.antiDescendantLeaves (v i)) := by
          have hd : Disjoint (F i₀) (F i) := hJ_disj hi₀J hiJ hne.symm
          rw [hi₀_anti] at hd; simpa [F, h] using hd
        have huniv : T.descendantLeaves (v i₀) ∪ T.descendantLeaves (v i) = Set.univ := by
          ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; by_contra hnx; push Not at hnx
          exact Set.disjoint_left.mp hdisj_i
            (T.antiDescendantLeaves_def _ ▸ hnx.1 : x ∈ T.antiDescendantLeaves (v i₀))
            (T.antiDescendantLeaves_def _ ▸ hnx.2 : x ∈ T.antiDescendantLeaves (v i))
        rcases T.disjoint_or_subset_descendantLeaves (v i₀) (v i) with hdd | hsub1 | hsub2
        · refine hni₀ (v i) ?_; rw [hi₀_anti, T.antiDescendantLeaves_def]; ext x
          exact ⟨fun hx ↦ (huniv.symm.subset trivial : x ∈ _).resolve_left hx,
            fun hx hx0 ↦ Set.disjoint_left.mp hdd hx0 hx⟩
        · have hv_univ : T.descendantLeaves (v i) = Set.univ := by
            simpa [Set.union_eq_right.mpr hsub1] using huniv
          have hne_Fi := (Finset.mem_filter.mp hiJ).2; simp [F, h, T.antiDescendantLeaves_def,
            hv_univ] at hne_Fi
        · have hv0_univ : T.descendantLeaves (v i₀) = Set.univ := by
            simpa [Set.union_eq_left.mpr hsub2] using huniv
          have hne_Fi0 := (Finset.mem_filter.mp hi₀J).2; simp [hi₀_anti, T.antiDescendantLeaves_def,
            hv0_univ] at hne_Fi0
      · exact ⟨v i, by simp [F, h]⟩
    let u : Fin k → T.Vertex :=
      fun i ↦ if hi : i ∈ J.erase i₀ then (herase_desc i hi).choose else T.root
    have hu_eq : ∀ i (hi : i ∈ J.erase i₀), F i = T.descendantLeaves (u i) := fun i hi ↦ by
      dsimp only [u]; split_ifs; exact (herase_desc i hi).choose_spec
    have hSc_ne : Sᶜ.Nonempty := Set.nonempty_compl.mpr hSuniv
    have hw₀_le : T.lca Sᶜ ≤ v i₀ := (T.lca_le_iff hSc_ne (v i₀)).mpr fun s hs ↦ by_contra
      fun hns ↦ hs (hF_sub i₀ hi₀J (by simp [hi₀_anti, T.antiDescendantLeaves_def, hns]))
    have hnum := numMaxima_le_card_of_descendant_cover T
      (T.descendantsBelow (T.lca Sᶜ) \ T.ancestorsOfLeaves Sᶜ) (J.erase i₀) u fun m hm ↦ by
        obtain ⟨hm_w₀, hm_nS⟩ := Finset.mem_sdiff.mp hm
        have hmw₀ := (T.mem_descendantsBelow_iff _ m).mp hm_w₀
        obtain ⟨ℓ, hℓm⟩ := T.descendantLeaves_nonempty m
        have hℓm_le := (T.mem_descendantLeaves_iff _ _).mp hℓm
        have hℓS : ℓ ∈ S := by_contra fun hns ↦
          hm_nS ((T.mem_ancestorsOfLeaves_iff Sᶜ m).mpr ⟨ℓ, hns, hℓm_le⟩)
        have hℓ_not_i₀ : ℓ ∉ F i₀ := by
          rw [hi₀_anti, T.mem_antiDescendantLeaves_iff, not_not]
          exact le_trans hℓm_le (le_trans hmw₀ hw₀_le)
        obtain ⟨i, hiJ, hℓi⟩ := Set.mem_iUnion₂.mp (hSJ ▸ hℓS)
        have hiE : i ∈ J.erase i₀ := Finset.mem_erase.mpr ⟨fun heq ↦ hℓ_not_i₀ (heq ▸ hℓi), hiJ⟩
        have hℓu : ℓ ∈ T.descendantLeaves (u i) := hu_eq i hiE ▸ hℓi
        have hui_w₀ : u i ≤ T.lca Sᶜ := (T.le_total_of_ge ((T.mem_descendantLeaves_iff _ _).mp hℓu)
          (le_trans hℓm_le hmw₀)).elim id fun hge ↦ let ⟨z, hz⟩ := hSc_ne; False.elim (hz
            (hF_sub i hiJ (hu_eq i hiE ▸ T.descendantLeaves_mono hge
              (T.subset_descendantLeaves_lca Sᶜ hz))))
        refine ⟨ℓ, hℓm, i, hiE, hℓu, Finset.mem_sdiff.mpr
          ⟨(T.mem_descendantsBelow_iff _ (u i)).mpr hui_w₀, ?_⟩⟩
        rw [T.mem_ancestorsOfLeaves_iff]; rintro ⟨s, hs, hsu⟩
        exact hs (hF_sub i hiJ (hu_eq i hiE ▸ (T.mem_descendantLeaves_iff _ _).mpr hsu))
    have hcard_erase := Finset.card_erase_add_one hi₀J
    rw [posetCoverBound_def]; exact (min_le_of_right_le (min_le_left _ _)).trans (by omega)

/-- Exactness of `posetCoverBound` (`thm:exponents-from-poset`, `main.tex` lines 743–783): for
nontrivial `S ⊆ L` (`S.Nonempty`, `S ≠ Set.univ`), `k`-DOAD coverability of `S` or `Sᶜ` gives
`posetCoverBound T S ≤ k`. -/
theorem posetCoverBound_le_of_isDoadCoverable {L : Type u} (T : FullBinaryTree L) {S : Set L}
    (hSne : S.Nonempty) (hSuniv : S ≠ Set.univ) {k : ℕ}
    (hcov : T.IsDoadCoverable k S ∨ T.IsDoadCoverable k Sᶜ) : posetCoverBound T S ≤ k := by
  rcases hcov with hS | hSc
  · exact posetCoverBound_le_of_isDoadCoverable_left T hSuniv hS
  · rw [← posetCoverBound_compl T S]; refine posetCoverBound_le_of_isDoadCoverable_left T ?_ hSc
    intro hc; obtain ⟨x, hx⟩ := hSne; exact (hc ▸ trivial : x ∈ Sᶜ) hx

/-- Minimality of `posetExponent T T'` among uniform DOAD-covering bounds. -/
theorem posetExponent_le_of_doad_covers {L : Type u} (T T' : FullBinaryTree L) {k : ℕ}
    (hcov : ∀ v' : T'.Vertex, T.IsDoadCoverable k (T'.descendantLeaves v') ∨
      T.IsDoadCoverable k (T'.antiDescendantLeaves v')) : posetExponent T T' ≤ k := by
  rw [posetExponent_def, Finset.sup_le_iff]; intro v' hv'
  exact posetCoverBound_le_of_isDoadCoverable T (T'.descendantLeaves_nonempty v')
    (T'.descendantLeaves_ne_univ_of_ne_root (Finset.mem_filter.mp hv').2)
    (by simpa [T'.antiDescendantLeaves_def] using hcov v')

/-- Symmetric leaf-height containment exponent `1 + symmetricHeightMax n P hP` for `P` in
`trainTrackTree n hn` (`cor:exponent-via-heights-symmetric`, `main.tex` lines 1042–1057). -/
theorem isTensorNetworkExponent_one_add_symmetricHeightMax (𝕜 : Type v) [Field 𝕜] {n : ℕ}
    (hn : 0 < n) {P : BinaryTreeShape (Fin n)} (hP : IsOrderedPlaneTree n P) :
    IsTensorNetworkExponent 𝕜 (planeToFullBinaryTree P hP.isPlaneTreeOn) (trainTrackTree n hn)
      ((1 + symmetricHeightMax n P hP : ℕ) : ℝ) :=
  isTensorNetworkExponent_of_doad_cover 𝕜 (by omega)
    (fun w ↦ isDoadCoverable_or_of_exists_cover (tt_doad_covered_via_symmetric_heights hn P hP w))

/-- Hierarchical-to-train-track containment exponent `(k + 1) / 2` (`= ⌈k / 2⌉`) for `1 ≤ k`
(`main.tex` lines 1059–1072). -/
theorem isTensorNetworkExponent_hierarchical_trainTrack (𝕜 : Type v) [Field 𝕜] {k : ℕ}
    (hk : 1 ≤ k) : IsTensorNetworkExponent 𝕜 (hierarchicalTree k)
      (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)) (((k + 1) / 2 : ℕ) : ℝ) :=
  isTensorNetworkExponent_of_doad_cover 𝕜 (by omega)
    (fun w ↦ isDoadCoverable_or_of_exists_cover (tt_doad_covered_by_hierarchicalTree hk w))

/-- Train-track containment exponent `2` for `trainTrackTree n hn` in any ordered plane tree `P`
(`thm:TT-exponent-2`, `main.tex` lines 1079–1082, 1097–1102). -/
theorem isTensorNetworkExponent_trainTrack_two (𝕜 : Type v) [Field 𝕜] {n : ℕ} (hn : 0 < n)
    {P : BinaryTreeShape (Fin n)} (hP : IsOrderedPlaneTree n P) :
    IsTensorNetworkExponent 𝕜 (trainTrackTree n hn)
      (planeToFullBinaryTree P hP.isPlaneTreeOn) 2 := by
  simpa using isTensorNetworkExponent_of_doad_cover 𝕜 (by decide : 0 < 2)
    (fun v ↦ isDoadCoverable_or_of_exists_cover (tt_doad_cover_of_isOrderedPlaneTree hn hP v))

/-- General ordered plane tree comparison exponent `2 + 2 * symmetricHeightMax n P hP` for `P` in
`P'` (`cor:exponent-plane-general`, `main.tex` lines 1087–1095). -/
theorem isTensorNetworkExponent_two_add_two_mul_symmetricHeightMax (𝕜 : Type v) [Field 𝕜] {n : ℕ}
    (hn : 0 < n) {P P' : BinaryTreeShape (Fin n)} (hP : IsOrderedPlaneTree n P)
    (hP' : IsOrderedPlaneTree n P') :
    IsTensorNetworkExponent 𝕜 (planeToFullBinaryTree P hP.isPlaneTreeOn)
      (planeToFullBinaryTree P' hP'.isPlaneTreeOn)
      ((2 + 2 * symmetricHeightMax n P hP : ℕ) : ℝ) := by
  have hmul := (isTensorNetworkExponent_one_add_symmetricHeightMax 𝕜 hn hP).mul
    (isTensorNetworkExponent_trainTrack_two 𝕜 hn hP')
  have heq : ((2 + 2 * symmetricHeightMax n P hP : ℕ) : ℝ) =
      ((1 + symmetricHeightMax n P hP : ℕ) : ℝ) * 2 := by push_cast; ring
  rwa [heq]

/-- Any feasible solution to `(IP(𝒯, 𝒯'))` with `0 < c` yields a tensor network exponent `(c : ℝ)`
(`main.tex` lines 1394–1395). -/
theorem IPSolution.isTensorNetworkExponent (𝕜 : Type v) [Field 𝕜] {L : Type u}
    {T T' : FullBinaryTree L} {c : ℕ} (sol : IPSolution T T' c) (hc : 0 < c) :
    IsTensorNetworkExponent 𝕜 T T' (c : ℝ) :=
  isTensorNetworkExponent_of_doad_cover 𝕜 hc (sol.doad_cover hc)

/-- Whenever `3 ≤ |L|`, any feasible solution to `(IP(𝒯, 𝒯'))` at objective value `c` yields a
tensor network exponent `(c : ℝ)` (`main.tex` lines 1394–1395). -/
theorem IPSolution.isTensorNetworkExponent_of_three_le_card (𝕜 : Type v) [Field 𝕜] {L : Type u}
    [Fintype L] (hL : 3 ≤ Fintype.card L) {T T' : FullBinaryTree L} {c : ℕ}
    (sol : IPSolution T T' c) : IsTensorNetworkExponent 𝕜 T T' (c : ℝ) :=
  sol.isTensorNetworkExponent 𝕜 (sol.pos_of_three_le_card hL)

end Papers.arxiv_2601_19805
