module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.MinimalSets

/-!
# Weighted Subsequences and Weighted Davenport Constant

Formalizes $\Psi$-weighted subsequence images $\Psi(V)$, $\Psi$-weighted zero-sum-free
sequences, and the $\Psi$-weighted Davenport constant $\mathrm{D}_{\Psi}(G) \in \mathbb{N}_\infty$
for arbitrary (possibly infinite) additive abelian groups $F, G$ and weight sets
$\Psi \subseteq \mathrm{Hom}(F, G)$. All declarations are isolated inside
`Papers.arxiv_2607_02132`.

## Main declarations

* **Weighted subsequence images $\Psi(V)$ and zero-sum-freeness**: `weightedImages`,
  `weightedImages_def`, `mem_weightedImages`, `card_eq_of_mem_weightedImages`,
  `weightedImages_mono`, `weightedImages_zero`, `weightedImages_singleton`, `weightedImages_add`,
  `weightedImages_singleton_id`, `IsWeightedZeroSumFree`, `isWeightedZeroSumFree_def`,
  `isWeightedZeroSumFree_iff`, `isWeightedZeroSumFree_zero`, `IsWeightedZeroSumFree.of_le`,
  `IsWeightedZeroSumFree.anti_weights`,
  `iUnion_weightedImages_inter_zeroSumSubmonoid_eq_singleton_zero_iff`,
  `not_isWeightedZeroSumFree_iff`, `not_isWeightedZeroSumFree_ofFn_iff`,
  `isWeightedZeroSumFree_singleton_id_iff`.
* **$\Psi$-weighted Davenport constant $\mathrm{D}_{\Psi}(G)$**: `weightedDavenportConstant`,
  `weightedDavenportConstant_def`, `weightedDavenportConstant_eq_universalZeroSumInvariant`,
  `one_le_weightedDavenportConstant`, `weightedDavenportConstant_pos`,
  `not_isWeightedZeroSumFree_of_card_le`,
  `not_isWeightedZeroSumFree_of_weightedDavenportConstant_le`,
  `forall_card_not_isWeightedZeroSumFree_iff_ofFn`, `weightedDavenportConstant_le_natCast_iff`,
  `weightedDavenportConstant_le_natCast_iff_ofFn`, `lt_weightedDavenportConstant_iff`,
  `lt_weightedDavenportConstant_iff_ofFn`, `weightedDavenportConstant_eq_natCast_iff`,
  `weightedDavenportConstant_eq_natCast_iff_ofFn`, `weightedDavenportConstant_eq_top_iff`,
  `weightedDavenportConstant_anti`, `weightedDavenportConstant_empty`,
  `weightedDavenportConstant_eq_one_of_zero_mem`, `weightedDavenportConstant_singleton_zero`,
  `weightedDavenportConstant_singleton_id`.

## Source correspondence

Section 2 (`Notation` and Definition 2.3) of
`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`):
* $\Psi$-subsequences $\Psi(V)$ and $\Psi$-weighted zero-sum-free sequences —
  `weightedImages`, `IsWeightedZeroSumFree`,
  `iUnion_weightedImages_inter_zeroSumSubmonoid_eq_singleton_zero_iff`,
  `isWeightedZeroSumFree_singleton_id_iff`.
* Weighted Davenport constant $\mathrm{D}_{\Psi}(G)$ — `weightedDavenportConstant`,
  `weightedDavenportConstant_eq_universalZeroSumInvariant`,
  `weightedDavenportConstant_singleton_id`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup
open scoped Pointwise

/-! ### 1. $\Psi$-weighted subsequences and $\Psi$-weighted zero-sum-free sequences -/

section WeightedZeroSum

variable {F G : Type*} [AddCommMonoid F] [AddCommMonoid G]

/-- For a weight set $\Psi \subseteq \mathrm{Hom}(F, G)$ and a multiset $V \in \mathcal{F}(F)$,
`weightedImages Ψ V` (denoted $\Psi(V)$) is the set of multisets
$\psi_1(a_1) \cdots \psi_k(a_k) \in \mathcal{F}(G)$ obtained by ordering $V = a_1 \cdots a_k$ and
applying weights $\psi_1, \dots, \psi_k \in \Psi$ termwise. -/
def weightedImages (Ψ : Set (F →+ G)) (V : Multiset F) : Set (Multiset G) :=
  {L | ∃ (k : ℕ) (a : Fin k → F) (ψ : Fin k → F →+ G),
    (∀ i, ψ i ∈ Ψ) ∧ ofFn a = V ∧ L = ofFn (fun i ↦ ψ i (a i))}

theorem weightedImages_def (Ψ : Set (F →+ G)) (V : Multiset F) :
    weightedImages Ψ V =
      {L | ∃ (k : ℕ) (a : Fin k → F) (ψ : Fin k → F →+ G),
        (∀ i, ψ i ∈ Ψ) ∧ ofFn a = V ∧ L = ofFn (fun i ↦ ψ i (a i))} := by rfl

@[simp, grind =]
theorem mem_weightedImages {Ψ : Set (F →+ G)} {V : Multiset F} {L : Multiset G} :
    L ∈ weightedImages Ψ V ↔
      ∃ (k : ℕ) (a : Fin k → F) (ψ : Fin k → F →+ G),
        (∀ i, ψ i ∈ Ψ) ∧ ofFn a = V ∧ L = ofFn (fun i ↦ ψ i (a i)) := by rfl

/-- Every $\Psi$-weighted image of $V$ has the same cardinality as $V$. -/
theorem card_eq_of_mem_weightedImages {Ψ : Set (F →+ G)} {V : Multiset F} {L : Multiset G}
    (hL : L ∈ weightedImages Ψ V) : L.card = V.card := by
  rw [mem_weightedImages] at hL; obtain ⟨_, _, _, _, rfl, rfl⟩ := hL; simp

/-- Monotonicity of $\Psi(V)$ with respect to enlarging the weight set $\Psi$. -/
theorem weightedImages_mono {Ψ₁ Ψ₂ : Set (F →+ G)} (h : Ψ₁ ⊆ Ψ₂) (V : Multiset F) :
    weightedImages Ψ₁ V ⊆ weightedImages Ψ₂ V :=
  fun _ ⟨k, a, ψ, hψ, ha, hL⟩ ↦ ⟨k, a, ψ, fun i ↦ h (hψ i), ha, hL⟩

/-- The $\Psi$-weighted images of the empty multiset form $\{0\}$ unconditionally. -/
@[simp]
theorem weightedImages_zero (Ψ : Set (F →+ G)) : weightedImages Ψ (0 : Multiset F) = {0} := by
  ext L
  simp only [mem_weightedImages, Set.mem_singleton_iff]
  refine ⟨fun hL ↦ ?_, fun hL ↦ hL ▸ ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0,
    ofFn_zero _, (ofFn_zero _).symm⟩⟩
  have hc := card_eq_of_mem_weightedImages (mem_weightedImages.mpr hL)
  rwa [Multiset.card_zero, Multiset.card_eq_zero] at hc

/-- The $\Psi$-weighted images of a singleton $\{x\}$ are the singletons $\{\psi(x)\}$ for
$\psi \in \Psi$. -/
@[simp]
theorem weightedImages_singleton (Ψ : Set (F →+ G)) (x : F) :
    weightedImages Ψ ({x} : Multiset F) = (fun ψ : F →+ G ↦ ({ψ x} : Multiset G)) '' Ψ := by
  ext L
  simp only [mem_weightedImages, Set.mem_image]
  refine ⟨?_, fun ⟨ψ₀, hψ₀, hL⟩ ↦
    hL ▸ ⟨1, fun _ ↦ x, fun _ ↦ ψ₀, fun _ ↦ hψ₀, by simp, by simp⟩⟩
  rintro ⟨k, a, ψ, hψ, ha, rfl⟩
  have hk : k = 1 := by simpa using congrArg Multiset.card ha
  subst hk
  have ha0 : a 0 = x := Multiset.singleton_inj.mp (by simpa using ha)
  exact ⟨ψ 0, hψ 0, by simp [ha0]⟩

/-- Additivity of $\Psi$-weighted images under multiset concatenation:
$\Psi(V_1 + V_2) = \Psi(V_1) + \Psi(V_2)$. -/
theorem weightedImages_add (Ψ : Set (F →+ G)) (V₁ V₂ : Multiset F) :
    weightedImages Ψ (V₁ + V₂) = weightedImages Ψ V₁ + weightedImages Ψ V₂ := by
  ext L
  simp only [Set.mem_add, mem_weightedImages]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, a, ψ, hψ, ha, rfl⟩
    obtain ⟨S₁, hS₁⟩ := le_ofFn_iff.mp (ha ▸ Multiset.le_add_right V₁ V₂)
    let S₂ : Finset (Fin k) := S₁ᶜ
    have huniv : (Finset.univ : Finset (Fin k)).val = S₁.val + S₂.val :=
      (congrArg Finset.val (show S₁.disjUnion S₂ disjoint_compl_right = Finset.univ by
        ext i; by_cases hi : i ∈ S₁ <;> simp [S₂])).symm
    have hS₂ : S₂.val.map a = V₂ := by
      have hsum : S₁.val.map a + S₂.val.map a = V₁ + V₂ := by
        rw [← Multiset.map_add, ← huniv, ← ofFn_eq_univ_val_map, ha]
      rw [hS₁] at hsum
      exact add_left_cancel hsum
    refine ⟨S₁.val.map (fun i ↦ ψ i (a i)), ?_, S₂.val.map (fun i ↦ ψ i (a i)), ?_, ?_⟩
    · exact ⟨S₁.card, fun j ↦ a (S₁.equivFin.symm j), fun j ↦ ψ (S₁.equivFin.symm j),
        fun _ ↦ hψ _, by rw [← finset_val_map_eq_ofFn_equivFin, hS₁],
        finset_val_map_eq_ofFn_equivFin S₁ _⟩
    · exact ⟨S₂.card, fun j ↦ a (S₂.equivFin.symm j), fun j ↦ ψ (S₂.equivFin.symm j),
        fun _ ↦ hψ _, by rw [← finset_val_map_eq_ofFn_equivFin, hS₂],
        finset_val_map_eq_ofFn_equivFin S₂ _⟩
    · rw [ofFn_eq_univ_val_map, huniv, Multiset.map_add]
  · rintro ⟨_, ⟨k₁, a₁, ψ₁, hψ₁, rfl, rfl⟩, _, ⟨k₂, a₂, ψ₂, hψ₂, rfl, rfl⟩, rfl⟩
    refine ⟨k₁ + k₂, Sum.elim a₁ a₂ ∘ finSumFinEquiv.symm, Sum.elim ψ₁ ψ₂ ∘ finSumFinEquiv.symm,
      fun i ↦ ?_, ofFn_sum_elim_finSumFinEquiv a₁ a₂, ?_⟩
    · simp only [Function.comp_apply]
      rcases finSumFinEquiv.symm i with j₁ | j₂
      · exact hψ₁ j₁
      · exact hψ₂ j₂
    · have hfn : (fun i ↦ ((Sum.elim ψ₁ ψ₂ ∘ finSumFinEquiv.symm) i)
          ((Sum.elim a₁ a₂ ∘ finSumFinEquiv.symm) i)) =
          Sum.elim (fun i ↦ ψ₁ i (a₁ i)) (fun i ↦ ψ₂ i (a₂ i)) ∘ finSumFinEquiv.symm := by
        ext i
        simp only [Function.comp_apply]
        rcases finSumFinEquiv.symm i with j₁ | j₂ <;> rfl
      rw [hfn, ofFn_sum_elim_finSumFinEquiv]

/-- For the singleton weight set $\{\mathrm{id}_G\}$, $\Psi(V) = \{V\}$. -/
@[simp]
theorem weightedImages_singleton_id (V : Multiset G) :
    weightedImages {AddMonoidHom.id G} V = {V} := by
  ext L
  simp only [mem_weightedImages, Set.mem_singleton_iff]
  refine ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨k, a, ψ, hψ, rfl, rfl⟩
    exact congrArg ofFn (funext fun i ↦ by rw [hψ i]; rfl)
  · subst hL
    obtain ⟨a, ha⟩ := exists_ofFn_eq_of_card_eq (T := L) rfl
    exact ⟨L.card, a, fun _ ↦ AddMonoidHom.id G, fun _ ↦ rfl, ha, ha.symm⟩

/-- A multiset $T \in \mathcal{F}(F)$ is *$\Psi$-weighted zero-sum-free* if no nonempty
$\Psi$-subsequence of $T$ sums to $0_G$, i.e., every zero-sum $L \in \Psi(V)$ with $V \le T$ is
the empty multiset $0$. -/
def IsWeightedZeroSumFree (Ψ : Set (F →+ G)) (T : Multiset F) : Prop :=
  ∀ V ≤ T, ∀ L ∈ weightedImages Ψ V, IsZeroSum L → L = 0

theorem isWeightedZeroSumFree_def (Ψ : Set (F →+ G)) (T : Multiset F) :
    IsWeightedZeroSumFree Ψ T =
      (∀ V ≤ T, ∀ L ∈ weightedImages Ψ V, IsZeroSum L → L = 0) := by rfl

@[grind =]
theorem isWeightedZeroSumFree_iff {Ψ : Set (F →+ G)} {T : Multiset F} :
    IsWeightedZeroSumFree Ψ T ↔
      ∀ V ≤ T, ∀ L ∈ weightedImages Ψ V, IsZeroSum L → L = 0 := by rfl

@[simp]
theorem isWeightedZeroSumFree_zero (Ψ : Set (F →+ G)) :
    IsWeightedZeroSumFree Ψ (0 : Multiset F) := by
  rw [isWeightedZeroSumFree_iff]
  intro V hV L hL _
  rwa [nonpos_iff_eq_zero.mp hV, weightedImages_zero, Set.mem_singleton_iff] at hL

/-- Submultiset heredity for `IsWeightedZeroSumFree`. -/
theorem IsWeightedZeroSumFree.of_le {Ψ : Set (F →+ G)} {S T : Multiset F}
    (hT : IsWeightedZeroSumFree Ψ T) (hST : S ≤ T) : IsWeightedZeroSumFree Ψ S := by
  rw [isWeightedZeroSumFree_iff] at hT ⊢
  exact fun V hVS L hL h0 ↦ hT V (hVS.trans hST) L hL h0

/-- Antitonicity in the weight set: if $\Psi_1 \subseteq \Psi_2$ and $T$ is $\Psi_2$-weighted
zero-sum-free, then $T$ is $\Psi_1$-weighted zero-sum-free. -/
theorem IsWeightedZeroSumFree.anti_weights {Ψ₁ Ψ₂ : Set (F →+ G)} {T : Multiset F}
    (hΨ : Ψ₁ ⊆ Ψ₂) (hT : IsWeightedZeroSumFree Ψ₂ T) : IsWeightedZeroSumFree Ψ₁ T := by
  rw [isWeightedZeroSumFree_iff] at hT ⊢
  exact fun V hVT L hL h0 ↦ hT V hVT L (weightedImages_mono hΨ V hL) h0

/-- Set-theoretic formulation of $\Psi$-weighted zero-sum-freeness:
$\bigl(\bigcup_{V \le T} \Psi(V)\bigr) \cap \mathcal{B}(G) = \{0\}$ if and only if $T$ is
$\Psi$-weighted zero-sum-free. -/
theorem iUnion_weightedImages_inter_zeroSumSubmonoid_eq_singleton_zero_iff
    {Ψ : Set (F →+ G)} {T : Multiset F} :
    (⋃ V ∈ {V | V ≤ T}, weightedImages Ψ V) ∩
        (zeroSumSubmonoid G : Set (Multiset G)) = {0} ↔
      IsWeightedZeroSumFree Ψ T := by
  rw [Set.Subset.antisymm_iff]
  have hzero_mem : ({0} : Set (Multiset G)) ⊆
      (⋃ V ∈ {V | V ≤ T}, weightedImages Ψ V) ∩
        (zeroSumSubmonoid G : Set (Multiset G)) := by
    rw [Set.singleton_subset_iff]
    exact ⟨Set.mem_iUnion₂.mpr ⟨0, Multiset.zero_le T, by simp⟩, zero_mem _⟩
  refine ⟨fun ⟨hsub, _⟩ ↦ isWeightedZeroSumFree_iff.mpr fun V hVT L hL h0 ↦ ?_,
    fun hfree ↦ ⟨fun L ⟨hU, hB⟩ ↦ ?_, hzero_mem⟩⟩
  · exact Set.mem_singleton_iff.mp (hsub ⟨Set.mem_iUnion₂.mpr ⟨V, hVT, hL⟩,
      mem_zeroSumSubmonoid.mpr (isZeroSum_iff.mp h0)⟩)
  · obtain ⟨V, hVT, hLV⟩ := Set.mem_iUnion₂.mp hU
    exact Set.mem_singleton_iff.mpr (isWeightedZeroSumFree_iff.mp hfree V hVT L hLV
      (isZeroSum_iff.mpr (mem_zeroSumSubmonoid.mp hB)))

/-- Explicit tuple witness characterization of `¬ IsWeightedZeroSumFree Ψ T`: there exists a
nonempty submultiset $a_1 \cdots a_k \le T$ ($k > 0$) and weights $\psi_1, \dots, \psi_k \in \Psi$
such that $\sum_{i=1}^k \psi_i(a_i) = 0$. -/
theorem not_isWeightedZeroSumFree_iff {Ψ : Set (F →+ G)} {T : Multiset F} :
    ¬ IsWeightedZeroSumFree Ψ T ↔
      ∃ k : ℕ, 0 < k ∧ ∃ (a : Fin k → F) (ψ : Fin k → F →+ G),
        ofFn a ≤ T ∧ (∀ i, ψ i ∈ Ψ) ∧ ∑ i, ψ i (a i) = 0 := by
  rw [isWeightedZeroSumFree_iff]
  push Not
  refine ⟨?_, ?_⟩
  · rintro ⟨V, hVT, L, hLV, h0, hne⟩
    rw [mem_weightedImages] at hLV
    obtain ⟨k, a, ψ, hψ, rfl, rfl⟩ := hLV
    have hk : 0 < k := by simpa using Multiset.card_pos.mpr hne
    exact ⟨k, hk, a, ψ, hVT, hψ, by simpa using h0⟩
  · rintro ⟨k, hk, a, ψ, haT, hψ, hsum⟩
    refine ⟨ofFn a, haT, ofFn (fun i ↦ ψ i (a i)),
      mem_weightedImages.mpr ⟨k, a, ψ, hψ, rfl, rfl⟩, by simp [hsum], fun h0 ↦ ?_⟩
    have hc := congrArg Multiset.card h0
    simp only [card_ofFn, Multiset.card_zero] at hc
    omega

/-- Index-subset characterization of `¬ IsWeightedZeroSumFree Ψ (ofFn x)` for a tuple
`x : Fin n → F`. -/
theorem not_isWeightedZeroSumFree_ofFn_iff {Ψ : Set (F →+ G)} {n : ℕ} {x : Fin n → F} :
    ¬ IsWeightedZeroSumFree Ψ (ofFn x) ↔
      ∃ I : Finset (Fin n), I.Nonempty ∧ ∃ ψ : Fin n → F →+ G,
        (∀ i ∈ I, ψ i ∈ Ψ) ∧ ∑ i ∈ I, ψ i (x i) = 0 := by
  classical
  rw [not_isWeightedZeroSumFree_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, a, ψ₀, ha, hψ₀, hsum⟩
    obtain ⟨I, hI⟩ := le_ofFn_iff.mp ha
    have hIcard : I.card = k := by simpa using congrArg Multiset.card hI
    have hIne : I.Nonempty := Finset.card_pos.mp (hIcard.symm ▸ hk)
    let eI : Fin k ≃ I := (finCongr hIcard.symm).trans I.equivFin.symm
    have hofFn_eq : ofFn (fun j : Fin k ↦ x (eI j)) = ofFn a := by
      have h1 := finset_val_map_eq_ofFn_equivFin I x
      have h2 : ofFn (fun j : Fin k ↦ x (eI j)) =
          ofFn (fun j : Fin I.card ↦ x (I.equivFin.symm j)) := by subst hIcard; rfl
      rw [h2, ← h1, hI]
    obtain ⟨σ, hσ⟩ := exists_perm_of_ofFn_eq hofFn_eq.symm
    let e : Fin k ≃ I := σ.trans eI
    have hxe : ∀ j : Fin k, x (e j) = a j := fun j ↦ congrFun hσ j
    let ψ : Fin n → F →+ G := fun i ↦ if hi : i ∈ I then ψ₀ (e.symm ⟨i, hi⟩) else 0
    refine ⟨I, hIne, ψ, fun i hi ↦ by simp [ψ, hi, hψ₀], ?_⟩
    rw [← Finset.sum_coe_sort I (fun i ↦ ψ i (x i)), ← e.sum_comp]
    have hterm : ∀ j : Fin k, ψ (e j).1 (x (e j).1) = ψ₀ j (a j) := fun j ↦ by
      simp [ψ, (e j).2, hxe j]
    simpa [hterm] using hsum
  · rintro ⟨I, hIne, ψ, hψ, hsum⟩
    let eI : Fin I.card ≃ I := I.equivFin.symm
    refine ⟨I.card, Finset.card_pos.mpr hIne, fun j ↦ x (eI j), fun j ↦ ψ (eI j), ?_,
      fun j ↦ hψ (eI j).1 (eI j).2, ?_⟩
    · exact finset_val_map_eq_ofFn_equivFin I x ▸ le_ofFn_iff.mpr ⟨I, rfl⟩
    · have hsum_attach := (Finset.sum_coe_sort I (fun i ↦ ψ i (x i))).symm
      rw [← eI.sum_comp] at hsum_attach
      exact hsum_attach.symm.trans hsum

/-- When $F = G$ and $\Psi = \{\mathrm{id}_G\}$, $\Psi$-weighted zero-sum-freeness coincides with
ordinary zero-sum-freeness. -/
@[simp]
theorem isWeightedZeroSumFree_singleton_id_iff {T : Multiset G} :
    IsWeightedZeroSumFree {AddMonoidHom.id G} T ↔ IsZeroSumFreeSeq T := by
  simp only [isWeightedZeroSumFree_iff, weightedImages_singleton_id, Set.mem_singleton_iff,
    forall_eq, isZeroSum_iff, isZeroSumFreeSeq_iff]
  exact ⟨fun h U hUT hUne hU0 ↦ hUne (h U hUT hU0),
    fun h U hUT hU0 ↦ by_contra fun hUne ↦ h U hUT hUne hU0⟩

end WeightedZeroSum

/-! ### 2. The $\Psi$-weighted Davenport constant $\mathrm{D}_{\Psi}(G)$ -/

section WeightedDavenport

variable {F G : Type*} [AddCommGroup F] [AddCommGroup G]

/-- The *$\Psi$-weighted Davenport constant* $\mathrm{D}_{\Psi}(G) \in \mathbb{N}_\infty$: the
least positive integer $\ell \ge 1$ such that every multiset over $F$ of cardinality $\ell$ is not
$\Psi$-weighted zero-sum-free (equal to $\top$ when no such positive integer exists). -/
noncomputable def weightedDavenportConstant (Ψ : Set (F →+ G)) : ℕ∞ :=
  sInf {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
    ∀ T : Multiset F, T.card = n → ¬ IsWeightedZeroSumFree Ψ T}

theorem weightedDavenportConstant_def (Ψ : Set (F →+ G)) :
    weightedDavenportConstant Ψ =
      sInf {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
        ∀ T : Multiset F, T.card = n → ¬ IsWeightedZeroSumFree Ψ T} := by rfl

private def weightedZeroSumCarrier (Ψ : Set (F →+ G)) : Set (Multiset F) :=
  {V | ∃ L ∈ weightedImages Ψ V, L ≠ 0 ∧ IsZeroSum L}

private lemma not_isWeightedZeroSumFree_iff_exists_carrier {Ψ : Set (F →+ G)} {T : Multiset F} :
    ¬ IsWeightedZeroSumFree Ψ T ↔ ∃ U ≤ T, U ∈ weightedZeroSumCarrier Ψ := by
  rw [isWeightedZeroSumFree_iff]; push Not
  exact ⟨fun ⟨V, hVT, L, hL, h0, hne⟩ ↦ ⟨V, hVT, L, hL, hne, h0⟩,
    fun ⟨V, hVT, L, hL, hne, h0⟩ ↦ ⟨V, hVT, L, hL, h0, hne⟩⟩

private lemma zero_not_mem_weightedZeroSumCarrier (Ψ : Set (F →+ G)) :
    (0 : Multiset F) ∉ weightedZeroSumCarrier Ψ := by
  rintro ⟨L, hL, hne, -⟩
  rw [weightedImages_zero, Set.mem_singleton_iff] at hL
  exact hne hL

/-- Representation of $\mathrm{D}_{\Psi}(G)$ as a special case of `universalZeroSumInvariant` over
$F$. -/
theorem weightedDavenportConstant_eq_universalZeroSumInvariant (Ψ : Set (F →+ G)) :
    weightedDavenportConstant Ψ =
      universalZeroSumInvariant F
        {V : Multiset F | ∃ L ∈ weightedImages Ψ V, L ≠ 0 ∧ IsZeroSum L} := by
  simp only [weightedDavenportConstant_def, universalZeroSumInvariant_def]
  congr 1; ext ℓ
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun T _ ↦ not_isWeightedZeroSumFree_iff_exists_carrier

/-- Lower bound $1 \le \mathrm{D}_{\Psi}(G)$ for every $\Psi \subseteq \mathrm{Hom}(F, G)$. -/
theorem one_le_weightedDavenportConstant (Ψ : Set (F →+ G)) :
    1 ≤ weightedDavenportConstant Ψ := by
  rw [weightedDavenportConstant_eq_universalZeroSumInvariant]
  exact one_le_universalZeroSumInvariant F _

/-- Strict positivity $0 < \mathrm{D}_{\Psi}(G)$ in $\mathbb{N}_\infty$. -/
theorem weightedDavenportConstant_pos (Ψ : Set (F →+ G)) :
    0 < weightedDavenportConstant Ψ :=
  zero_lt_one.trans_le (one_le_weightedDavenportConstant Ψ)

/-- Upward persistence by length: if no multiset of cardinality $n$ is $\Psi$-weighted
zero-sum-free, then no multiset of cardinality $m \ge n$ is $\Psi$-weighted zero-sum-free. -/
theorem not_isWeightedZeroSumFree_of_card_le {Ψ : Set (F →+ G)} {n m : ℕ}
    (hn : ∀ T : Multiset F, T.card = n → ¬ IsWeightedZeroSumFree Ψ T) (hnm : n ≤ m)
    {T : Multiset F} (hT : T.card = m) : ¬ IsWeightedZeroSumFree Ψ T := by
  obtain ⟨S, hST, hScard⟩ := exists_le_card_eq (hT ▸ hnm)
  exact fun hfree ↦ hn S hScard (hfree.of_le hST)

/-- Every multiset of cardinality $m \ge \mathrm{D}_{\Psi}(G)$ fails to be $\Psi$-weighted
zero-sum-free. -/
theorem not_isWeightedZeroSumFree_of_weightedDavenportConstant_le {Ψ : Set (F →+ G)} {m : ℕ}
    (hm : weightedDavenportConstant Ψ ≤ (m : ℕ∞)) {T : Multiset F} (hT : T.card = m) :
    ¬ IsWeightedZeroSumFree Ψ T := by
  rw [weightedDavenportConstant_eq_universalZeroSumInvariant] at hm
  exact not_isWeightedZeroSumFree_iff_exists_carrier.mpr
    (exists_le_mem_of_universalZeroSumInvariant_le hm hT)

/-- Equivalence between multiset obstruction at length $n$ and tuple obstruction on `Fin n → F`. -/
theorem forall_card_not_isWeightedZeroSumFree_iff_ofFn {Ψ : Set (F →+ G)} {n : ℕ} :
    (∀ T : Multiset F, T.card = n → ¬ IsWeightedZeroSumFree Ψ T) ↔
      ∀ x : Fin n → F, ¬ IsWeightedZeroSumFree Ψ (ofFn x) := by
  refine ⟨fun h x ↦ h (ofFn x) (card_ofFn x), fun h T hT ↦ ?_⟩
  obtain ⟨x, rfl⟩ := exists_ofFn_eq_of_card_eq hT
  exact h x

/-- For $n > 0$, $\mathrm{D}_{\Psi}(G) \le n$ if and only if no multiset over $F$ of cardinality
$n$ is $\Psi$-weighted zero-sum-free. -/
theorem weightedDavenportConstant_le_natCast_iff {Ψ : Set (F →+ G)} {n : ℕ} (hn : 0 < n) :
    weightedDavenportConstant Ψ ≤ (n : ℕ∞) ↔
      ∀ T : Multiset F, T.card = n → ¬ IsWeightedZeroSumFree Ψ T := by
  rw [weightedDavenportConstant_eq_universalZeroSumInvariant,
    universalZeroSumInvariant_le_natCast_iff hn]
  exact forall₂_congr fun T _ ↦ not_isWeightedZeroSumFree_iff_exists_carrier.symm

/-- Tuple form of `weightedDavenportConstant_le_natCast_iff`: for $n > 0$,
$\mathrm{D}_{\Psi}(G) \le n$ if and only if for every $x : \mathrm{Fin}\,n \to F$, `ofFn x` is not
$\Psi$-weighted zero-sum-free. -/
theorem weightedDavenportConstant_le_natCast_iff_ofFn {Ψ : Set (F →+ G)} {n : ℕ} (hn : 0 < n) :
    weightedDavenportConstant Ψ ≤ (n : ℕ∞) ↔
      ∀ x : Fin n → F, ¬ IsWeightedZeroSumFree Ψ (ofFn x) :=
  (weightedDavenportConstant_le_natCast_iff hn).trans
    forall_card_not_isWeightedZeroSumFree_iff_ofFn

/-- Strict lower-bound characterization: $n < \mathrm{D}_{\Psi}(G)$ if and only if there exists a
$\Psi$-weighted zero-sum-free multiset over $F$ of cardinality $n$. -/
theorem lt_weightedDavenportConstant_iff {Ψ : Set (F →+ G)} {n : ℕ} :
    (n : ℕ∞) < weightedDavenportConstant Ψ ↔
      ∃ T : Multiset F, T.card = n ∧ IsWeightedZeroSumFree Ψ T := by
  rw [weightedDavenportConstant_eq_universalZeroSumInvariant]
  change (n : ℕ∞) < universalZeroSumInvariant F (weightedZeroSumCarrier Ψ) ↔ _
  rw [lt_universalZeroSumInvariant_iff_of_zero_not_mem (zero_not_mem_weightedZeroSumCarrier Ψ)]
  refine exists_congr fun T ↦ and_congr_right fun _ ↦ ?_
  have hiff := not_isWeightedZeroSumFree_iff_exists_carrier (Ψ := Ψ) (T := T)
  exact ⟨fun h ↦ by_contra fun hnot ↦ let ⟨U, hUT, hU⟩ := hiff.mp hnot; h U hUT hU,
    fun hfree U hUT hU ↦ hiff.mpr ⟨U, hUT, hU⟩ hfree⟩

/-- Tuple form of `lt_weightedDavenportConstant_iff`: $n < \mathrm{D}_{\Psi}(G)$ if and only if
there exists a tuple $x : \mathrm{Fin}\,n \to F$ whose multiset `ofFn x` is $\Psi$-weighted
zero-sum-free. -/
theorem lt_weightedDavenportConstant_iff_ofFn {Ψ : Set (F →+ G)} {n : ℕ} :
    (n : ℕ∞) < weightedDavenportConstant Ψ ↔
      ∃ x : Fin n → F, IsWeightedZeroSumFree Ψ (ofFn x) := by
  rw [lt_weightedDavenportConstant_iff]
  refine ⟨fun ⟨T, hT, hfree⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨ofFn x, card_ofFn x, hx⟩⟩
  obtain ⟨x, rfl⟩ := exists_ofFn_eq_of_card_eq hT
  exact ⟨x, hfree⟩

/-- Exact finite-value characterization of $\mathrm{D}_{\Psi}(G) = n$. -/
theorem weightedDavenportConstant_eq_natCast_iff {Ψ : Set (F →+ G)} {n : ℕ} :
    weightedDavenportConstant Ψ = (n : ℕ∞) ↔
      0 < n ∧ (∀ T : Multiset F, T.card = n → ¬ IsWeightedZeroSumFree Ψ T) ∧
        ∃ T : Multiset F, T.card = n - 1 ∧ IsWeightedZeroSumFree Ψ T := by
  refine ⟨fun heq ↦ ?_, fun ⟨hn0, hup, hlow⟩ ↦ ?_⟩
  · have hn0 : 0 < n := Nat.one_le_cast.mp (heq ▸ one_le_weightedDavenportConstant Ψ)
    have hlt : ((n - 1 : ℕ) : ℕ∞) < weightedDavenportConstant Ψ :=
      heq ▸ Nat.cast_lt.mpr (by omega)
    exact ⟨hn0, (weightedDavenportConstant_le_natCast_iff hn0).mp heq.le,
      lt_weightedDavenportConstant_iff.mp hlt⟩
  · exact enat_eq_natCast_of_le_of_pred_lt
      ((weightedDavenportConstant_le_natCast_iff hn0).mpr hup)
      (lt_weightedDavenportConstant_iff.mpr hlow)

/-- Tuple form of `weightedDavenportConstant_eq_natCast_iff`. -/
theorem weightedDavenportConstant_eq_natCast_iff_ofFn {Ψ : Set (F →+ G)} {n : ℕ} :
    weightedDavenportConstant Ψ = (n : ℕ∞) ↔
      0 < n ∧ (∀ x : Fin n → F, ¬ IsWeightedZeroSumFree Ψ (ofFn x)) ∧
        ∃ x : Fin (n - 1) → F, IsWeightedZeroSumFree Ψ (ofFn x) := by
  rw [weightedDavenportConstant_eq_natCast_iff, forall_card_not_isWeightedZeroSumFree_iff_ofFn,
    ← lt_weightedDavenportConstant_iff, lt_weightedDavenportConstant_iff_ofFn]

/-- Infinite-value characterization: $\mathrm{D}_{\Psi}(G) = \top$ if and only if for every
$n > 0$ there exists a $\Psi$-weighted zero-sum-free multiset over $F$ of cardinality $n$. -/
theorem weightedDavenportConstant_eq_top_iff {Ψ : Set (F →+ G)} :
    weightedDavenportConstant Ψ = ⊤ ↔
      ∀ n : ℕ, 0 < n → ∃ T : Multiset F, T.card = n ∧ IsWeightedZeroSumFree Ψ T := by
  rw [ENat.eq_top_iff_forall_gt]
  refine ⟨fun h n _ ↦ lt_weightedDavenportConstant_iff.mp (h n), fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact weightedDavenportConstant_pos Ψ
  · exact lt_weightedDavenportConstant_iff.mpr (h n hn)

/-- Antitonicity of $\mathrm{D}_{\Psi}(G)$ in the weight set: if $\Psi_1 \subseteq \Psi_2$, then
$\mathrm{D}_{\Psi_2}(G) \le \mathrm{D}_{\Psi_1}(G)$. -/
theorem weightedDavenportConstant_anti {Ψ₁ Ψ₂ : Set (F →+ G)} (h : Ψ₁ ⊆ Ψ₂) :
    weightedDavenportConstant Ψ₂ ≤ weightedDavenportConstant Ψ₁ := by
  rw [weightedDavenportConstant_eq_universalZeroSumInvariant,
    weightedDavenportConstant_eq_universalZeroSumInvariant]
  exact universalZeroSumInvariant_anti fun V ⟨L, hL, hne, h0⟩ ↦
    ⟨L, weightedImages_mono h V hL, hne, h0⟩

/-- For the empty weight set $\emptyset$, $\mathrm{D}_{\emptyset}(G) = \top$. -/
@[simp]
theorem weightedDavenportConstant_empty :
    weightedDavenportConstant (∅ : Set (F →+ G)) = ⊤ := by
  rw [weightedDavenportConstant_eq_top_iff]
  intro n _
  refine ⟨ofFn (fun _ : Fin n ↦ (0 : F)), card_ofFn _, ?_⟩
  rw [← not_not (a := IsWeightedZeroSumFree ∅ (ofFn _)), not_isWeightedZeroSumFree_iff]
  rintro ⟨k, hk, _, ψ, _, hψ, -⟩
  exact hψ ⟨0, hk⟩

/-- Whenever the zero homomorphism belongs to $\Psi$, $\mathrm{D}_{\Psi}(G) = 1$. -/
theorem weightedDavenportConstant_eq_one_of_zero_mem {Ψ : Set (F →+ G)}
    (h0 : (0 : F →+ G) ∈ Ψ) : weightedDavenportConstant Ψ = 1 := by
  refine le_antisymm ?_ (one_le_weightedDavenportConstant Ψ)
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
    weightedDavenportConstant_le_natCast_iff_ofFn zero_lt_one]
  intro x
  rw [not_isWeightedZeroSumFree_ofFn_iff]
  exact ⟨{0}, Finset.singleton_nonempty 0, fun _ ↦ 0, fun _ _ ↦ h0, by simp⟩

/-- For the singleton zero weight set $\{0\}$, $\mathrm{D}_{\{0\}}(G) = 1$. -/
@[simp]
theorem weightedDavenportConstant_singleton_zero :
    weightedDavenportConstant ({(0 : F →+ G)} : Set (F →+ G)) = 1 :=
  weightedDavenportConstant_eq_one_of_zero_mem (Set.mem_singleton _)

end WeightedDavenport

section WeightedDavenportFinite

/-- For a finite additive abelian group $G$ and $\Psi = \{\mathrm{id}_G\}$, the weighted Davenport
constant recovers $\mathrm{D}(G)$. -/
@[simp]
theorem weightedDavenportConstant_singleton_id (G : Type*) [AddCommGroup G] [Finite G] :
    weightedDavenportConstant ({AddMonoidHom.id G} : Set (G →+ G)) =
      (davenportConstant G : ℕ∞) := by
  have heq : weightedDavenportConstant ({AddMonoidHom.id G} : Set (G →+ G)) =
      universalZeroSumInvariant G (minimalZeroSumSequences G) := by
    simp only [weightedDavenportConstant_def, universalZeroSumInvariant_def]
    congr 1; ext ℓ
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun T _ ↦ ?_
    rw [isWeightedZeroSumFree_singleton_id_iff, not_isZeroSumFreeSeq_iff_exists_minimalZeroSum]
    exact exists_congr fun U ↦ and_congr_right fun _ ↦ mem_minimalZeroSumSequences.symm
  rw [heq, universalZeroSumInvariant_minimalZeroSumSequences]

end WeightedDavenportFinite

end Papers.arxiv_2607_02132
