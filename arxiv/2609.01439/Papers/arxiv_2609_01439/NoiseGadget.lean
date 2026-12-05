module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Box-Delaunay graphs of
   large chromatic number", arXiv:2609.01439 (v1), https://arxiv.org/abs/2609.01439v1. Original
   paper copyright (c) 2026 István Tomon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2609_01439.BoxDelaunay

/-!
# Noise Gadget Permutation, Bipartite Hasse Diagram, and Independent-Set Probability

Deterministic and probabilistic analysis of the noise gadget permutation and its Hasse diagram
for István Tomon, *Box-Delaunay graphs of large chromatic number* (`arXiv:2609.01439v1`):

1. **Deterministic noise gadget permutation `gadgetPerm`**:
   - Given `A : Finset (Fin m)`, `gadgetPerm A : Equiv.Perm (Fin m)` places `A` below
     `Finset.univ \ A` while reversing the linear order on both `A` and `Finset.univ \ A`.
   - Rank-counting evaluation lemmas `gadgetPerm_def`, `gadgetPerm_apply_of_mem`, and
     `gadgetPerm_apply_of_notMem`, order-characterization lemmas
     `gadgetPerm_lt_of_mem_of_notMem`, `gadgetPerm_strictAntiOn_mem`, and
     `gadgetPerm_strictAntiOn_compl`, and uniqueness `eq_gadgetPerm_of_spec`.
2. **Hasse diagram of `gadgetPerm A`**:
   - Exact edge characterization `permHasseGraph_gadgetPerm_adj`: two indices are adjacent if and
     only if the smaller belongs to `A` and the larger belongs to `Finset.univ \ A`.
   - Two-colorability `colorable_two_permHasseGraph_gadgetPerm` and bipartiteness
     `isBipartite_permHasseGraph_gadgetPerm`.
3. **Ten-element benchmark permutation**:
   - Concrete verification for `m = 10` and `fig1Subset = {0, 3, 4, 7, 9}` yielding the permutation
     `[4, 9, 8, 3, 2, 7, 6, 1, 5, 0]` and exact Hasse adjacency witnesses.
4. **Uniform finite probability and independent-set probability bound**:
   - Uniform finite probability `uniformProb` with monotonicity, complement, and union bounds.
   - Exact count `card_filter_isIndepSet_permHasseGraph_gadgetPerm` of subsets `A ⊆ Fin m` for
     which a given `I : Finset (Fin m)` is independent in `permHasseGraph (gadgetPerm A)`, giving
     `prob_isIndepSet_permHasseGraph_gadgetPerm`:
     $\mathbb{P}[I \text{ independent}] = (|I| + 1) 2^{-|I|}$.

## Main declarations

- `gadgetPerm`, `gadgetPerm_def`, `gadgetPerm_apply_of_mem`, `gadgetPerm_apply_of_notMem`,
  `gadgetPerm_lt_of_mem_of_notMem`, `gadgetPerm_strictAntiOn_mem`,
  `gadgetPerm_strictAntiOn_compl`, `eq_gadgetPerm_of_spec`.
- `permHasseGraph_gadgetPerm_adj`, `permHasseGraph_gadgetPerm_adj_of_lt`,
  `colorable_two_permHasseGraph_gadgetPerm`, `isBipartite_permHasseGraph_gadgetPerm`.
- `fig1Subset`, `fig1Perm_list`, `fig1_adj_zero_one`, `fig1_adj_four_eight`,
  `fig1_adj_seven_eight`, `fig1_not_adj_zero_three`, `fig1_not_adj_one_two`.
- `isIndepSet_permHasseGraph_gadgetPerm_iff`,
  `card_filter_isIndepSet_permHasseGraph_gadgetPerm`.
- `uniformProb`, `uniformProb_def`, `uniformProb_nonneg`, `uniformProb_le_one`,
  `uniformProb_mono`, `uniformProb_compl`, `exists_of_uniformProb_lt_one`,
  `uniformProb_biUnion_le`, `prob_isIndepSet_permHasseGraph_gadgetPerm`.

## Source correspondence

Corresponds to `delaunay.tex`:
- Section 2 (lines 103–104): `gadgetPerm` and its defining order characterization
  `eq_gadgetPerm_of_spec`.
- Section 2 (lines 105–135): `fig1Subset` and the ten-element benchmark permutation
  `[4, 9, 8, 3, 2, 7, 6, 1, 5, 0]`.
- Section 2 (lines 139–145): `permHasseGraph_gadgetPerm_adj`,
  `isIndepSet_permHasseGraph_gadgetPerm_iff`, `card_filter_isIndepSet_permHasseGraph_gadgetPerm`,
  and `prob_isIndepSet_permHasseGraph_gadgetPerm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01439

/-! ### 1. Deterministic Noise Gadget Permutation -/

/-- Rank of `x : Fin m` in the noise gadget permutation determined by `A : Finset (Fin m)`. -/
def gadgetRank {m : ℕ} (A : Finset (Fin m)) (x : Fin m) : ℕ :=
  if x ∈ A then
    (A.filter fun a' ↦ x < a').card
  else
    A.card + ((Finset.univ \ A).filter fun b' ↦ x < b').card

theorem gadgetRank_lt {m : ℕ} (A : Finset (Fin m)) (x : Fin m) :
    gadgetRank A x < m := by
  unfold gadgetRank
  split_ifs with hx
  · have hsub : (A.filter fun a' ↦ x < a') ⊆ A.erase x := by
      intro a' ha'
      rcases Finset.mem_filter.mp ha' with ⟨ha'A, hxa'⟩
      exact Finset.mem_erase.mpr ⟨hxa'.ne', ha'A⟩
    have hcard_lt : (A.filter fun a' ↦ x < a').card < A.card :=
      (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hx)
    have hA_le : A.card ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ A
    exact hcard_lt.trans_le hA_le
  · have hxB : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    have hsub : ((Finset.univ \ A).filter fun b' ↦ x < b') ⊆ (Finset.univ \ A).erase x := by
      intro b' hb'
      rcases Finset.mem_filter.mp hb' with ⟨hb'B, hxb'⟩
      exact Finset.mem_erase.mpr ⟨hxb'.ne', hb'B⟩
    have hcard_lt : ((Finset.univ \ A).filter fun b' ↦ x < b').card < (Finset.univ \ A).card :=
      (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxB)
    have hsum : A.card + (Finset.univ \ A).card = m := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin]
    omega

private theorem gadgetRank_lt_of_mem_of_notMem {m : ℕ} {A : Finset (Fin m)} {a b : Fin m}
    (ha : a ∈ A) (hb : b ∉ A) :
    gadgetRank A a < gadgetRank A b := by
  simp only [gadgetRank, ha, hb, ↓reduceIte]
  have hsub : (A.filter fun a' ↦ a < a') ⊆ A.erase a := by
    intro a' ha'
    rcases Finset.mem_filter.mp ha' with ⟨ha'A, haa'⟩
    exact Finset.mem_erase.mpr ⟨haa'.ne', ha'A⟩
  have hlt : (A.filter fun a' ↦ a < a').card < A.card :=
    (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha)
  exact hlt.trans_le (Nat.le_add_right _ _)

private theorem gadgetRank_strictAntiOn_mem {m : ℕ} {A : Finset (Fin m)} {a₁ a₂ : Fin m}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hlt : a₁ < a₂) :
    gadgetRank A a₂ < gadgetRank A a₁ := by
  simp only [gadgetRank, ha₁, ha₂, ↓reduceIte]
  refine Finset.card_lt_card ⟨fun a' ha' ↦ ?_, fun hsub ↦ ?_⟩
  · rcases Finset.mem_filter.mp ha' with ⟨ha'A, ha₂a'⟩
    exact Finset.mem_filter.mpr ⟨ha'A, hlt.trans ha₂a'⟩
  · have ha₂_mem : a₂ ∈ A.filter fun a' ↦ a₁ < a' := Finset.mem_filter.mpr ⟨ha₂, hlt⟩
    exact (lt_irrefl a₂) (Finset.mem_filter.mp (hsub ha₂_mem)).2

private theorem gadgetRank_strictAntiOn_compl {m : ℕ} {A : Finset (Fin m)} {b₁ b₂ : Fin m}
    (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hlt : b₁ < b₂) :
    gadgetRank A b₂ < gadgetRank A b₁ := by
  simp only [gadgetRank, hb₁, hb₂, ↓reduceIte]
  refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun b' hb' ↦ ?_, fun hsub ↦ ?_⟩) _
  · rcases Finset.mem_filter.mp hb' with ⟨hb'B, hb₂b'⟩
    exact Finset.mem_filter.mpr ⟨hb'B, hlt.trans hb₂b'⟩
  · have hb₂B : b₂ ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b₂, hb₂⟩
    have hb₂_mem : b₂ ∈ (Finset.univ \ A).filter fun b' ↦ b₁ < b' :=
      Finset.mem_filter.mpr ⟨hb₂B, hlt⟩
    exact (lt_irrefl b₂) (Finset.mem_filter.mp (hsub hb₂_mem)).2

/-- The rank function `gadgetRank A` is injective on `Fin m`. -/
theorem gadgetRank_injective {m : ℕ} (A : Finset (Fin m)) :
    Function.Injective (gadgetRank A) := by
  intro x y heq
  by_contra hne
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact (gadgetRank_strictAntiOn_mem hx hy hxy).ne' heq
    · exact (gadgetRank_lt_of_mem_of_notMem hx hy).ne heq
    · exact (gadgetRank_lt_of_mem_of_notMem hy hx).ne' heq
    · exact (gadgetRank_strictAntiOn_compl hx hy hxy).ne' heq
  · exact hne rfl
  · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact (gadgetRank_strictAntiOn_mem hy hx hyx).ne heq
    · exact (gadgetRank_lt_of_mem_of_notMem hx hy).ne heq
    · exact (gadgetRank_lt_of_mem_of_notMem hy hx).ne' heq
    · exact (gadgetRank_strictAntiOn_compl hy hx hyx).ne heq

/-- Computable inverse lookup on `Fin m` for an injective map `f : Fin m → Fin m`. -/
def finInvOfInj {m : ℕ} (f : Fin m → Fin m) (y : Fin m) : Fin m :=
  match m with
  | 0 => y
  | _ + 1 => ((List.finRange _).find? fun x ↦ decide (f x = y)).getD 0

theorem finInvOfInj_left_inv {m : ℕ} {f : Fin m → Fin m} (hf : Function.Injective f) :
    Function.LeftInverse (finInvOfInj f) f := by
  cases m with
  | zero => intro x; exact x.elim0
  | succ n =>
    intro x
    simp only [finInvOfInj]
    match hfind : (List.finRange (n + 1)).find? fun z ↦ decide (f z = f x) with
    | none =>
      exact absurd (List.find?_eq_none.mp hfind x (List.mem_finRange x)) (by simp)
    | some z =>
      simp only [Option.getD_some]
      exact hf (of_decide_eq_true (List.find?_some (p := fun z ↦ decide (f z = f x)) hfind))

theorem finInvOfInj_right_inv {m : ℕ} {f : Fin m → Fin m} (hf : Function.Injective f) :
    Function.RightInverse (finInvOfInj f) f := by
  cases m with
  | zero => intro y; exact y.elim0
  | succ n =>
    intro y
    have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hf).2
    obtain ⟨x, rfl⟩ := hsurj y
    exact congrArg f (finInvOfInj_left_inv hf x)

/-- Deterministic noise gadget permutation `gadgetPerm A : Equiv.Perm (Fin m)` associated with a
subset `A : Finset (Fin m)`: elements of `A` map below elements of `Finset.univ \ A`, and the
permutation reverses order on both `A` and `Finset.univ \ A`. -/
def gadgetPerm {m : ℕ} (A : Finset (Fin m)) : Equiv.Perm (Fin m) where
  toFun x := ⟨gadgetRank A x, gadgetRank_lt A x⟩
  invFun := finInvOfInj fun x ↦ ⟨gadgetRank A x, gadgetRank_lt A x⟩
  left_inv := finInvOfInj_left_inv fun _ _ h ↦ gadgetRank_injective A (congrArg Fin.val h)
  right_inv := finInvOfInj_right_inv fun _ _ h ↦ gadgetRank_injective A (congrArg Fin.val h)

theorem gadgetPerm_def {m : ℕ} (A : Finset (Fin m)) (x : Fin m) :
    (gadgetPerm A x).val =
      if x ∈ A then
        (A.filter fun a' ↦ x < a').card
      else
        A.card + ((Finset.univ \ A).filter fun b' ↦ x < b').card :=
  rfl

@[simp, grind =] theorem gadgetPerm_apply_of_mem {m : ℕ} {A : Finset (Fin m)} {x : Fin m}
    (hx : x ∈ A) :
    (gadgetPerm A x).val = (A.filter fun a' ↦ x < a').card := by
  simp only [gadgetPerm_def, hx, ↓reduceIte]

@[simp, grind =] theorem gadgetPerm_apply_of_notMem {m : ℕ} {A : Finset (Fin m)} {x : Fin m}
    (hx : x ∉ A) :
    (gadgetPerm A x).val = A.card + ((Finset.univ \ A).filter fun b' ↦ x < b').card := by
  simp only [gadgetPerm_def, hx, ↓reduceIte]

/-- Every element `a ∈ A` maps below every element `b ∉ A` under `gadgetPerm A`. -/
theorem gadgetPerm_lt_of_mem_of_notMem {m : ℕ} {A : Finset (Fin m)} {a b : Fin m}
    (ha : a ∈ A) (hb : b ∉ A) :
    gadgetPerm A a < gadgetPerm A b :=
  Fin.lt_def.mpr (gadgetRank_lt_of_mem_of_notMem ha hb)

/-- `gadgetPerm A` is strictly antitone on `A`. -/
theorem gadgetPerm_strictAntiOn_mem {m : ℕ} {A : Finset (Fin m)} {a₁ a₂ : Fin m}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hlt : a₁ < a₂) :
    gadgetPerm A a₂ < gadgetPerm A a₁ :=
  Fin.lt_def.mpr (gadgetRank_strictAntiOn_mem ha₁ ha₂ hlt)

/-- `gadgetPerm A` is strictly antitone on `Finset.univ \ A`. -/
theorem gadgetPerm_strictAntiOn_compl {m : ℕ} {A : Finset (Fin m)} {b₁ b₂ : Fin m}
    (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hlt : b₁ < b₂) :
    gadgetPerm A b₂ < gadgetPerm A b₁ :=
  Fin.lt_def.mpr (gadgetRank_strictAntiOn_compl hb₁ hb₂ hlt)

private theorem card_filter_perm_lt_aux {m : ℕ} (τ : Equiv.Perm (Fin m)) (x : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦ τ j < τ x).card = (τ x).val := by
  have hbij : (Finset.univ.filter fun j : Fin m ↦ τ j < τ x) =
      (Finset.univ.filter fun y : Fin m ↦ y.val < (τ x).val).map τ.symm.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Fin.lt_def]
    exact ⟨fun h ↦ ⟨τ j, h, τ.symm_apply_apply j⟩, fun ⟨y, hy, hj⟩ ↦ by subst hj; simpa using hy⟩
  have hval : (Finset.univ.filter fun y : Fin m ↦ y.val < (τ x).val).card = (τ x).val := by
    let emb : Fin (τ x).val ↪ Fin m := Fin.castLEEmb (τ x).isLt.le
    have heq : (Finset.univ.filter fun y : Fin m ↦ y.val < (τ x).val) = Finset.univ.map emb := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Fin.castLEEmb_apply]
      exact ⟨fun hy ↦ ⟨⟨y.val, hy⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.isLt⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  rw [hbij, Finset.card_map, hval]

/-- `gadgetPerm A` is the unique permutation of `Fin m` sending `A` below `Finset.univ \ A` and
reversing order on both `A` and `Finset.univ \ A`. -/
theorem eq_gadgetPerm_of_spec {m : ℕ} (A : Finset (Fin m)) (τ : Equiv.Perm (Fin m))
    (hAB : ∀ a ∈ A, ∀ b ∉ A, τ a < τ b)
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ < a₂ → τ a₂ < τ a₁)
    (hB : ∀ b₁ ∉ A, ∀ b₂ ∉ A, b₁ < b₂ → τ b₂ < τ b₁) :
    τ = gadgetPerm A := by
  ext x
  rw [← card_filter_perm_lt_aux τ x]
  by_cases hx : x ∈ A
  · rw [gadgetPerm_apply_of_mem hx]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hlt ↦ ?_, fun ⟨hyA, hxy⟩ ↦ hA x hx y hyA hxy⟩
    have hyA : y ∈ A := by
      by_contra hyB
      exact not_lt_of_gt (hAB x hx y hyB) hlt
    refine ⟨hyA, ?_⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hA y hyA x hx hyx) (lt_asymm hlt)
  · rw [gadgetPerm_apply_of_notMem hx]
    have hset : (Finset.univ.filter fun y : Fin m ↦ τ y < τ x) =
        A ∪ ((Finset.univ \ A).filter fun b' ↦ x < b') := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
      refine ⟨fun hlt ↦ ?_, fun h ↦ ?_⟩
      · by_cases hyA : y ∈ A
        · exact Or.inl hyA
        · refine Or.inr ⟨hyA, ?_⟩
          rcases lt_trichotomy x y with hxy | rfl | hyx
          · exact hxy
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (hB y hyA x hx hyx) (lt_asymm hlt)
      · rcases h with hyA | ⟨hyA, hxy⟩
        · exact hAB y hyA x hx
        · exact hB x hx y hyA hxy
    have hdisj : _root_.Disjoint A ((Finset.univ \ A).filter fun b' ↦ x < b') :=
      Finset.disjoint_left.mpr fun y hyA hyB ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyB).1).2 hyA
    rw [hset, Finset.card_union_of_disjoint hdisj]

/-! ### 2. Hasse Diagram of the Noise Gadget Permutation -/

/-- For `i < j`, `i` and `j` are adjacent in `permHasseGraph (gadgetPerm A)` if and only if
`i ∈ A` and `j ∉ A`. -/
theorem permHasseGraph_gadgetPerm_adj_of_lt {m : ℕ} (A : Finset (Fin m)) {i j : Fin m}
    (hij : i < j) :
    (permHasseGraph (gadgetPerm A)).Adj i j ↔ i ∈ A ∧ j ∉ A := by
  rw [permHasseGraph_adj_of_lt hij]
  refine ⟨fun ⟨hlt, _⟩ ↦ ?_, fun ⟨hiA, hjB⟩ ↦ ⟨gadgetPerm_lt_of_mem_of_notMem hiA hjB, ?_⟩⟩
  · by_cases hiA : i ∈ A
    · refine ⟨hiA, fun hjA ↦ ?_⟩
      exact not_lt_of_gt (gadgetPerm_strictAntiOn_mem hiA hjA hij) hlt
    · exfalso
      by_cases hjA : j ∈ A
      · exact not_lt_of_gt (gadgetPerm_lt_of_mem_of_notMem hjA hiA) hlt
      · exact not_lt_of_gt (gadgetPerm_strictAntiOn_compl hiA hjA hij) hlt
  · rintro ⟨ℓ, hiℓ, hℓj, hπ1, hπ2⟩
    by_cases hℓA : ℓ ∈ A
    · exact not_lt_of_gt (gadgetPerm_strictAntiOn_mem hiA hℓA hiℓ) hπ1
    · exact not_lt_of_gt (gadgetPerm_strictAntiOn_compl hℓA hjB hℓj) hπ2

/-- Two vertices `i, j : Fin m` are adjacent in `permHasseGraph (gadgetPerm A)` if and only if the
smaller index lies in `A` and the larger index lies outside `A`. -/
theorem permHasseGraph_gadgetPerm_adj {m : ℕ} (A : Finset (Fin m)) (i j : Fin m) :
    (permHasseGraph (gadgetPerm A)).Adj i j ↔
      (i ∈ A ∧ j ∉ A ∧ i < j) ∨ (j ∈ A ∧ i ∉ A ∧ j < i) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [permHasseGraph_gadgetPerm_adj_of_lt A hij]
    exact ⟨fun ⟨hi, hj⟩ ↦ Or.inl ⟨hi, hj, hij⟩,
      fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ absurd h2.2.2 (lt_asymm hij))⟩
  · simp only [SimpleGraph.irrefl, lt_irrefl, and_false, or_self]
  · rw [SimpleGraph.adj_comm, permHasseGraph_gadgetPerm_adj_of_lt A hji]
    exact ⟨fun ⟨hj, hi⟩ ↦ Or.inr ⟨hj, hi, hji⟩,
      fun h ↦ h.elim (fun h1 ↦ absurd h1.2.2 (lt_asymm hji)) (fun h2 ↦ ⟨h2.1, h2.2.1⟩)⟩

/-- The Hasse diagram of `gadgetPerm A` is `2`-colorable with bipartition `(A, Finset.univ \ A)`. -/
theorem colorable_two_permHasseGraph_gadgetPerm {m : ℕ} (A : Finset (Fin m)) :
    (permHasseGraph (gadgetPerm A)).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun i ↦ if i ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro i j hadj
  rw [permHasseGraph_gadgetPerm_adj] at hadj
  rcases hadj with ⟨hi, hj, _⟩ | ⟨hj, hi, _⟩ <;> simp [hi, hj]

/-- The Hasse diagram of `gadgetPerm A` is bipartite. -/
theorem isBipartite_permHasseGraph_gadgetPerm {m : ℕ} (A : Finset (Fin m)) :
    (permHasseGraph (gadgetPerm A)).IsBipartite :=
  colorable_two_permHasseGraph_gadgetPerm A

/-! ### 3. Ten-Element Benchmark Permutation -/

/-- The ten-element subset `A = {0, 3, 4, 7, 9} ⊆ Fin 10` illustrating the noise gadget. -/
def fig1Subset : Finset (Fin 10) := {0, 3, 4, 7, 9}

/-- On `m = 10` with `fig1Subset = {0, 3, 4, 7, 9}`, `gadgetPerm fig1Subset` evaluates to
`[4, 9, 8, 3, 2, 7, 6, 1, 5, 0]`. -/
theorem fig1Perm_list :
    List.ofFn (fun i : Fin 10 ↦ (gadgetPerm fig1Subset i).val) =
      [4, 9, 8, 3, 2, 7, 6, 1, 5, 0] := by
  decide

/-- Vertices `0` and `1` are adjacent in the Hasse diagram of `gadgetPerm fig1Subset`. -/
theorem fig1_adj_zero_one :
    (permHasseGraph (gadgetPerm fig1Subset)).Adj 0 1 := by
  decide

/-- Vertices `4` and `8` are adjacent in the Hasse diagram of `gadgetPerm fig1Subset`. -/
theorem fig1_adj_four_eight :
    (permHasseGraph (gadgetPerm fig1Subset)).Adj 4 8 := by
  decide

/-- Vertices `7` and `8` are adjacent in the Hasse diagram of `gadgetPerm fig1Subset`. -/
theorem fig1_adj_seven_eight :
    (permHasseGraph (gadgetPerm fig1Subset)).Adj 7 8 := by
  decide

/-- Vertices `0` and `3` (both in `fig1Subset`) are not adjacent in the Hasse diagram. -/
theorem fig1_not_adj_zero_three :
    ¬ (permHasseGraph (gadgetPerm fig1Subset)).Adj 0 3 := by
  decide

/-- Vertices `1` and `2` (both outside `fig1Subset`) are not adjacent in the Hasse diagram. -/
theorem fig1_not_adj_one_two :
    ¬ (permHasseGraph (gadgetPerm fig1Subset)).Adj 1 2 := by
  decide

/-! ### 4. Independent Set Characterization, Subset Counting, and Probability Bound -/

/-- A subset `I : Finset (Fin m)` is independent in `permHasseGraph (gadgetPerm A)` if and only if
`A ∩ I` is upward-closed in `I` (no element of `I ∩ A` precedes an element of `I \ A`). -/
theorem isIndepSet_permHasseGraph_gadgetPerm_iff {m : ℕ} (A I : Finset (Fin m)) :
    (permHasseGraph (gadgetPerm A)).IsIndepSet (I : Set (Fin m)) ↔
      ∀ i ∈ I, ∀ j ∈ I, i < j → i ∈ A → j ∈ A := by
  refine ⟨fun hind i hi j hj hij hiA ↦ ?_, fun hmono x hx y hy hne hadj ↦ ?_⟩
  · by_contra hjA
    have hadj : (permHasseGraph (gadgetPerm A)).Adj i j :=
      (permHasseGraph_gadgetPerm_adj A i j).mpr (Or.inl ⟨hiA, hjA, hij⟩)
    exact hind hi hj hij.ne hadj
  · rw [permHasseGraph_gadgetPerm_adj] at hadj
    rcases hadj with ⟨hxA, hyA, hxy⟩ | ⟨hyA, hxA, hyx⟩
    · exact hyA (hmono x hx y hy hxy hxA)
    · exact hxA (hmono y hy x hx hyx hyA)

private def UpwardClosed {m : ℕ} (I S : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → i ∈ S → j ∈ S

private instance instDecidableUpwardClosed {m : ℕ} (I S : Finset (Fin m)) :
    Decidable (UpwardClosed I S) :=
  inferInstanceAs <| Decidable (∀ i ∈ I, ∀ j ∈ I, i < j → i ∈ S → j ∈ S)

private def rankIn {m : ℕ} (I : Finset (Fin m)) (x : Fin m) : ℕ :=
  (I.filter fun y ↦ y < x).card

private theorem rankIn_lt_card {m : ℕ} {I : Finset (Fin m)} {x : Fin m} (hx : x ∈ I) :
    rankIn I x < I.card := by
  have hsub : (I.filter fun y ↦ y < x) ⊆ I.erase x := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, hyx⟩
    exact Finset.mem_erase.mpr ⟨hyx.ne, hyI⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hx)

private theorem rankIn_lt_rankIn {m : ℕ} {I : Finset (Fin m)} {x y : Fin m}
    (hx : x ∈ I) (hxy : x < y) :
    rankIn I x < rankIn I y := by
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rcases Finset.mem_filter.mp hz with ⟨hzI, hzx⟩
    exact Finset.mem_filter.mpr ⟨hzI, hzx.trans hxy⟩
  · have hx_mem : x ∈ I.filter fun z ↦ z < y := Finset.mem_filter.mpr ⟨hx, hxy⟩
    exact (lt_irrefl x) (Finset.mem_filter.mp (hsub hx_mem)).2

private theorem rankIn_injOn {m : ℕ} (I : Finset (Fin m)) :
    Set.InjOn (rankIn I) (I : Set (Fin m)) := by
  intro x hx y hy heq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd heq (rankIn_lt_rankIn hx hxy).ne
  · rfl
  · exact absurd heq (rankIn_lt_rankIn hy hyx).ne'

private theorem image_rankIn_eq_range {m : ℕ} (I : Finset (Fin m)) :
    I.image (rankIn I) = Finset.range I.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (rankIn_lt_card hx)
  · rw [Finset.card_image_of_injOn (rankIn_injOn I), Finset.card_range]

private def upperTail {m : ℕ} (I : Finset (Fin m)) (r : Fin (I.card + 1)) : Finset (Fin m) :=
  I.filter fun x ↦ I.card - r.val ≤ rankIn I x

private theorem upperTail_subset {m : ℕ} (I : Finset (Fin m)) (r : Fin (I.card + 1)) :
    upperTail I r ⊆ I :=
  Finset.filter_subset _ _

private theorem upperTail_upwardClosed {m : ℕ} (I : Finset (Fin m)) (r : Fin (I.card + 1)) :
    UpwardClosed I (upperTail I r) := by
  intro i hi j hj hij hiT
  have hle : I.card - r.val ≤ rankIn I i := (Finset.mem_filter.mp hiT).2
  have hlt : rankIn I i < rankIn I j := rankIn_lt_rankIn hi hij
  exact Finset.mem_filter.mpr ⟨hj, hle.trans hlt.le⟩

private theorem card_upperTail {m : ℕ} (I : Finset (Fin m)) (r : Fin (I.card + 1)) :
    (upperTail I r).card = r.val := by
  have hinj : Set.InjOn (rankIn I) ((upperTail I r : Finset (Fin m)) : Set (Fin m)) :=
    (rankIn_injOn I).mono (upperTail_subset I r)
  have himg : (upperTail I r).image (rankIn I) = Finset.Ico (I.card - r.val) I.card := by
    ext k
    simp only [upperTail, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxI, hle⟩, rfl⟩
      exact ⟨hle, rankIn_lt_card hxI⟩
    · rintro ⟨hle, hlt⟩
      have hk_range : k ∈ I.image (rankIn I) := by
        rw [image_rankIn_eq_range]
        exact Finset.mem_range.mpr hlt
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hk_range
      exact ⟨x, ⟨hxI, hle⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Ico]
  have hr_le : r.val ≤ I.card := Nat.lt_succ_iff.mp r.isLt
  omega

private theorem upperTail_card_eq_of_upwardClosed {m : ℕ} {I S : Finset (Fin m)}
    (hSI : S ⊆ I) (hup : UpwardClosed I S) :
    upperTail I ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hSI)⟩ = S := by
  let r : Fin (I.card + 1) := ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hSI)⟩
  refine Finset.eq_of_subset_of_card_le (fun x hxT ↦ ?_) ?_
  · have hxI : x ∈ I := upperTail_subset I r hxT
    have hle : I.card - S.card ≤ rankIn I x := (Finset.mem_filter.mp hxT).2
    by_contra hxS
    have hsub : I.filter (fun y ↦ y < x) ⊆ (I \ S).erase x := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyI, hyx⟩
      refine Finset.mem_erase.mpr ⟨hyx.ne, Finset.mem_sdiff.mpr ⟨hyI, fun hyS ↦ ?_⟩⟩
      exact hxS (hup y hyI x hxI hyx hyS)
    have hcard_lt : rankIn I x < (I \ S).card :=
      (Finset.card_le_card hsub).trans_lt
        (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hxI, hxS⟩))
    rw [Finset.card_sdiff_of_subset hSI] at hcard_lt
    omega
  · rw [card_upperTail I r]

private theorem card_powerset_filter_upwardClosed {m : ℕ} (I : Finset (Fin m)) :
    (I.powerset.filter (UpwardClosed I)).card = I.card + 1 := by
  symm
  calc I.card + 1 = Fintype.card (Fin (I.card + 1)) := (Fintype.card_fin _).symm
    _ = (Finset.univ : Finset (Fin (I.card + 1))).card := (Finset.card_univ).symm
    _ = (I.powerset.filter (UpwardClosed I)).card := by
      refine Finset.card_bij
        (fun (r : Fin (I.card + 1)) _ ↦ upperTail I r)
        (fun r _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (upperTail_subset I r), upperTail_upwardClosed I r⟩)
        (fun r₁ _ r₂ _ heq ↦ Fin.ext <| by
          have hc := congrArg Finset.card heq
          simpa only [card_upperTail] using hc)
        (fun S hS ↦ ?_)
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hup⟩
      have hSI : S ⊆ I := Finset.mem_powerset.mp hSpow
      let r : Fin (I.card + 1) := ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hSI)⟩
      exact ⟨r, Finset.mem_univ r, upperTail_card_eq_of_upwardClosed hSI hup⟩

/-- Exact count of subsets `A : Finset (Fin m)` for which `I : Finset (Fin m)` is an independent
set in `permHasseGraph (gadgetPerm A)`. -/
theorem card_filter_isIndepSet_permHasseGraph_gadgetPerm {m : ℕ} (I : Finset (Fin m)) :
    ((Finset.univ : Finset (Finset (Fin m))).filter fun A ↦
      (permHasseGraph (gadgetPerm A)).IsIndepSet (I : Set (Fin m))).card =
      (I.card + 1) * 2 ^ (m - I.card) := by
  let L : Finset (Finset (Fin m)) := I.powerset.filter (UpwardClosed I)
  let R : Finset (Finset (Fin m)) := (Finset.univ \ I).powerset
  have hbij : ((Finset.univ : Finset (Finset (Fin m))).filter fun A ↦
      (permHasseGraph (gadgetPerm A)).IsIndepSet (I : Set (Fin m))).card = (L ×ˢ R).card := by
    refine Finset.card_bij
      (fun A _ ↦ (A ∩ I, A \ I))
      (fun A hA ↦ ?_)
      (fun A₁ _ A₂ _ heq ↦ ?_)
      (fun p hp ↦ ?_)
    · have hind := (isIndepSet_permHasseGraph_gadgetPerm_iff A I).mp
        (Finset.mem_filter.mp hA).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, fun i hi j hj hij hiAI ↦ ?_⟩,
        Finset.mem_powerset.mpr fun x hx ↦ ?_⟩
      · exact Finset.mem_inter.mpr ⟨hind i hi j hj hij (Finset.mem_inter.mp hiAI).1, hj⟩
      · rcases Finset.mem_sdiff.mp hx with ⟨_, hxI⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩
    · have h1 : A₁ ∩ I = A₂ ∩ I := congrArg Prod.fst heq
      have h2 : A₁ \ I = A₂ \ I := congrArg Prod.snd heq
      ext x
      by_cases hxI : x ∈ I
      · have : x ∈ A₁ ∩ I ↔ x ∈ A₂ ∩ I := by rw [h1]
        simpa only [Finset.mem_inter, hxI, and_true] using this
      · have : x ∈ A₁ \ I ↔ x ∈ A₂ \ I := by rw [h2]
        simpa only [Finset.mem_sdiff, hxI, not_false_eq_true, and_true] using this
    · rcases Finset.mem_product.mp hp with ⟨hpL, hpR⟩
      rcases Finset.mem_filter.mp hpL with ⟨hp1_pow, hup⟩
      have hp1I : p.1 ⊆ I := Finset.mem_powerset.mp hp1_pow
      have hp2I : p.2 ⊆ Finset.univ \ I := Finset.mem_powerset.mp hpR
      have hinter : (p.1 ∪ p.2) ∩ I = p.1 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨fun ⟨hx12, hxI⟩ ↦ hx12.elim id fun hx2 ↦
          absurd hxI (Finset.mem_sdiff.mp (hp2I hx2)).2, fun hx1 ↦ ⟨Or.inl hx1, hp1I hx1⟩⟩
      have hsdiff : (p.1 ∪ p.2) \ I = p.2 := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        refine ⟨fun ⟨hx12, hxI⟩ ↦ hx12.elim (fun hx1 ↦ absurd (hp1I hx1) hxI) id,
          fun hx2 ↦ ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hp2I hx2)).2⟩⟩
      refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hinter hsdiff⟩
      rw [isIndepSet_permHasseGraph_gadgetPerm_iff]
      intro i hi j hj hij hi12
      have hi1 : i ∈ p.1 := by
        have : i ∈ (p.1 ∪ p.2) ∩ I := Finset.mem_inter.mpr ⟨hi12, hi⟩
        rwa [hinter] at this
      exact Finset.mem_union_left _ (hup i hi j hj hij hi1)
  rw [hbij, Finset.card_product, card_powerset_filter_upwardClosed I]
  have hR : R.card = 2 ^ (m - I.card) := by
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin]
  rw [hR]

/-- Uniform probability of a decidable predicate `P` on a finite sample space `Ω`,
defined as `|{ω : Ω | P ω}| / |Ω|` (with the standard real division totalization `0` when `Ω` is
empty). -/
noncomputable def uniformProb {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

theorem uniformProb_def {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) :=
  rfl

/-- Uniform probability is always nonnegative. -/
theorem uniformProb_nonneg {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    0 ≤ uniformProb P := by
  unfold uniformProb
  positivity

/-- Uniform probability is always at most `1`. -/
theorem uniformProb_le_one {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    uniformProb P ≤ 1 := by
  unfold uniformProb
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Monotonicity of uniform finite probability under pointwise implication. -/
theorem uniformProb_mono {Ω : Type*} [Fintype Ω]
    {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ω, P ω → Q ω) :
    uniformProb P ≤ uniformProb Q := by
  unfold uniformProb
  gcongr
  exact fun hP ↦ hPQ _ hP

/-- Complement rule `ℙ[¬ P] = 1 - ℙ[P]` for uniform finite probability on a nonempty space `Ω`. -/
theorem uniformProb_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] :
    uniformProb (fun ω ↦ ¬ P ω) = 1 - uniformProb P := by
  unfold uniformProb
  have hsum : (Finset.univ.filter P).card + (Finset.univ.filter fun ω ↦ ¬ P ω).card =
      Fintype.card Ω := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsumR : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter fun ω ↦ ¬ P ω).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hsum
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, add_comm, ← add_div, hsumR, div_self hpos]

/-- If `ℙ[P] < 1` on a nonempty finite space `Ω`, there exists an outcome `ω : Ω` satisfying
`¬ P ω`. -/
theorem exists_of_uniformProb_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Ω → Prop} [DecidablePred P] (hP : uniformProb P < 1) :
    ∃ ω : Ω, ¬ P ω := by
  by_contra hall
  push Not at hall
  have hfilter : Finset.univ.filter P = Finset.univ :=
    Finset.filter_true_of_mem fun ω _ ↦ hall ω
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hone : uniformProb P = 1 := by
    rw [uniformProb_def, hfilter, Finset.card_univ, div_self hpos]
  linarith

/-- Finite union bound `ℙ[∃ i ∈ s, P i] ≤ ∑ i ∈ s, ℙ[P i]` for uniform finite probability. -/
theorem uniformProb_biUnion_le {Ω ι : Type*} [Fintype Ω]
    (s : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred fun ω ↦ ∃ i ∈ s, P i ω] :
    uniformProb (fun ω ↦ ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, uniformProb (P i) := by
  classical
  unfold uniformProb
  have hsub : (Finset.univ.filter fun ω ↦ ∃ i ∈ s, P i ω) ⊆
      s.biUnion fun i ↦ Finset.univ.filter (P i) := by
    intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨_, i, his, hPi⟩
    exact Finset.mem_biUnion.mpr ⟨i, his, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hPi⟩⟩
  have hcard : ((Finset.univ.filter fun ω ↦ ∃ i ∈ s, P i ω).card : ℝ) ≤
      ∑ i ∈ s, ((Finset.univ.filter (P i)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

/-- Under a uniformly random subset `A : Finset (Fin m)`, the probability that `I : Finset (Fin m)`
is an independent set in the Hasse diagram of `gadgetPerm A` equals `(|I| + 1) * 2 ^ (-|I|)`. -/
theorem prob_isIndepSet_permHasseGraph_gadgetPerm {m : ℕ} (I : Finset (Fin m)) :
    uniformProb (fun A : Finset (Fin m) ↦
      (permHasseGraph (gadgetPerm A)).IsIndepSet (I : Set (Fin m))) =
      ((I.card : ℝ) + 1) * (2 : ℝ) ^ (-(I.card : ℝ)) := by
  rw [uniformProb_def, card_filter_isIndepSet_permHasseGraph_gadgetPerm I,
    Fintype.card_finset, Fintype.card_fin]
  have hI_le : I.card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ I
  have hm_split : (2 : ℝ) ^ m = (2 : ℝ) ^ I.card * (2 : ℝ) ^ (m - I.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hI_le]
  have hrpow : (2 : ℝ) ^ (-(I.card : ℝ)) = ((2 : ℝ) ^ I.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hne : (2 : ℝ) ^ (m - I.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  rw [hm_split, hrpow, mul_div_mul_right _ _ hne, div_eq_mul_inv]

end Papers.arxiv_2609_01439
