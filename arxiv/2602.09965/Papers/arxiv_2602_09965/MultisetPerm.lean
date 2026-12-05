module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin

/-!
# Multiset Permutations, Group Actions, and Subset Partitions

Formalization of the canonical carrier `MultisetPerm k ℓ` for $\ell$-set permutations $V_k^\ell$ of
length $k\ell$ over $[k] = \{0, \dots, k - 1\}$, together with the canonical word
$0^\ell 1^\ell \cdots (k - 1)^\ell$, position and symbol group actions, star transpositions at
position `0`, first-entry subsets $S_i^k$, and pair-matching subsets $\Sigma_i^k$ from Sections 2,
3, and 7 of Italo J. Dejter, *"List and total colorings of multiset permutation graphs"*
(`arXiv:2602.09965`, `te021026.tex`).

## Main declarations

- `MultisetPerm`, `MultisetPerm.instFunLike`, `MultisetPerm.ext`, `MultisetPerm.instDecidableEq`,
  `MultisetPerm.equivSubtype`, `MultisetPerm.instFintype`, `MultisetPerm.instNonempty`: canonical
  carrier for $\ell$-set permutations on `k` symbols.
- `MultisetPerm.canonicalWord`, `MultisetPerm.canonicalWord_apply`,
  `MultisetPerm.canonicalWord_finProdFinEquiv`: canonical word $0^\ell 1^\ell \cdots (k - 1)^\ell$.
- `MultisetPerm.permAct`, `MultisetPerm.swapPos`, `MultisetPerm.symbolPermAct`,
  `MultisetPerm.zeroFin`, `MultisetPerm.swapZero`: right position-permutation action, position
  swaps, left symbol-permutation action, and star transpositions at position `0`.
- `MultisetPerm.firstEntrySet`, `MultisetPerm.pairwiseDisjoint_firstEntrySet`,
  `MultisetPerm.iUnion_firstEntrySet`: vertex subsets $S_i^k$ partitioning `MultisetPerm k ℓ`.
- `MultisetPerm.sigmaSet`, `MultisetPerm.existsUnique_eq_zero_of_two`,
  `MultisetPerm.pairwiseDisjoint_sigmaSet`, `MultisetPerm.iUnion_sigmaSet`: pair-matching subsets
  $\Sigma_i^k$ ($i \ne 0$) partitioning `MultisetPerm k 2`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 2 (`\label{s2}`, lines 101–128): `MultisetPerm`, `MultisetPerm.permAct`,
  `MultisetPerm.swapPos`, `MultisetPerm.zeroFin`, `MultisetPerm.swapZero`,
  `MultisetPerm.firstEntrySet`, `MultisetPerm.sigmaSet`.
- Section 3 (`\label{Galphak}`, lines 129–151): `MultisetPerm.canonicalWord`,
  `MultisetPerm.pairwiseDisjoint_firstEntrySet`, `MultisetPerm.iUnion_firstEntrySet`.
- Section 7 (`\label{s3}`, lines 328–344): `MultisetPerm.existsUnique_eq_zero_of_two`,
  `MultisetPerm.pairwiseDisjoint_sigmaSet`, `MultisetPerm.iUnion_sigmaSet`.

-/

@[expose] public section

namespace Papers.arxiv_2602_09965

/-- An `ℓ`-set permutation on `k` symbols: a length-`(k * ℓ)` word over `Fin k` in which every
symbol `i : Fin k` occurs at exactly `ℓ` positions. -/
structure MultisetPerm (k ℓ : ℕ) where
  /-- The underlying word `Fin (k * ℓ) → Fin k`. -/
  toFun : Fin (k * ℓ) → Fin k
  /-- Each symbol `i : Fin k` occurs at exactly `ℓ` positions. -/
  card_filter_eq (i : Fin k) : (Finset.univ.filter fun j ↦ toFun j = i).card = ℓ

namespace MultisetPerm

/-! ### 1. Carrier instances, extensionality, and canonical word -/

/-- Function-like coercion `MultisetPerm k ℓ → (Fin (k * ℓ) → Fin k)`. -/
instance instFunLike (k ℓ : ℕ) : FunLike (MultisetPerm k ℓ) (Fin (k * ℓ)) (Fin k) where
  coe v := v.toFun
  coe_injective u v h := by
    cases u
    cases v
    congr 1

/-- Extensionality for `MultisetPerm k ℓ` by pointwise evaluation. -/
@[ext]
theorem ext {k ℓ : ℕ} {u v : MultisetPerm k ℓ} (h : ∀ j, u j = v j) : u = v :=
  DFunLike.ext u v h

@[simp]
theorem coe_mk {k ℓ : ℕ} (f : Fin (k * ℓ) → Fin k)
    (hf : ∀ i : Fin k, (Finset.univ.filter fun j ↦ f j = i).card = ℓ) (j : Fin (k * ℓ)) :
    (⟨f, hf⟩ : MultisetPerm k ℓ) j = f j :=
  rfl

@[simp]
theorem toFun_eq_coe {k ℓ : ℕ} (v : MultisetPerm k ℓ) : v.toFun = v :=
  rfl

@[simp]
theorem card_filter_coe_eq {k ℓ : ℕ} (v : MultisetPerm k ℓ) (i : Fin k) :
    (Finset.univ.filter fun j ↦ v j = i).card = ℓ :=
  v.card_filter_eq i

/-- Decidable equality on `MultisetPerm k ℓ` induced by pointwise evaluation on `Fin (k * ℓ)`. -/
instance instDecidableEq (k ℓ : ℕ) : DecidableEq (MultisetPerm k ℓ) :=
  fun u v ↦ decidable_of_iff (∀ j, u j = v j) ⟨fun h ↦ ext h, fun h _ ↦ h ▸ rfl⟩

/-- Equivalence between `MultisetPerm k ℓ` and the subtype of `Fin (k * ℓ) → Fin k` words with
each symbol occurring `ℓ` times. -/
def equivSubtype (k ℓ : ℕ) :
    MultisetPerm k ℓ ≃
      { f : Fin (k * ℓ) → Fin k //
        ∀ i : Fin k, (Finset.univ.filter fun j ↦ f j = i).card = ℓ } where
  toFun v := ⟨v.toFun, v.card_filter_eq⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivSubtype_apply_coe {k ℓ : ℕ} (v : MultisetPerm k ℓ) :
    ((equivSubtype k ℓ v : Fin (k * ℓ) → Fin k)) = v :=
  rfl

@[simp]
theorem equivSubtype_symm_apply {k ℓ : ℕ}
    (f : { f : Fin (k * ℓ) → Fin k //
      ∀ i : Fin k, (Finset.univ.filter fun j ↦ f j = i).card = ℓ }) (j : Fin (k * ℓ)) :
    (equivSubtype k ℓ).symm f j = f.1 j :=
  rfl

/-- Finite type instance on `MultisetPerm k ℓ` transferred from `equivSubtype`. -/
instance instFintype (k ℓ : ℕ) : Fintype (MultisetPerm k ℓ) :=
  Fintype.ofEquiv _ (equivSubtype k ℓ).symm

/-- The canonical `ℓ`-set permutation $0^\ell 1^\ell \cdots (k - 1)^\ell$, defined for `0 < ℓ` by
dividing position indices by `ℓ`. -/
def canonicalWord (k ℓ : ℕ) (hℓ : 0 < ℓ) : MultisetPerm k ℓ where
  toFun j := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm k ℓ))⟩
  card_filter_eq i := by
    let f : Fin (k * ℓ) → Fin k :=
      fun j ↦ ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm k ℓ))⟩
    change (Finset.univ.filter fun j ↦ f j = i).card = ℓ
    symm
    trans (Finset.univ : Finset (Fin ℓ)).card
    · exact (Finset.card_fin ℓ).symm
    · refine Finset.card_bij (fun r _ ↦ finProdFinEquiv (i, r))
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩)
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2)
        (fun j hj ↦ ?_)
      · simp only [f, finProdFinEquiv_apply_val]
        rw [Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
      · have hjeq : j.val / ℓ = i.val := by
          simpa [f, Fin.ext_iff] using (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val % ℓ, Nat.mod_lt _ hℓ⟩, Finset.mem_univ _, Fin.ext ?_⟩
        simp only [finProdFinEquiv_apply_val]
        rw [← hjeq, Nat.mod_add_div]

@[simp]
theorem canonicalWord_apply (k ℓ : ℕ) (hℓ : 0 < ℓ) (j : Fin (k * ℓ)) :
    canonicalWord k ℓ hℓ j =
      ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm k ℓ))⟩ :=
  rfl

/-- Evaluation of `canonicalWord` on a block-offset pair `finProdFinEquiv (i, r)`. -/
theorem canonicalWord_finProdFinEquiv (k ℓ : ℕ) (hℓ : 0 < ℓ) (i : Fin k) (r : Fin ℓ) :
    canonicalWord k ℓ hℓ (finProdFinEquiv (i, r)) = i := by
  refine Fin.ext ?_
  simp only [canonicalWord_apply, finProdFinEquiv_apply_val, Fin.val_mk]
  rw [Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt r.isLt, Nat.zero_add]

/-- Every `MultisetPerm k ℓ` is nonempty, witnessed at `0 < ℓ` by `canonicalWord k ℓ hℓ`. -/
instance instNonempty (k ℓ : ℕ) : Nonempty (MultisetPerm k ℓ) := by
  cases ℓ with
  | zero =>
    refine ⟨⟨fun j ↦ absurd j.isLt (by omega), fun i ↦ ?_⟩⟩
    have hempty : (Finset.univ : Finset (Fin (k * 0))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j
      exact absurd j.isLt (by omega)
    simp
  | succ n => exact ⟨canonicalWord k (n + 1) (Nat.succ_pos n)⟩

/-! ### 2. Position and symbol actions, and star transpositions -/

/-- Right action of position permutations `Equiv.Perm (Fin (k * ℓ))` on `MultisetPerm k ℓ` by
precomposition `v ∘ σ`. -/
def permAct {k ℓ : ℕ} (v : MultisetPerm k ℓ) (σ : Equiv.Perm (Fin (k * ℓ))) :
    MultisetPerm k ℓ where
  toFun j := v (σ j)
  card_filter_eq i := by
    trans (Finset.univ.filter fun j ↦ v j = i).card
    · refine Finset.card_bij (fun j _ ↦ σ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    · exact v.card_filter_eq i

@[simp, grind =]
theorem permAct_apply {k ℓ : ℕ} (v : MultisetPerm k ℓ) (σ : Equiv.Perm (Fin (k * ℓ)))
    (j : Fin (k * ℓ)) :
    v.permAct σ j = v (σ j) :=
  rfl

@[simp, grind =]
theorem permAct_one {k ℓ : ℕ} (v : MultisetPerm k ℓ) : v.permAct 1 = v :=
  ext fun _ ↦ rfl

/-- Associativity of the right action `MultisetPerm.permAct`. -/
theorem permAct_mul {k ℓ : ℕ} (v : MultisetPerm k ℓ) (σ₁ σ₂ : Equiv.Perm (Fin (k * ℓ))) :
    v.permAct (σ₁ * σ₂) = (v.permAct σ₁).permAct σ₂ :=
  ext fun _ ↦ rfl

@[simp]
theorem permAct_inv_permAct {k ℓ : ℕ} (v : MultisetPerm k ℓ) (σ : Equiv.Perm (Fin (k * ℓ))) :
    (v.permAct σ).permAct σ⁻¹ = v := by
  rw [← permAct_mul, mul_inv_cancel, permAct_one]

@[simp]
theorem permAct_permAct_inv {k ℓ : ℕ} (v : MultisetPerm k ℓ) (σ : Equiv.Perm (Fin (k * ℓ))) :
    (v.permAct σ⁻¹).permAct σ = v := by
  rw [← permAct_mul, inv_mul_cancel, permAct_one]

/-- Injectivity of `v ↦ v.permAct σ` for a fixed permutation `σ`. -/
theorem permAct_injective {k ℓ : ℕ} (σ : Equiv.Perm (Fin (k * ℓ))) :
    Function.Injective (fun v : MultisetPerm k ℓ ↦ v.permAct σ) := fun u v h ↦ by
  have := congrArg (fun w : MultisetPerm k ℓ ↦ w.permAct σ⁻¹) h
  simpa using this

/-- Swap two positions `a, b : Fin (k * ℓ)` in `v : MultisetPerm k ℓ`. -/
def swapPos {k ℓ : ℕ} (v : MultisetPerm k ℓ) (a b : Fin (k * ℓ)) : MultisetPerm k ℓ :=
  v.permAct (Equiv.swap a b)

@[simp, grind =]
theorem swapPos_apply {k ℓ : ℕ} (v : MultisetPerm k ℓ) (a b j : Fin (k * ℓ)) :
    v.swapPos a b j = v (Equiv.swap a b j) :=
  rfl

@[simp]
theorem swapPos_self {k ℓ : ℕ} (v : MultisetPerm k ℓ) (a : Fin (k * ℓ)) :
    v.swapPos a a = v := by
  rw [swapPos, Equiv.swap_self, ← Equiv.Perm.one_def, permAct_one]

/-- Commutativity of swapping two positions `a` and `b`. -/
theorem swapPos_comm {k ℓ : ℕ} (v : MultisetPerm k ℓ) (a b : Fin (k * ℓ)) :
    v.swapPos a b = v.swapPos b a := by
  simp [swapPos, Equiv.swap_comm]

@[simp]
theorem swapPos_swapPos {k ℓ : ℕ} (v : MultisetPerm k ℓ) (a b : Fin (k * ℓ)) :
    (v.swapPos a b).swapPos a b = v := by
  rw [swapPos, swapPos, ← permAct_mul, Equiv.swap_mul_self, permAct_one]

/-- Left action of symbol permutations `Equiv.Perm (Fin k)` on `MultisetPerm k ℓ` by
postcomposition `τ ∘ v`. -/
def symbolPermAct {k ℓ : ℕ} (τ : Equiv.Perm (Fin k)) (v : MultisetPerm k ℓ) :
    MultisetPerm k ℓ where
  toFun j := τ (v j)
  card_filter_eq i := by
    trans (Finset.univ.filter fun j ↦ v j = τ.symm i).card
    · congr 1
      ext j
      simp [Iff.symm (τ.eq_symm_apply)]
    · exact v.card_filter_eq (τ.symm i)

@[simp, grind =]
theorem symbolPermAct_apply {k ℓ : ℕ} (τ : Equiv.Perm (Fin k)) (v : MultisetPerm k ℓ)
    (j : Fin (k * ℓ)) :
    symbolPermAct τ v j = τ (v j) :=
  rfl

@[simp, grind =]
theorem symbolPermAct_one {k ℓ : ℕ} (v : MultisetPerm k ℓ) : symbolPermAct 1 v = v :=
  ext fun _ ↦ rfl

/-- Associativity of the left action `MultisetPerm.symbolPermAct`. -/
theorem symbolPermAct_mul {k ℓ : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin k)) (v : MultisetPerm k ℓ) :
    symbolPermAct (τ₁ * τ₂) v = symbolPermAct τ₁ (symbolPermAct τ₂ v) :=
  ext fun _ ↦ rfl

/-- Commutation of the left symbol action and the right position action. -/
theorem symbolPermAct_permAct {k ℓ : ℕ} (τ : Equiv.Perm (Fin k)) (v : MultisetPerm k ℓ)
    (σ : Equiv.Perm (Fin (k * ℓ))) :
    symbolPermAct τ (v.permAct σ) = (symbolPermAct τ v).permAct σ :=
  rfl

/-- Position-0 index in `Fin (k * ℓ)` for positive `k` and `ℓ`. -/
def zeroFin {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) : Fin (k * ℓ) :=
  ⟨0, Nat.mul_pos hk hℓ⟩

@[simp]
theorem val_zeroFin {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) : (zeroFin hk hℓ).val = 0 :=
  rfl

/-- Star transposition at position `0`: swap position `0` with position `i` in `v`. -/
def swapZero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ) (i : Fin (k * ℓ)) :
    MultisetPerm k ℓ :=
  v.permAct (Equiv.swap (zeroFin hk hℓ) i)

@[simp, grind =]
theorem swapZero_apply {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ)
    (i j : Fin (k * ℓ)) :
    swapZero hk hℓ v i j = v (Equiv.swap (zeroFin hk hℓ) i j) :=
  rfl

@[simp]
theorem swapZero_swapZero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ)
    (i : Fin (k * ℓ)) :
    swapZero hk hℓ (swapZero hk hℓ v i) i = v := by
  rw [swapZero, swapZero, ← permAct_mul, Equiv.swap_mul_self, permAct_one]

@[simp]
theorem swapZero_self {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ) :
    swapZero hk hℓ v (zeroFin hk hℓ) = v := by
  rw [swapZero, Equiv.swap_self, ← Equiv.Perm.one_def, permAct_one]

/-- Entry at position `0` after a star transposition at `i`. -/
theorem swapZero_apply_zeroFin {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ)
    (i : Fin (k * ℓ)) :
    swapZero hk hℓ v i (zeroFin hk hℓ) = v i := by
  simp

/-- Entry at position `i` after a star transposition at `i`. -/
theorem swapZero_apply_self {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ)
    (i : Fin (k * ℓ)) :
    swapZero hk hℓ v i i = v (zeroFin hk hℓ) := by
  simp

/-- Unchanged entries away from `0` and `i` under `swapZero`. -/
theorem swapZero_apply_of_ne {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ)
    {i j : Fin (k * ℓ)} (hj0 : j ≠ zeroFin hk hℓ) (hji : j ≠ i) :
    swapZero hk hℓ v i j = v j := by
  simp [Equiv.swap_apply_of_ne_of_ne hj0 hji]

/-- A star transposition changes `v` whenever `v i ≠ v (zeroFin hk hℓ)`. -/
theorem swapZero_ne_self_of_ne {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {v : MultisetPerm k ℓ}
    {i : Fin (k * ℓ)} (h : v i ≠ v (zeroFin hk hℓ)) :
    swapZero hk hℓ v i ≠ v := by
  intro heq
  apply h
  have := congrArg (fun w : MultisetPerm k ℓ ↦ w (zeroFin hk hℓ)) heq
  simpa using this

/-! ### 3. First-entry subsets and pair-matching subsets -/

/-- The subset $S_i^k \subseteq V_k^\ell$ of `ℓ`-set permutations whose initial entry equals `i`. -/
def firstEntrySet (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k) : Set (MultisetPerm k ℓ) :=
  {v | v (zeroFin hk hℓ) = i}

@[simp]
theorem mem_firstEntrySet_iff (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k)
    (v : MultisetPerm k ℓ) :
    v ∈ firstEntrySet k ℓ hk hℓ i ↔ v (zeroFin hk hℓ) = i :=
  Iff.rfl

/-- Star transposition at position `j` lands in $S_i^k$ iff position `j` held symbol `i`. -/
theorem swapZero_mem_firstEntrySet_iff (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k)
    (v : MultisetPerm k ℓ) (j : Fin (k * ℓ)) :
    swapZero hk hℓ v j ∈ firstEntrySet k ℓ hk hℓ i ↔ v j = i := by
  simp

/-- The first-entry subsets `firstEntrySet k ℓ hk hℓ i` are pairwise disjoint across `i : Fin k`. -/
theorem pairwiseDisjoint_firstEntrySet (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (firstEntrySet k ℓ hk hℓ) := by
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun v hvi hvj ↦ ?_
  exact hij ((mem_firstEntrySet_iff k ℓ hk hℓ i v).mp hvi |>.symm.trans
    ((mem_firstEntrySet_iff k ℓ hk hℓ j v).mp hvj))

/-- The first-entry subsets `firstEntrySet k ℓ hk hℓ i` cover all of `MultisetPerm k ℓ`. -/
theorem iUnion_firstEntrySet (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) :
    (⋃ i : Fin k, firstEntrySet k ℓ hk hℓ i) = Set.univ := by
  ext v
  simp

/-- The subset $\Sigma_i^k \subseteq V_k^2$ of `2`-set permutations whose initial entry matches its
entry at position `i : Fin (2 * k)`. -/
def sigmaSet (k : ℕ) (hk : 0 < k) (i : Fin (2 * k)) : Set (MultisetPerm k 2) :=
  {v | v ⟨0, Nat.mul_pos hk two_pos⟩ = v (i.cast (Nat.mul_comm 2 k))}

@[simp]
theorem mem_sigmaSet_iff (k : ℕ) (hk : 0 < k) (i : Fin (2 * k)) (v : MultisetPerm k 2) :
    v ∈ sigmaSet k hk i ↔ v ⟨0, Nat.mul_pos hk two_pos⟩ = v (i.cast (Nat.mul_comm 2 k)) :=
  Iff.rfl

/-- Every `2`-set permutation `v : MultisetPerm k 2` (for `0 < k`) has a unique nonzero index
`i : Fin (2 * k)` whose entry agrees with the initial entry `v 0`. -/
theorem existsUnique_eq_zero_of_two {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2) :
    ∃! i : Fin (2 * k), i ≠ ⟨0, Nat.mul_pos two_pos hk⟩ ∧
      v ⟨0, Nat.mul_pos hk two_pos⟩ = v (i.cast (Nat.mul_comm 2 k)) := by
  let z : Fin (k * 2) := ⟨0, Nat.mul_pos hk two_pos⟩
  let S : Finset (Fin (k * 2)) := Finset.univ.filter fun j ↦ v j = v z
  have hScard : S.card = 2 := v.card_filter_eq (v z)
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hEraseCard : (S.erase z).card = 1 := by
    rw [Finset.card_erase_of_mem hzS, hScard]
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hEraseCard
  have hj₀Mem : j₀ ∈ S.erase z := by rw [hj₀]; exact Finset.mem_singleton_self j₀
  have hj₀Ne : j₀ ≠ z := (Finset.mem_erase.mp hj₀Mem).1
  have hj₀Eq : v z = v j₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀Mem).2).2.symm
  refine ⟨j₀.cast (Nat.mul_comm k 2), ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply hj₀Ne
    ext
    simpa [z] using congrArg Fin.val h0
  · simpa using hj₀Eq
  · intro i ⟨hiNe, hiEq⟩
    have hiCastMem : i.cast (Nat.mul_comm 2 k) ∈ S.erase z := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiEq.symm⟩⟩
      intro hcz
      apply hiNe
      ext
      simpa [z] using congrArg Fin.val hcz
    rw [hj₀, Finset.mem_singleton] at hiCastMem
    ext
    simpa using congrArg Fin.val hiCastMem

/-- The subsets `sigmaSet k hk i` for nonzero `i : Fin (2 * k)` are pairwise disjoint. -/
theorem pairwiseDisjoint_sigmaSet (k : ℕ) (hk : 0 < k) :
    ({ i : Fin (2 * k) | i ≠ ⟨0, Nat.mul_pos two_pos hk⟩ } : Set (Fin (2 * k))).PairwiseDisjoint
      (sigmaSet k hk) := by
  intro i hi j hj hij
  refine Set.disjoint_left.mpr fun v hvi hvj ↦ ?_
  obtain ⟨_, _, huniq⟩ := existsUnique_eq_zero_of_two hk v
  exact hij ((huniq i ⟨hi, hvi⟩).trans (huniq j ⟨hj, hvj⟩).symm)

/-- The subsets `sigmaSet k hk i` for nonzero `i : Fin (2 * k)` cover `MultisetPerm k 2`. -/
theorem iUnion_sigmaSet (k : ℕ) (hk : 0 < k) :
    (⋃ i ∈ ({ i : Fin (2 * k) | i ≠ ⟨0, Nat.mul_pos two_pos hk⟩ } : Set (Fin (2 * k))),
      sigmaSet k hk i) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_sigmaSet_iff, Set.mem_univ, iff_true]
  obtain ⟨i, hi, _⟩ := existsUnique_eq_zero_of_two hk v
  exact ⟨i, hi.1, hi.2⟩

end MultisetPerm

end Papers.arxiv_2602_09965
