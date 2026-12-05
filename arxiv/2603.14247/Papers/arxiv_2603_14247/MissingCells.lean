module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14247.EnumerationBound

/-!
# Missing Cells, Lifting Map, and Lemma `\label{lb}` (a)–(b)

Formalizes the remaining index definitions and Subsection 3.2 foundations of Datta, Dutta, and
Johnsen, *Towards the characterization of minimum weight codewords of Schubert codes*,
`arXiv:2603.14247v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Covers `\label{def1}` (e), Example (L473–475),
`\label{lb}` (a), missing-cell enumeration, and `\label{lb}` (b).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian

private lemma strictMono_fin_of_succ {ℓ m : ℕ} (f : Fin ℓ → Fin m)
    (h : ∀ j : ℕ, ∀ hj : j + 1 < ℓ,
      (f ⟨j, Nat.lt_of_succ_lt hj⟩ : ℕ) < (f ⟨j + 1, hj⟩ : ℕ)) : StrictMono f := by
  cases ℓ with
  | zero => intro i; exact i.elim0
  | succ _ =>
    exact Fin.strictMono_iff_lt_succ.2 fun i ↦ Fin.lt_def.mpr (h i.1 (Nat.succ_lt_succ i.isLt))

private lemma sum_ite_gt_eq_sub {ℓ k : ℕ} (hk : k + 1 < ℓ) :
    ℓ - (k + 1) = ∑ i : Fin ℓ, if (i : ℕ) ≤ k then 0 else 1 := by
  have hset : (Finset.univ.filter fun i : Fin ℓ ↦ k < (i : ℕ)) =
      Finset.Ioi ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
  rw [show ℓ - (k + 1) = ℓ - 1 - k by omega, ← Fin.card_Ioi ⟨k, Nat.lt_of_succ_lt hk⟩,
    ← hset, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) ≤ k <;> simp [hi, Nat.lt_of_not_ge]

private lemma schubertDim_add_of_eq_except_one {ℓ m₁ m₂ : ℕ}
    (γ₁ : Fin ℓ ↪o Fin m₁) (γ₂ : Fin ℓ ↪o Fin m₂) (p : Fin ℓ) (d : ℕ)
    (hother : ∀ i : Fin ℓ, i ≠ p → (γ₁ i : ℕ) = (γ₂ i : ℕ))
    (hp : (γ₁ p : ℕ) + d = (γ₂ p : ℕ)) :
    Grassmannian.schubertDim γ₁ + d = Grassmannian.schubertDim γ₂ := by
  rw [Grassmannian.schubertDim_def, Grassmannian.schubertDim_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hsum : ∑ i ∈ Finset.univ.erase p, ((γ₁ i : ℕ) - (i : ℕ)) =
      ∑ i ∈ Finset.univ.erase p, ((γ₂ i : ℕ) - (i : ℕ)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.mem_erase.mp hi).1]
  have hp1 := Grassmannian.val_le_orderEmbedding_apply γ₁ p; rw [hsum]; omega

/-! ### 1. Prefix Cells, Example (L473–475), Hyperplane Flag, and Lemma `\label{lemcell}` -/

section PrefixAndRestriction

/-- Definition `\label{def1}` (e): generalized prefix Schubert cell `C_γ^{(k)}(ℓ, V_m, b)`. -/
def prefixSchubertCell {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (k : ℕ) (hk : k ≤ ℓ)
    (γ : Fin k ↪o Fin m) : Set (Grassmannian K ℓ V) :=
  {L | L ∈ Grassmannian.schubertSubvariety b α ∧
    prefixIndex k hk (Grassmannian.schubertIndex b L) = γ}

/-- Membership characterization of `prefixSchubertCell`. -/
theorem mem_prefixSchubertCell_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} {b : Module.Basis (Fin m) K V} {α : Fin ℓ ↪o Fin m} {k : ℕ} {hk : k ≤ ℓ}
    {γ : Fin k ↪o Fin m} {L : Grassmannian K ℓ V} :
    L ∈ prefixSchubertCell b α k hk γ ↔
      L ∈ Grassmannian.schubertSubvariety b α ∧
        prefixIndex k hk (Grassmannian.schubertIndex b L) = γ := Iff.rfl

/-- Decomposition of `prefixSchubertCell` as a union of Schubert cells. -/
theorem prefixSchubertCell_eq_biUnion {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (k : ℕ) (hk : k ≤ ℓ)
    (γ : Fin k ↪o Fin m) :
    prefixSchubertCell b α k hk γ =
      ⋃ β ∈ Finset.Iic α,
        if prefixIndex k hk β = γ then Grassmannian.schubertCell b β else ∅ := by
  ext L
  simp only [mem_prefixSchubertCell_iff, Grassmannian.mem_schubertSubvariety_iff_schubertIndex_le,
    Set.mem_iUnion, Finset.mem_Iic, exists_prop]
  constructor
  · rintro ⟨hle, rfl⟩
    exact ⟨Grassmannian.schubertIndex b L, hle, by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact Grassmannian.mem_schubertCell_schubertIndex b L⟩
  · rintro ⟨β, hβα, hL⟩; split_ifs at hL with hp
    · rw [Grassmannian.schubertIndex_eq_of_mem_schubertCell hL]; exact ⟨hβα, hp⟩
    · exact False.elim hL

/-- Paper Example (L473–475): `α = (3, 4, 6, 7) ∈ I(4, 7)`, `0`-based `(2, 3, 5, 6)`. -/
def exampleAlpha₁ : Fin 4 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono ![2, 3, 5, 6] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Evaluation of `exampleAlpha₁`. -/
@[simp]
theorem exampleAlpha₁_apply (i : Fin 4) : exampleAlpha₁ i = ![2, 3, 5, 6] i := by rfl

/-- Paper Example (L473–475): `α = (3, 4, 6, 8) ∈ I(4, 8)`, `0`-based `(2, 3, 5, 7)`. -/
def exampleAlpha₂ : Fin 4 ↪o Fin 8 :=
  OrderEmbedding.ofStrictMono ![2, 3, 5, 7] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Evaluation of `exampleAlpha₂`. -/
@[simp]
theorem exampleAlpha₂_apply (i : Fin 4) : exampleAlpha₂ i = ![2, 3, 5, 7] i := by rfl

/-- `exampleAlpha₁` is non-consecutive. -/
theorem exampleAlpha₁_not_isConsecutive : ¬ IsConsecutive exampleAlpha₁ := fun h ↦ by
  have h1 := (isConsecutive_def _).mp h ⟨1, by decide⟩ (by decide); simp at h1

/-- `exampleAlpha₂` is non-consecutive. -/
theorem exampleAlpha₂_not_isConsecutive : ¬ IsConsecutive exampleAlpha₂ := fun h ↦ by
  have h2 := (isConsecutive_def _).mp h ⟨2, by decide⟩ (by decide); simp at h2

/-- Computation of `k`, `α'`, and `\widecheck{α}` for `exampleAlpha₁` and `exampleAlpha₂`. -/
theorem example_computations :
    (lastGapIndex exampleAlpha₁ = 1 ∧
      (∀ i : Fin 4, (schubertStepPred exampleAlpha₁ exampleAlpha₁_not_isConsecutive i : ℕ) =
        (![2, 3, 4, 5] : Fin 4 → ℕ) i) ∧
      (∀ i : Fin 3, (schubertTrunc exampleAlpha₁ i : ℕ) = (![2, 3, 5] : Fin 3 → ℕ) i)) ∧
    (lastGapIndex exampleAlpha₂ = 2 ∧
      (∀ i : Fin 4, (schubertStepPred exampleAlpha₂ exampleAlpha₂_not_isConsecutive i : ℕ) =
        (![2, 3, 5, 6] : Fin 4 → ℕ) i) ∧
      (∀ i : Fin 3, (schubertTrunc exampleAlpha₂ i : ℕ) = (![2, 3, 5] : Fin 3 → ℕ) i)) := by
  have hk1 : lastGapIndex exampleAlpha₁ = 1 :=
    (lastGapIndex_eq_iff exampleAlpha₁_not_isConsecutive 1).mpr
      ⟨by decide, by simp, fun j hj₀ hj₁ ↦ by
        have : j = 2 := by omega
        subst this; simp [exampleAlpha₁_apply]⟩
  have hk2 : lastGapIndex exampleAlpha₂ = 2 :=
    (lastGapIndex_eq_iff exampleAlpha₂_not_isConsecutive 2).mpr
      ⟨by decide, by simp, fun j hj₀ hj₁ ↦ by omega⟩
  refine ⟨⟨hk1, fun i ↦ ?_, fun i ↦ ?_⟩, ⟨hk2, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [schubertStepPred_def, hk1]; fin_cases i <;> simp [exampleAlpha₁_apply]
  · rw [val_schubertTrunc, exampleAlpha₁_apply]; fin_cases i <;> rfl
  · rw [schubertStepPred_def, hk2]; fin_cases i <;> simp [exampleAlpha₂_apply]
  · rw [val_schubertTrunc, exampleAlpha₂_apply]; fin_cases i <;> rfl

private def castPredEmb (m : ℕ) : Fin (m - 1) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (Fin.castLE (Nat.sub_le m 1)) fun _ _ h ↦ h

/-- Lifting `β : Fin ℓ ↪o Fin (m - 1)` into `Fin ℓ ↪o Fin m`. -/
def liftToFullEmb {ℓ m : ℕ} (β : Fin ℓ ↪o Fin (m - 1)) : Fin ℓ ↪o Fin m := β.trans (castPredEmb m)

/-- Coordinate value of `liftToFullEmb`. -/
@[simp]
theorem liftToFullEmb_apply {ℓ m : ℕ} (β : Fin ℓ ↪o Fin (m - 1)) (i : Fin ℓ) :
    (liftToFullEmb β i : ℕ) = (β i : ℕ) := by rfl

/-- Injectivity of `liftToFullEmb`. -/
theorem liftToFullEmb_injective (ℓ m : ℕ) :
    Function.Injective (liftToFullEmb (ℓ := ℓ) (m := m)) := fun _ _ h ↦
  DFunLike.ext _ _ fun i ↦ Fin.ext <| by
    simpa using congr_arg (fun f : Fin ℓ ↪o Fin m ↦ (f i : ℕ)) h

/-- Monotonicity equivalence for `liftToFullEmb`. -/
@[simp]
theorem liftToFullEmb_le_iff {ℓ m : ℕ} {β₁ β₂ : Fin ℓ ↪o Fin (m - 1)} :
    liftToFullEmb β₁ ≤ liftToFullEmb β₂ ↔ β₁ ≤ β₂ := forall_congr' fun _ ↦ Iff.rfl

/-- Definition `\label{def2}` (a): the `(m - 1)`-dimensional subspace `b.flag (m - 1)`. -/
noncomputable def hyperplaneSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) : Submodule K V :=
  b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩

/-- Definitional unfolding of `hyperplaneSubmodule`. -/
theorem hyperplaneSubmodule_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) :
    hyperplaneSubmodule b = b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩ := by rfl

private lemma truncBasis_mem_flag {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) (i : Fin (m - 1)) :
    b (castPredEmb m i) ∈ hyperplaneSubmodule b :=
  b.self_mem_flag (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; exact i.isLt))

private lemma truncBasis_li {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) :
    LinearIndependent K (fun i : Fin (m - 1) ↦
      (⟨b (castPredEmb m i), truncBasis_mem_flag b i⟩ : hyperplaneSubmodule b)) :=
  LinearIndependent.of_comp (hyperplaneSubmodule b).subtype
    (b.linearIndependent.comp (castPredEmb m) (castPredEmb m).injective)

private lemma truncBasis_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) :
    ⊤ ≤ Submodule.span K (Set.range fun i : Fin (m - 1) ↦
      (⟨b (castPredEmb m i), truncBasis_mem_flag b i⟩ : hyperplaneSubmodule b)) := by
  rintro ⟨x, hx⟩ -; have hx' := hx
  have himg : b '' {t : Fin m | t.castSucc < ⟨m - 1, Nat.sub_lt_succ m 1⟩} =
      (hyperplaneSubmodule b).subtype '' Set.range (fun i : Fin (m - 1) ↦
        (⟨b (castPredEmb m i), truncBasis_mem_flag b i⟩ : hyperplaneSubmodule b)) := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc,
      Set.mem_range, Submodule.coe_subtype, exists_exists_eq_and]
    exact ⟨fun ⟨t, ht, he⟩ ↦ ⟨⟨t.1, ht⟩, by
        have hte : castPredEmb m ⟨t.1, ht⟩ = t := Fin.ext rfl
        rw [hte]; exact he⟩,
      fun ⟨i, he⟩ ↦ ⟨castPredEmb m i, i.isLt, he⟩⟩
  rw [hyperplaneSubmodule_def, Module.Basis.flag, himg, ← Submodule.map_span] at hx'
  rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
  exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

/-- Definition `\label{def2}` (b): restricted basis `b' = {v_0, ..., v_{m-2}}` of `V_{m-1}`. -/
noncomputable def truncBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) : Module.Basis (Fin (m - 1)) K (hyperplaneSubmodule b) :=
  Module.Basis.mk (truncBasis_li b) (truncBasis_span b)

/-- Coercion of `truncBasis b i` to `V` equals `b ⟨i.1, ...⟩`. -/
@[simp]
theorem coe_truncBasis_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) (i : Fin (m - 1)) :
    ((truncBasis b i : hyperplaneSubmodule b) : V) =
      b ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ := by
  change ((Module.Basis.mk (truncBasis_li b) (truncBasis_span b) i :
    hyperplaneSubmodule b) : V) = _
  rw [Module.Basis.coe_mk]; rfl

/-- Mapping the `j`-th flag subspace of `truncBasis b` into `V` yields `b.flag j`. -/
theorem map_truncBasis_flag {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) (j : Fin ((m - 1) + 1)) :
    ((truncBasis b).flag j).map (hyperplaneSubmodule b).subtype =
      b.flag ⟨j.1, by have hj := j.isLt; omega⟩ := by
  rw [Module.Basis.flag, Module.Basis.flag, Submodule.map_span]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype, Fin.lt_def,
    Fin.val_castSucc, exists_exists_and_eq_and, coe_truncBasis_apply]
  exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩, hi, he⟩,
    fun ⟨t, ht, he⟩ ↦ ⟨⟨t.1, lt_of_lt_of_le ht (Nat.le_of_lt_succ j.isLt)⟩, ht, he⟩⟩

/-- Lemma `\label{lemcell}`: under `Gr(ℓ, V_{m-1}) ↪ Gr(ℓ, V_m)`, `C_β(ℓ, V_{m-1}, b')` equals
`C_β(ℓ, V_m, b)`. -/
theorem schubertCell_subtype_eq_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (β : Fin ℓ ↪o Fin (m - 1)) :
    Grassmannian.map (hyperplaneSubmodule b).subtype (hyperplaneSubmodule b).injective_subtype ''
        Grassmannian.schubertCell (truncBasis b) β =
      Grassmannian.schubertCell b (liftToFullEmb β) := by
  let f := (hyperplaneSubmodule b).subtype
  have hf : Function.Injective f := (hyperplaneSubmodule b).injective_subtype
  have hdim_map : ∀ (W : Submodule K (hyperplaneSubmodule b)) (j : Fin ((m - 1) + 1)),
      Module.finrank K ↥((W.map f) ⊓ b.flag ⟨j.1, by have hj := j.isLt; omega⟩) =
        Module.finrank K ↥(W ⊓ (truncBasis b).flag j) := fun W j ↦ by
    rw [← map_truncBasis_flag b j, ← Submodule.map_inf _ hf]
    exact (Submodule.equivMapOfInjective f hf _).symm.finrank_eq
  ext L; constructor
  · rintro ⟨L', hL', rfl⟩
    rw [Grassmannian.mem_schubertCell_iff_finrank_inf_flag] at hL' ⊢; intro j
    by_cases hj : (j : ℕ) < (m - 1) + 1
    · rw [Grassmannian.map_submodule, hdim_map L'.submodule ⟨j.1, hj⟩, hL' ⟨j.1, hj⟩]
      congr 1
    · have hsub_le : (Grassmannian.map f hf L').submodule ≤ b.flag j := by
        rw [Grassmannian.map_submodule]
        refine le_trans (Submodule.map_subtype_le _ _) ?_
        rw [hyperplaneSubmodule_def]
        exact b.flag_mono (Fin.le_iff_val_le_val.mpr (by change m - 1 ≤ (j : ℕ); omega))
      rw [inf_of_le_left hsub_le, Grassmannian.finrank_submodule]
      have hfull : (Finset.univ.filter fun i : Fin ℓ ↦ (liftToFullEmb β i).castSucc < j) =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_castSucc, liftToFullEmb_apply]
        have hi : (β i : ℕ) < m - 1 := (β i).isLt
        have hj' : (m - 1) + 1 ≤ (j : ℕ) := Nat.le_of_not_lt hj
        exact iff_true_intro (lt_of_lt_of_le hi (Nat.le_trans (Nat.le_succ _) hj'))
      rw [hfull, Finset.card_univ, Fintype.card_fin]
  · intro hL
    have hLsub : L.submodule ≤ hyperplaneSubmodule b := by
      cases ℓ with
      | zero => rw [(Grassmannian.submodule_eq_bot_iff L).mpr rfl]; exact bot_le
      | succ k =>
        refine le_trans (Grassmannian.submodule_le_flag_of_mem_schubertSubvariety (Nat.succ_pos k)
          (Grassmannian.schubertCell_subset_schubertSubvariety b (liftToFullEmb β) hL)) ?_
        rw [hyperplaneSubmodule_def]
        exact b.flag_mono (Fin.le_iff_val_le_val.mpr
          (Nat.succ_le_of_lt (β ⟨k, Nat.lt_succ_self k⟩).isLt))
    let W' : Submodule K (hyperplaneSubmodule b) := L.submodule.comap f
    have hW'_map : W'.map f = L.submodule := Submodule.map_comap_eq_of_le (by
      rwa [Submodule.range_subtype])
    let eW : W' ≃ₗ[K] L.submodule :=
      (Submodule.equivMapOfInjective f hf W').trans (LinearEquiv.ofEq _ _ hW'_map)
    let L' : Grassmannian K ℓ (hyperplaneSubmodule b) :=
      ⟨W', ⟨eW.symm.finiteDimensional, by rw [eW.finrank_eq]; exact L.finrank_submodule⟩⟩
    refine ⟨L', ?_, Grassmannian.ext (by rw [Grassmannian.map_submodule]; exact hW'_map)⟩
    rw [Grassmannian.mem_schubertCell_iff_finrank_inf_flag] at hL ⊢; intro j
    have hj_lt : (j : ℕ) < m + 1 := by have := j.isLt; omega
    have hL'eq := hdim_map L'.submodule j
    change Module.finrank K ↥((W'.map f) ⊓ b.flag ⟨j.1, hj_lt⟩) = _ at hL'eq
    rw [hW'_map] at hL'eq; rw [← hL'eq, hL ⟨j.1, hj_lt⟩]; congr 1

/-- Schubert subvariety counterpart of Lemma `\label{lemcell}`. -/
theorem schubertSubvariety_subtype_eq_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α' : Fin ℓ ↪o Fin (m - 1)) :
    Grassmannian.map (hyperplaneSubmodule b).subtype (hyperplaneSubmodule b).injective_subtype ''
        Grassmannian.schubertSubvariety (truncBasis b) α' =
      Grassmannian.schubertSubvariety b (liftToFullEmb α') := by
  ext L; simp only [Set.mem_image, Grassmannian.mem_schubertSubvariety_iff_exists_cell]
  constructor
  · rintro ⟨L', ⟨β, hβα', hL'⟩, rfl⟩
    exact ⟨liftToFullEmb β, liftToFullEmb_le_iff.mpr hβα',
      schubertCell_subtype_eq_map b β ▸ ⟨L', hL', rfl⟩⟩
  · rintro ⟨γ, hγα', hL⟩
    let β : Fin ℓ ↪o Fin (m - 1) := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(γ i : ℕ), lt_of_le_of_lt (by simpa using Fin.le_iff_val_le_val.mp (hγα' i))
        (α' i).isLt⟩)
      (fun _ _ hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (γ.strictMono hij)))
    have hmem : L ∈ Grassmannian.schubertCell b (liftToFullEmb β) :=
      (DFunLike.ext _ _ fun _ ↦ Fin.ext rfl : liftToFullEmb β = γ) ▸ hL
    rw [← schubertCell_subtype_eq_map b β] at hmem; rcases hmem with ⟨L', hL', rfl⟩
    exact ⟨L', ⟨β, fun i ↦ Fin.le_iff_val_le_val.mpr
      (Fin.le_iff_val_le_val.mp (hγα' i)), hL'⟩, rfl⟩

/-- Definition `\label{def2}` (i): flag-dimension characterization of `Ω_{α'}(ℓ, V_{m-1}, b')`
inside `Gr(ℓ, V_m)`. -/
theorem mem_map_schubertSubvariety_stepPred_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α) (L : Grassmannian K ℓ V) :
    L ∈ Grassmannian.map (hyperplaneSubmodule b).subtype
        (hyperplaneSubmodule b).injective_subtype ''
        Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc) ↔
      (∀ i : Fin ℓ, (i : ℕ) ≤ lastGapIndex α →
        (i : ℕ) + 1 ≤ Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ)) ∧
      (∀ i : Fin ℓ, lastGapIndex α < (i : ℕ) →
        (i : ℕ) + 1 ≤ Module.finrank K ↥(L.submodule ⊓ b.flag (α i).castSucc)) := by
  rw [schubertSubvariety_subtype_eq_map, Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag]
  have hsucc : ∀ i : Fin ℓ, (i : ℕ) ≤ lastGapIndex α →
      (liftToFullEmb (schubertStepPred α hnc) i).succ = (α i).succ :=
    fun i hi ↦ Fin.ext (by simp [hi])
  have hcast : ∀ i : Fin ℓ, lastGapIndex α < (i : ℕ) →
      (liftToFullEmb (schubertStepPred α hnc) i).succ = (α i).castSucc := fun i hi ↦ by
    ext; simp only [Fin.val_succ, Fin.val_castSucc, liftToFullEmb_apply,
      schubertStepPred_apply_of_gt hnc hi]
    have := Grassmannian.val_le_orderEmbedding_apply α i; omega
  refine ⟨fun h ↦ ⟨fun i hi ↦ hsucc i hi ▸ h i, fun i hi ↦ hcast i hi ▸ h i⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  by_cases hi : (i : ℕ) ≤ lastGapIndex α
  · exact (hsucc i hi).symm ▸ h1 i hi
  · exact (hcast i (Nat.lt_of_not_ge hi)).symm ▸ h2 i (Nat.lt_of_not_ge hi)

/-- Definition `\label{def2}` (ii): flag-dimension characterization of `Ω_{\widecheck{α}}`. -/
theorem mem_schubertSubvariety_trunc_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) :
    L ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ↔
      ∀ i : Fin (ℓ - 1), (i : ℕ) + 1 ≤
        Module.finrank K ↥(L.submodule ⊓ (truncBasis b).flag (schubertTrunc α i).succ) :=
  Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag (truncBasis b) (schubertTrunc α) L

end PrefixAndRestriction

/-! ### 2. Lifting Map `φ`, Missing Cells, and Lemma `\label{lb}` (a)–(b) -/

section LiftingAndMissingCells

/-- Definition `\label{deflift}`: lifting map `φ : (Fin ℓ ↪o Fin (m - 1)) → (Fin ℓ ↪o Fin m)`
leaving `i ≤ lastGapIndex α` unchanged and shifting `i > lastGapIndex α` up by `+1`. -/
def liftIndex {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (β : Fin ℓ ↪o Fin (m - 1)) : Fin ℓ ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin ℓ ↦ ⟨if (i : ℕ) ≤ lastGapIndex α then (β i : ℕ) else (β i : ℕ) + 1, by
      have := (β i).isLt; have := lt_of_not_isConsecutive hnc; split_ifs <;> omega⟩)
    (fun i j hij ↦ Fin.lt_def.mpr (by
      have := Fin.lt_def.mp (β.strictMono hij); have := Fin.lt_def.mp hij
      dsimp only; split_ifs <;> omega))

/-- Definitional unfolding of `liftIndex`. -/
theorem liftIndex_def {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (β : Fin ℓ ↪o Fin (m - 1)) (i : Fin ℓ) :
    (liftIndex α hnc β i : ℕ) =
      if (i : ℕ) ≤ lastGapIndex α then (β i : ℕ) else (β i : ℕ) + 1 := by rfl

/-- Evaluation of `liftIndex` at `i ≤ lastGapIndex α`. -/
@[simp]
theorem liftIndex_apply_of_le {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (β : Fin ℓ ↪o Fin (m - 1)) {i : Fin ℓ} (hi : (i : ℕ) ≤ lastGapIndex α) :
    (liftIndex α hnc β i : ℕ) = (β i : ℕ) := by
  rw [liftIndex_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

/-- Evaluation of `liftIndex` at `lastGapIndex α < i`. -/
@[simp]
theorem liftIndex_apply_of_gt {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (β : Fin ℓ ↪o Fin (m - 1)) {i : Fin ℓ} (hi : lastGapIndex α < (i : ℕ)) :
    (liftIndex α hnc β i : ℕ) = (β i : ℕ) + 1 := by
  rw [liftIndex_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hi))]

/-- Injectivity of `liftIndex α hnc`. -/
theorem liftIndex_injective {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Function.Injective (liftIndex α hnc) := fun β₁ β₂ hEq ↦ DFunLike.ext _ _ fun i ↦ Fin.ext <| by
  have hi := congr_arg (fun f : Fin ℓ ↪o Fin m ↦ (f i : ℕ)) hEq
  by_cases hle : (i : ℕ) ≤ lastGapIndex α
  · rwa [liftIndex_apply_of_le hnc _ hle, liftIndex_apply_of_le hnc _ hle] at hi
  · have hgt := Nat.lt_of_not_ge hle
    rw [liftIndex_apply_of_gt hnc _ hgt, liftIndex_apply_of_gt hnc _ hgt] at hi; omega

/-- `liftIndex` sends `∇(α')` into `∇(α)`. -/
theorem liftIndex_le_of_le {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    {β : Fin ℓ ↪o Fin (m - 1)} (hβ : β ≤ schubertStepPred α hnc) :
    liftIndex α hnc β ≤ α := fun i ↦ Fin.le_iff_val_le_val.mpr <| by
  have h1 := Fin.le_iff_val_le_val.mp (hβ i)
  by_cases hi : (i : ℕ) ≤ lastGapIndex α
  · rw [liftIndex_apply_of_le hnc β hi]; rw [schubertStepPred_apply_of_le hnc hi] at h1; exact h1
  · have hgt := Nat.lt_of_not_ge hi
    rw [liftIndex_apply_of_gt hnc β hgt]; rw [schubertStepPred_apply_of_gt hnc hgt] at h1
    have := Grassmannian.val_le_orderEmbedding_apply α i; omega

/-- Dimension shift under `liftIndex`: `δ(φ(β)) = δ(β) + (ℓ - k)`. -/
theorem schubertDim_liftIndex {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (β : Fin ℓ ↪o Fin (m - 1)) :
    Grassmannian.schubertDim (liftIndex α hnc β) =
      Grassmannian.schubertDim β + (ℓ - (lastGapIndex α + 1)) := by
  rw [Grassmannian.schubertDim_def, Grassmannian.schubertDim_def,
    sum_ite_gt_eq_sub (lastGapIndex_add_one_lt hnc), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := Grassmannian.val_le_orderEmbedding_apply β i
  by_cases hi : (i : ℕ) ≤ lastGapIndex α
  · simp [hi]
  · rw [liftIndex_apply_of_gt hnc β (Nat.lt_of_not_ge hi)]
    rw [ite_eq_right hi]; omega

/-- Injectivity of the Schubert-cell assignment `β ↦ C_β(b)`. -/
theorem schubertCell_inj {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {β₁ β₂ : Fin ℓ ↪o Fin m} :
    Grassmannian.schubertCell b β₁ = Grassmannian.schubertCell b β₂ ↔ β₁ = β₂ :=
  ⟨fun h ↦ (Grassmannian.schubertIndex_eq_of_mem_schubertCell
    (Grassmannian.coordSubspace_mem_schubertCell b β₁)).symm.trans
    (Grassmannian.schubertIndex_eq_of_mem_schubertCell
      (h ▸ Grassmannian.coordSubspace_mem_schubertCell b β₁)),
   fun h ↦ h ▸ rfl⟩

/-- Definition `\label{deflift}` (`\Phi`): induced injective map on Schubert cells. -/
noncomputable def liftCell {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (C : {S : Set (Grassmannian K ℓ (hyperplaneSubmodule b)) //
      ∃ β ≤ schubertStepPred α hnc, S = Grassmannian.schubertCell (truncBasis b) β}) :
    {S : Set (Grassmannian K ℓ V) // ∃ γ ≤ α, S = Grassmannian.schubertCell b γ} :=
  ⟨Grassmannian.schubertCell b (liftIndex α hnc C.2.choose),
    ⟨liftIndex α hnc C.2.choose, liftIndex_le_of_le hnc C.2.choose_spec.1, rfl⟩⟩

/-- Evaluation of `liftCell` on a Schubert cell `C_β(b')`. -/
@[simp]
theorem liftCell_apply_schubertCell {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    {β : Fin ℓ ↪o Fin (m - 1)} (hβ : β ≤ schubertStepPred α hnc) :
    (liftCell b α hnc ⟨Grassmannian.schubertCell (truncBasis b) β, ⟨β, hβ, rfl⟩⟩).1 =
      Grassmannian.schubertCell b (liftIndex α hnc β) := by
  change Grassmannian.schubertCell b (liftIndex α hnc _) = _; congr 2
  exact ((schubertCell_inj (truncBasis b)).mp (Classical.choose_spec (⟨β, hβ, rfl⟩ :
    ∃ β' ≤ schubertStepPred α hnc,
      Grassmannian.schubertCell (truncBasis b) β =
        Grassmannian.schubertCell (truncBasis b) β')).2).symm

/-- Injectivity of `liftCell`. -/
theorem liftCell_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Function.Injective (liftCell b α hnc) := by
  rintro ⟨C₁, ⟨β₁, hβ₁, rfl⟩⟩ ⟨C₂, ⟨β₂, hβ₂, rfl⟩⟩ hEq
  have hcell : Grassmannian.schubertCell b (liftIndex α hnc β₁) =
      Grassmannian.schubertCell b (liftIndex α hnc β₂) := by
    have h1 := congr_arg Subtype.val hEq
    change (liftCell b α hnc ⟨Grassmannian.schubertCell (truncBasis b) β₁, ⟨β₁, hβ₁, rfl⟩⟩).1 =
      (liftCell b α hnc ⟨Grassmannian.schubertCell (truncBasis b) β₂, ⟨β₂, hβ₂, rfl⟩⟩).1 at h1
    rwa [liftCell_apply_schubertCell, liftCell_apply_schubertCell] at h1
  obtain rfl := liftIndex_injective α hnc ((schubertCell_inj b).mp hcell); rfl

/-- The set of missing Schubert cell indices `I₂ = ∇(α) \ φ(∇(α'))`. -/
noncomputable def missingCellIndices {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Finset (Fin ℓ ↪o Fin m) :=
  Finset.Iic α \ (Finset.Iic (schubertStepPred α hnc)).image (liftIndex α hnc)

/-- Exact characterization of `missingCellIndices`: `γ ≤ α` is missing iff `γ_{k+1} = γ_k + 1`. -/
theorem mem_missingCellIndices_iff {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    {γ : Fin ℓ ↪o Fin m} :
    γ ∈ missingCellIndices α hnc ↔
      γ ∈ Finset.Iic α ∧
        (γ ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) =
          (γ ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1 := by
  have hk₁ := lastGapIndex_add_one_lt hnc; have hk₀ := Nat.lt_of_succ_lt hk₁
  rw [missingCellIndices, Finset.mem_sdiff, Finset.mem_image]
  refine ⟨fun ⟨hγα, hnot⟩ ↦ ⟨hγα, ?_⟩, fun ⟨hγα, heq⟩ ↦ ⟨hγα, ?_⟩⟩
  · by_contra hne
    have hlt := Fin.lt_def.mp (γ.strictMono
      (Fin.lt_def.mpr (Nat.lt_succ_self _) :
        (⟨lastGapIndex α, hk₀⟩ : Fin ℓ) < ⟨lastGapIndex α + 1, hk₁⟩))
    let β : Fin ℓ ↪o Fin (m - 1) := OrderEmbedding.ofStrictMono
      (fun i : Fin ℓ ↦ ⟨if (i : ℕ) ≤ lastGapIndex α then (γ i : ℕ) else (γ i : ℕ) - 1, by
        have hlast := (γ ⟨ℓ - 1, by omega⟩).isLt
        split_ifs with hi
        · have hlt' := Fin.lt_def.mp (γ.strictMono
            (Fin.lt_def.mpr (by change (i : ℕ) < ℓ - 1; omega) : i < ⟨ℓ - 1, by omega⟩))
          omega
        · have := Grassmannian.val_le_orderEmbedding_apply γ i
          have := (γ i).isLt; omega⟩)
      (strictMono_fin_of_succ _ fun j hj ↦ by
        have hγ := Fin.lt_def.mp (γ.strictMono
          (Fin.lt_def.mpr (Nat.lt_succ_self j) :
            (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin ℓ) < ⟨j + 1, hj⟩))
        have hv := Grassmannian.val_le_orderEmbedding_apply γ ⟨j, Nat.lt_of_succ_lt hj⟩
        dsimp only; split_ifs with h1 h2 h2
        · exact hγ
        · have heq : j = lastGapIndex α := by omega
          subst heq; omega
        · omega
        · change j ≤ _ at hv; omega)
    refine hnot ⟨β, Finset.mem_Iic.mpr fun i ↦ Fin.le_iff_val_le_val.mpr ?_,
      DFunLike.ext _ _ fun i ↦ Fin.ext ?_⟩
    · have hle := Fin.le_iff_val_le_val.mp ((Finset.mem_Iic.mp hγα) i)
      by_cases hi : (i : ℕ) ≤ lastGapIndex α
      · rw [schubertStepPred_apply_of_le hnc hi]
        change (if (i : ℕ) ≤ lastGapIndex α then _ else _) ≤ _
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; exact hle
      · rw [schubertStepPred_apply_of_gt hnc (Nat.lt_of_not_ge hi)]
        change (if (i : ℕ) ≤ lastGapIndex α then _ else _) ≤ _
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; omega
    · by_cases hi : (i : ℕ) ≤ lastGapIndex α
      · rw [liftIndex_apply_of_le hnc β hi]
        change (if (i : ℕ) ≤ lastGapIndex α then _ else _) = _
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      · have := Grassmannian.val_le_orderEmbedding_apply γ i
        rw [liftIndex_apply_of_gt hnc β (Nat.lt_of_not_ge hi)]
        change (if (i : ℕ) ≤ lastGapIndex α then _ else _) + 1 = _
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; omega
  · rintro ⟨β, -, hβeq⟩
    have h0 := congr_arg (fun f : Fin ℓ ↪o Fin m ↦ (f ⟨lastGapIndex α, hk₀⟩ : ℕ)) hβeq
    have h1 := congr_arg (fun f : Fin ℓ ↪o Fin m ↦ (f ⟨lastGapIndex α + 1, hk₁⟩ : ℕ)) hβeq
    rw [liftIndex_apply_of_le hnc β le_rfl] at h0
    rw [liftIndex_apply_of_gt hnc β (Nat.lt_succ_self _)] at h1
    have hβ := Fin.lt_def.mp (β.strictMono
      (Fin.lt_def.mpr (Nat.lt_succ_self _) :
        (⟨lastGapIndex α, hk₀⟩ : Fin ℓ) < ⟨lastGapIndex α + 1, hk₁⟩))
    omega

/-- The bottom Schubert index `(0, 1, ..., ℓ - 1)` (`1`-based `(1, ..., ℓ)`). -/
def botSchubertIndex {ℓ m : ℕ} (hℓm : ℓ ≤ m) : Fin ℓ ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.isLt hℓm⟩) fun _ _ h ↦ h

/-- Evaluation of `botSchubertIndex`. -/
@[simp]
theorem botSchubertIndex_apply {ℓ m : ℕ} (hℓm : ℓ ≤ m) (i : Fin ℓ) :
    (botSchubertIndex hℓm i : ℕ) = (i : ℕ) := by rfl

/-- The bottom Schubert index `(0, ..., ℓ - 1)` is always a missing cell (L540). -/
theorem botSchubertIndex_mem_missingCellIndices {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α) :
    botSchubertIndex (Grassmannian.le_of_orderEmbedding α) ∈ missingCellIndices α hnc :=
  (mem_missingCellIndices_iff hnc).mpr
    ⟨Finset.mem_Iic.mpr fun i ↦ Grassmannian.val_le_orderEmbedding_apply α i, by simp⟩

/-- The canonical high-dimensional missing cell `\tilde{α}` (L540 & L564). -/
def tildeAlpha {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) : Fin ℓ ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin ℓ ↦
      ⟨if (i : ℕ) = lastGapIndex α + 1
        then (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1
        else (α i : ℕ), by
        have hk₁ := lastGapIndex_add_one_lt hnc; have := gap_at_lastGapIndex hnc
        have := (α ⟨lastGapIndex α + 1, hk₁⟩).isLt; split_ifs <;> [omega; exact (α i).isLt]⟩)
    (strictMono_fin_of_succ _ fun j hj ↦ by
      have hk₁ := lastGapIndex_add_one_lt hnc; have hgap := gap_at_lastGapIndex hnc
      have hα := Fin.lt_def.mp (α.strictMono
        (Fin.lt_def.mpr (Nat.lt_succ_self j) : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin ℓ) < ⟨j + 1, hj⟩))
      dsimp only; split_ifs with h1 h2 h2
      · omega
      · have hα2 := Fin.lt_def.mp (α.strictMono
          (Fin.lt_def.mpr (by change lastGapIndex α + 1 < j + 1; omega) :
            (⟨lastGapIndex α + 1, hk₁⟩ : Fin ℓ) < ⟨j + 1, hj⟩))
        omega
      · have heq : j = lastGapIndex α := by omega
        subst heq; omega
      · exact hα)

/-- Evaluation of `tildeAlpha` at `i = k₀ + 1`. -/
@[simp]
theorem tildeAlpha_apply_succ {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) :
    (tildeAlpha α hnc ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) =
      (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1 := by
  change (if lastGapIndex α + 1 = lastGapIndex α + 1 then _ else _) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `tildeAlpha` at `i ≠ k₀ + 1`. -/
@[simp]
theorem tildeAlpha_apply_ne {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    {i : Fin ℓ} (hi : (i : ℕ) ≠ lastGapIndex α + 1) :
    (tildeAlpha α hnc i : ℕ) = (α i : ℕ) := by
  change (if (i : ℕ) = lastGapIndex α + 1 then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]

/-- `tildeAlpha` belongs to `missingCellIndices α hnc`. -/
theorem tildeAlpha_mem_missingCellIndices {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) : tildeAlpha α hnc ∈ missingCellIndices α hnc := by
  rw [mem_missingCellIndices_iff]
  refine ⟨Finset.mem_Iic.mpr fun i ↦ Fin.le_iff_val_le_val.mpr ?_, ?_⟩
  · by_cases hi : (i : ℕ) = lastGapIndex α + 1
    · rw [show i = ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ from Fin.ext hi,
        tildeAlpha_apply_succ hnc]; have := gap_at_lastGapIndex hnc; omega
    · rw [tildeAlpha_apply_ne hnc hi]
  · rw [tildeAlpha_apply_succ hnc,
      tildeAlpha_apply_ne hnc (show (⟨lastGapIndex α, _⟩ : Fin ℓ).1 ≠ lastGapIndex α + 1 by simp)]

/-- Dimension identity for `tildeAlpha`: `δ(tildeAlpha) + (α_{k+1} - α_k - 1) = δ(α)`. -/
theorem schubertDim_tildeAlpha_add {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Grassmannian.schubertDim (tildeAlpha α hnc) +
        ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) =
      Grassmannian.schubertDim α := by
  have := gap_at_lastGapIndex hnc
  refine schubertDim_add_of_eq_except_one (tildeAlpha α hnc) α
    ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ _
    (fun i hi ↦ tildeAlpha_apply_ne hnc fun h ↦ hi (Fin.ext h)) ?_
  rw [tildeAlpha_apply_succ hnc]; omega

/-- Lemma `\label{lb}` (a): `|C_{φ(β)}(ℓ, V_m, b)| = q^{ℓ - k} |C_β(ℓ, V_{m-1}, b')|`. -/
theorem natCard_schubertCell_liftIndex {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) (β : Fin ℓ ↪o Fin (m - 1)) :
    Nat.card (Grassmannian.schubertCell b (liftIndex α hnc β)) =
      Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
        Nat.card (Grassmannian.schubertCell (truncBasis b) β) := by
  rw [Grassmannian.natCard_schubertCell, Grassmannian.natCard_schubertCell,
    schubertDim_liftIndex, pow_add, mul_comm]

/-- Exact missing-cell identity: `|Ω_α| - q^{ℓ - k} |Ω_{α'}| = ∑_{γ ∈ I₂} q^{δ(γ)}`. -/
theorem card_schubertSubvariety_sub_eq_sum_missing {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
          Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) =
      ∑ γ ∈ missingCellIndices α hnc, Fintype.card K ^ Grassmannian.schubertDim γ := by
  have hsub : (Finset.Iic (schubertStepPred α hnc)).image (liftIndex α hnc) ⊆ Finset.Iic α := by
    rintro _ hγ; rcases Finset.mem_image.mp hγ with ⟨β, hβ, rfl⟩
    exact Finset.mem_Iic.mpr (liftIndex_le_of_le hnc (Finset.mem_Iic.mp hβ))
  refine Nat.sub_eq_of_eq_add ?_
  rw [Grassmannian.natCard_schubertSubvariety, Grassmannian.natCard_schubertSubvariety,
    Finset.mul_sum, missingCellIndices, ← Finset.sum_sdiff hsub]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_image (f := fun γ ↦ Fintype.card K ^ Grassmannian.schubertDim γ)
    (fun _ _ _ _ h ↦ liftIndex_injective α hnc h)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [schubertDim_liftIndex, pow_add, mul_comm]

/-- Lower bound ensuring `q^{ℓ - k} |Ω_{α'}| ≤ |Ω_α|` without `ℕ`-subtraction truncation. -/
theorem card_schubertSubvariety_stepPred_le {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
        Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) ≤
      Nat.card (Grassmannian.schubertSubvariety b α) := by
  have hsub := card_schubertSubvariety_sub_eq_sum_missing b α hnc
  by_contra! hgt
  rw [Nat.sub_eq_zero_of_le hgt.le] at hsub
  have hpos : 0 < ∑ γ ∈ missingCellIndices α hnc, Fintype.card K ^ Grassmannian.schubertDim γ :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨tildeAlpha α hnc,
      tildeAlpha_mem_missingCellIndices α hnc, pow_pos Fintype.card_pos _⟩
  omega

/-- The minimal index `α₀ = (0, 1, ..., ℓ - 2, m - 1)` (`1`-based `(1, ..., ℓ - 1, m)`). -/
def botAddLastIndex (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hℓm : ℓ ≤ m) : Fin ℓ ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin ℓ ↦ ⟨if (i : ℕ) + 1 < ℓ then (i : ℕ) else m - 1, by split_ifs <;> omega⟩)
    (fun i j hij ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp only; split_ifs <;> omega))

/-- Evaluation of `botAddLastIndex` for `i + 1 < ℓ`. -/
@[simp]
theorem botAddLastIndex_apply_of_lt {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ ≤ m) {i : Fin ℓ}
    (hi : (i : ℕ) + 1 < ℓ) : (botAddLastIndex ℓ m hℓ hℓm i : ℕ) = (i : ℕ) := by
  change (if (i : ℕ) + 1 < ℓ then (i : ℕ) else m - 1) = (i : ℕ)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

/-- Evaluation of `botAddLastIndex` at the last coordinate `ℓ - 1`. -/
@[simp]
theorem botAddLastIndex_apply_last {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (botAddLastIndex ℓ m hℓ hℓm ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1 := by
  change (if ℓ - 1 + 1 < ℓ then ℓ - 1 else m - 1) = m - 1
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Lemma `\label{lb}` (b) (`Final_version__accepted_.tex` L548):
`q^{δ(α)} ≤ q^{gap} (|Ω_α| - q^{ℓ - k} |Ω_{α'}|)`. -/
theorem lemma_lb_part_b {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Fintype.card K ^ Grassmannian.schubertDim α ≤
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) := by
  rw [card_schubertSubvariety_sub_eq_sum_missing]
  have hle := Finset.single_le_sum (f := fun γ ↦ Fintype.card K ^ Grassmannian.schubertDim γ)
    (fun _ _ ↦ Nat.zero_le _) (tildeAlpha_mem_missingCellIndices α hnc)
  have hmul := Nat.mul_le_mul_left (Fintype.card K ^
    ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
      (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1)) hle
  rw [← pow_add, add_comm, schubertDim_tildeAlpha_add α hnc] at hmul; exact hmul

end LiftingAndMissingCells

end Papers.arxiv_2603_14247
