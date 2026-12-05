module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.RectMatMulLaser
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Decomposition of Second and Fourth Powers of `CW_q^3`

This module develops the exact block-subtensor equivalences of `(bigCW F 3 q)^{\otimes 2}` and
`(bigCW F 3 q)^{\otimes 4}` needed for the three-stage Coppersmith–Winograd fourth-power Laser
Method analysis:

1. **Mode-preserving equivalence infrastructure (`SameModeEquiv`)**: functoriality under
   Kronecker products (`kron`, `kronPi`), reindexing, predicate splitting, restriction
   (`SameModeEquiv.isRestriction`), and direct-sum chaining (`hasBorderRankLe_dsum_chain_right`).
2. **Unified boundary-block equivalences (`cwKronPi_boundary_z0_sameMode`, `_y0_`, `_x0_`)**:
   via the pairing involution `cwFlip q`, every boundary block of `(bigCW F 3 q)^{\otimes ι}` is
   mode-preservingly equivalent to a rectangular matrix multiplication tensor `mmTensor F 1 M 1`,
   `mmTensor F M 1 1`, or `mmTensor F 1 1 M` with `M` given by the slice cardinality (`cw2Coeff`
   for `|ι| = 2`, `cw4Coeff` for `|ι| = 4`).
3. **Level-2 and level-4 block hierarchies (`cw2Tensor`, `cw2Block`, `cw4Tensor`, `cw4Block`)**:
   exact tight supports (`cw2Support`, `cw2IntSupport`, `cw4Support`, `cw4IntSupport`,
   `cw4Splits`) and mode-preserving sub-block equivalences for all boundary and interior blocks.
-/

namespace Papers.arxiv_2602_11975

public section

/-! ### Section 1: Mode-Preserving Equivalences, Kronecker & Direct-Sum Helpers -/

/-- Mode-preserving tensor equivalence (same mode index type `ι`, no mode permutation). -/
@[expose] def SameModeEquiv {F : Type*} {ι : Type*} {X Y : ι → Type*}
    (S : Tensor F X) (T : Tensor F Y) : Prop :=
  ∃ e : ∀ i : ι, X i ≃ Y i, ∀ idx : ∀ i, X i, S idx = T (fun i => e i (idx i))

theorem SameModeEquiv.refl {F : Type*} {ι : Type*} {X : ι → Type*} (T : Tensor F X) :
    SameModeEquiv T T :=
  ⟨fun _ => Equiv.refl _, fun _ => rfl⟩

theorem SameModeEquiv.symm {F : Type*} {ι : Type*} {X Y : ι → Type*}
    {S : Tensor F X} {T : Tensor F Y} (h : SameModeEquiv S T) : SameModeEquiv T S := by
  rcases h with ⟨e, he⟩
  refine ⟨fun i => (e i).symm, fun idx => ?_⟩
  have h1 := he (fun i => (e i).symm (idx i))
  simpa only [Equiv.apply_symm_apply] using h1.symm

theorem SameModeEquiv.trans {F : Type*} {ι : Type*} {X Y Z : ι → Type*}
    {R : Tensor F X} {S : Tensor F Y} {T : Tensor F Z}
    (h1 : SameModeEquiv R S) (h2 : SameModeEquiv S T) : SameModeEquiv R T := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨fun i => (e1 i).trans (e2 i), fun idx => (he1 idx).trans (he2 _)⟩

theorem SameModeEquiv.toIsEquiv {F : Type*} {ι : Type*} {X Y : ι → Type*}
    {S : Tensor F X} {T : Tensor F Y} (h : SameModeEquiv S T) : IsEquiv S T := by
  rcases h with ⟨e, he⟩
  exact ⟨Equiv.refl ι, fun i => (e i).symm, fun idx => he idx⟩

theorem SameModeEquiv.isRestriction {F : Type*} [CommSemiring F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (Y i)]
    {S : Tensor F X} {T : Tensor F Y} (h : SameModeEquiv S T) : IsRestriction S T := by
  classical
  rcases h with ⟨e, he⟩
  refine ⟨fun i y x => if y = e i x then 1 else 0, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  rw [Finset.sum_eq_single (fun i => e i (idx i))]
  · simp [he idx]
  · intro u _ hne
    have : ∃ i, u i ≠ e i (idx i) := by
      by_contra hall; push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := this
    have hprod : (∏ j : ι, if u j = e j (idx j) then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem SameModeEquiv.kron {F : Type*} [Mul F] {ι : Type*}
    {X₁ Y₁ X₂ Y₂ : ι → Type*}
    {S₁ : Tensor F X₁} {T₁ : Tensor F Y₁} {S₂ : Tensor F X₂} {T₂ : Tensor F Y₂}
    (h1 : SameModeEquiv S₁ T₁) (h2 : SameModeEquiv S₂ T₂) :
    SameModeEquiv (S₁.kron S₂) (T₁.kron T₂) := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  refine ⟨fun i => Equiv.prodCongr (e1 i) (e2 i), fun idx => ?_⟩
  simp only [Tensor.kron_apply, Equiv.prodCongr_apply, Prod.map]
  rw [he1, he2]

theorem SameModeEquiv.kronPi {F : Type*} [CommMonoid F] {ι κ : Type*} [Fintype κ]
    {X Y : κ → ι → Type*} {S : ∀ t : κ, Tensor F (X t)} {T : ∀ t : κ, Tensor F (Y t)}
    (h : ∀ t, SameModeEquiv (S t) (T t)) :
    SameModeEquiv (Tensor.kronPi S) (Tensor.kronPi T) := by
  choose e he using h
  refine ⟨fun i => Equiv.piCongrRight (fun t => e t i), fun idx => ?_⟩
  simp only [Tensor.kronPi_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  simpa using he t (fun i => idx i t)

theorem kronPi_reindex_sameMode {F : Type*} [CommMonoid F] {ι κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] {X : κ₂ → ι → Type*}
    (σ : κ₁ ≃ κ₂) (T : ∀ t : κ₂, Tensor F (X t)) :
    SameModeEquiv (Tensor.kronPi fun t => T (σ t)) (Tensor.kronPi T) := by
  let eMode : ∀ i : ι, (∀ t : κ₁, X (σ t) i) ≃ (∀ t : κ₂, X t i) := fun i =>
    { toFun := fun f t =>
        cast (congrArg (fun u => X u i) (σ.apply_symm_apply t)) (f (σ.symm t))
      invFun := fun g t => g (σ t)
      left_inv := fun f => funext fun t =>
        eq_of_heq ((cast_heq _ _).trans (by rw [σ.symm_apply_apply]))
      right_inv := fun g => funext fun t =>
        eq_of_heq ((cast_heq _ _).trans (by
          dsimp only; exact congr_arg_heq g (σ.apply_symm_apply t))) }
  refine ⟨eMode, fun idx => ?_⟩
  simp only [Tensor.kronPi_apply]
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1; funext i
  exact (eq_of_heq ((cast_heq _ _).trans (by rw [σ.symm_apply_apply]))).symm

theorem kronPi_split_sameMode {F : Type*} [CommMonoid F] {ι κ : Type*} [Fintype κ]
    {X : κ → ι → Type*} (P : κ → Prop) [DecidablePred P] (T : ∀ t : κ, Tensor F (X t)) :
    SameModeEquiv (Tensor.kronPi T)
      ((Tensor.kronPi fun t : {t : κ // P t} => T t.1).kron
        (Tensor.kronPi fun t : {t : κ // ¬ P t} => T t.1)) := by
  classical
  let eMode : ∀ i : ι, (∀ t : κ, X t i) ≃
      ((∀ t : {t : κ // P t}, X t.1 i) × (∀ t : {t : κ // ¬ P t}, X t.1 i)) := fun _ =>
    { toFun := fun f => (fun t => f t.1, fun t => f t.1)
      invFun := fun p t => if h : P t then p.1 ⟨t, h⟩ else p.2 ⟨t, h⟩
      left_inv := fun f => by funext t; by_cases h : P t <;> simp [h]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> (funext ⟨t, ht⟩; simp [ht]) }
  refine ⟨eMode, fun idx => ?_⟩
  simp only [Tensor.kronPi_apply, Tensor.kron_apply, eMode, Equiv.coe_fn_mk]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
  congr 1
  · exact Finset.prod_subtype (Finset.univ.filter P)
      (fun t => by simp [Finset.mem_filter]) (fun t => T t (fun i => idx i t))
  · exact Finset.prod_subtype (Finset.univ.filter fun t => ¬ P t)
      (fun t => by simp [Finset.mem_filter]) (fun t => T t (fun i => idx i t))

theorem exists_equiv_of_card_filter_eq {α : Type*} [DecidableEq α]
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {u₁ : κ₁ → α} {u₂ : κ₂ → α}
    (h : ∀ a : α, (Finset.univ.filter fun t => u₁ t = a).card =
        (Finset.univ.filter fun t => u₂ t = a).card) :
    ∃ σ : κ₁ ≃ κ₂, ∀ t, u₂ (σ t) = u₁ t := by
  classical
  have hfib : ∀ a : α, Nonempty ({t : κ₁ // u₁ t = a} ≃ {t : κ₂ // u₂ t = a}) := fun a => by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h a
  let φ : ∀ a : α, {t : κ₁ // u₁ t = a} ≃ {t : κ₂ // u₂ t = a} := fun a => Classical.choice (hfib a)
  let e1 : κ₁ ≃ Σ a : α, {t : κ₁ // u₁ t = a} :=
    { toFun := fun t => ⟨u₁ t, ⟨t, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, ⟨t, ht⟩⟩ => by subst ht; rfl }
  let e2 : κ₂ ≃ Σ a : α, {t : κ₂ // u₂ t = a} :=
    { toFun := fun t => ⟨u₂ t, ⟨t, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, ⟨t, ht⟩⟩ => by subst ht; rfl }
  refine ⟨(e1.trans (Equiv.sigmaCongrRight φ)).trans e2.symm, fun t => ?_⟩
  exact (φ (u₁ t) ⟨t, rfl⟩).2

theorem dsum_equiv_fin_sameMode {F : Type*} [Zero F] {ι κ : Type*} {X : ι → Type*} {p : ℕ}
    (e : κ ≃ Fin p) (T : Tensor F X) :
    SameModeEquiv (Tensor.dsum fun _ : Fin p => T) (Tensor.dsum fun _ : κ => T) := by
  let fM : ∀ i : ι, (Fin p × X i) ≃ (κ × X i) := fun i => Equiv.prodCongr e.symm (Equiv.refl (X i))
  refine ⟨fM, fun idx => ?_⟩
  simp only [Tensor.dsum_apply, fM, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  have hiff : (∃ k : Fin p, ∀ i : ι, (idx i).1 = k) ↔ (∃ j : κ, ∀ i : ι, e.symm (idx i).1 = j) :=
    ⟨fun ⟨k, hk⟩ => ⟨e.symm k, fun i => by rw [hk i]⟩,
     fun ⟨j, hj⟩ => ⟨e j, fun i => by rw [← hj i, e.apply_symm_apply]⟩⟩
  by_cases h : ∃ k : Fin p, ∀ i : ι, (idx i).1 = k
  · simp [h, hiff.mp h]
  · simp [h, show ¬ ∃ j : κ, ∀ i : ι, e.symm (idx i).1 = j from fun hc => h (hiff.mpr hc)]

/-- Direct-sum-sigma same-mode equivalence. -/
theorem dsumSigma_sameMode_dsum_of_nonempty {F : Type*} [Zero F] {ι κ : Type*}
    {X : κ → ι → Type*} {Y : ι → Type*} {T : ∀ k : κ, Tensor F (X k)} {M : Tensor F Y}
    (h : ∀ k, SameModeEquiv (T k) M) :
    SameModeEquiv (Tensor.dsum fun _ : κ => M) (Tensor.dsumSigma T) := by
  choose e he using h
  let fM : ∀ i : ι, (κ × Y i) ≃ (Σ k : κ, X k i) := fun i =>
    { toFun := fun p => ⟨p.1, (e p.1 i).symm p.2⟩
      invFun := fun p => (p.1, e p.1 i p.2)
      left_inv := fun ⟨k, y⟩ => Prod.ext rfl (Equiv.apply_symm_apply _ _)
      right_inv := fun ⟨k, x⟩ => Sigma.ext rfl (heq_of_eq (Equiv.symm_apply_apply _ _)) }
  refine ⟨fM, fun idx => ?_⟩
  simp only [Tensor.dsum_apply, Tensor.dsumSigma_apply, fM, Equiv.coe_fn_mk]
  by_cases h1 : ∃ k : κ, ∀ i : ι, (idx i).1 = k
  · simp only [h1, ↓reduceDIte]
    let k := h1.choose
    have hk : ∀ i : ι, (idx i).1 = k := h1.choose_spec
    have hT := he k (fun i =>
      cast (congrArg (fun k' => X k' i) (hk i)) ((e (idx i).1 i).symm (idx i).2))
    rw [hT]
    congr 1; funext i
    have hEq : ∀ (k₁ k₂ : κ) (h : k₁ = k₂) (y : Y i),
        e k₂ i (cast (congrArg (fun k' => X k' i) h) ((e k₁ i).symm y)) = y := by
      rintro _ _ rfl y; simp
    exact (hEq (idx i).1 k (hk i) (idx i).2).symm
  · simp [h1]

theorem dsum_kron_left_sameMode {F : Type*} [CommSemiring F] {ι : Type*}
    {X Y : ι → Type*} (p : ℕ) (A : Tensor F X) (B : Tensor F Y) :
    SameModeEquiv (Tensor.dsum fun _ : Fin p => A.kron B)
      (A.kron (Tensor.dsum fun _ : Fin p => B)) := by
  classical
  rw [Tensor.dsum_const_eq_diag_kron, Tensor.dsum_const_eq_diag_kron]
  let fM : ∀ i : ι, (Fin p × (X i × Y i)) ≃ (X i × (Fin p × Y i)) := fun i =>
    (Equiv.prodAssoc _ _ _).symm.trans
      (((Equiv.prodComm (Fin p) (X i)).prodCongr (Equiv.refl (Y i))).trans
        (Equiv.prodAssoc _ _ _))
  refine ⟨fM, fun idx => ?_⟩
  have hfM : ∀ i, fM i (idx i) = ((idx i).2.1, ((idx i).1, (idx i).2.2)) := fun _ => rfl
  simp only [Tensor.kron_apply, Tensor.diag_apply]
  have hiff : (∃ j : Fin p, ∀ i : ι, (idx i).1 = j) ↔
      (∃ j : Fin p, ∀ i : ι, (fM i (idx i)).2.1 = j) := by
    simp only [hfM]
  have hA : (fun i => (fM i (idx i)).1) = (fun i => (idx i).2.1) := rfl
  have hB : (fun i => (fM i (idx i)).2.2) = (fun i => (idx i).2.2) := rfl
  rw [hA, hB]
  by_cases h : ∃ j : Fin p, ∀ i : ι, (idx i).1 = j
  · simp only [h, hiff.mp h, ↓reduceIte]; ring
  · have hn : ¬ ∃ j : Fin p, ∀ i : ι, (fM i (idx i)).2.1 = j := fun hc => h (hiff.mpr hc)
    simp only [h, hn, ↓reduceIte, zero_mul, mul_zero]

theorem hasBorderRankLe_dsum_chain_right {F : Type*} [CommSemiring F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {X Y Z : ι → Type*} [∀ i, Finite (X i)] [∀ i, Fintype (Y i)]
    {A : Tensor F X} {B : Tensor F Y} {C : Tensor F Z} {p₁ p₂ R : ℕ}
    (h1 : HasBorderRankLe (Tensor.dsum fun _ : Fin p₁ => A.kron B) R)
    (h2 : IsRestriction (Tensor.dsum fun _ : Fin p₂ => C) B) :
    HasBorderRankLe (Tensor.dsum fun _ : Fin (p₁ * p₂) => A.kron C) R := by
  let _ : ∀ i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  have hA : IsRestriction (A.kron (Tensor.dsum fun _ : Fin p₂ => C)) (A.kron B) :=
    (IsRestriction.refl A).kron h2
  rw [Tensor.dsum_const_eq_diag_kron] at h1 ⊢
  have hD : IsRestriction
      ((Tensor.diag F ι (Fin p₁)).kron (A.kron (Tensor.dsum fun _ : Fin p₂ => C)))
      ((Tensor.diag F ι (Fin p₁)).kron (A.kron B)) :=
    (IsRestriction.refl _).kron hA
  have hE1 := diag_kron_diag_kron_isEquiv p₁ p₂ (A.kron C)
  have hE2 : IsEquiv
      ((Tensor.diag F ι (Fin p₁)).kron ((Tensor.diag F ι (Fin p₂)).kron (A.kron C)))
      ((Tensor.diag F ι (Fin p₁)).kron (A.kron (Tensor.dsum fun _ : Fin p₂ => C))) := by
    have hL := dsum_kron_left_sameMode p₂ A C
    rw [Tensor.dsum_const_eq_diag_kron] at hL
    exact (SameModeEquiv.kron (SameModeEquiv.refl _) hL).toIsEquiv
  exact ((h1.of_isRestriction hD).of_isEquiv hE2).of_isEquiv hE1

/-- Mode-permutation invariance of `bigCW F 3 q` under any `σ : Fin 3 ≃ Fin 3`. -/
theorem bigCW3_perm_eq {F : Type*} [CommSemiring F] (q : ℕ) (σ : Fin 3 ≃ Fin 3)
    (idx : Fin 3 → Fin (q + 2)) :
    bigCW F 3 q (idx ∘ σ) = bigCW F 3 q idx := by
  simp only [bigCW_apply]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro (⟨u, hu, h0⟩ | ⟨u, v, huv, h1, hq, heq, h0⟩)
    · refine Or.inl ⟨σ u, hu, fun w hw => ?_⟩
      have h := h0 (σ.symm w) (fun h => hw (by rw [← h, σ.apply_symm_apply]))
      simpa [σ.apply_symm_apply] using h
    · have hne : σ u ≠ σ v := fun h => ne_of_lt huv (σ.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inr ⟨σ u, σ v, hlt, h1, hq, heq, fun w hwu hwv => ?_⟩
        have h := h0 (σ.symm w) (fun h => hwu (by rw [← h, σ.apply_symm_apply]))
          (fun h => hwv (by rw [← h, σ.apply_symm_apply]))
        simpa [σ.apply_symm_apply] using h
      · dsimp only [Function.comp_apply] at h1 hq heq
        have h1' : 1 ≤ (idx (σ v)).1 := by rw [← heq]; exact h1
        have hq' : (idx (σ v)).1 ≤ q := by rw [← heq]; exact hq
        refine Or.inr ⟨σ v, σ u, hgt, h1', hq', heq.symm, fun w hwv hwu => ?_⟩
        have h := h0 (σ.symm w) (fun h => hwu (by rw [← h, σ.apply_symm_apply]))
          (fun h => hwv (by rw [← h, σ.apply_symm_apply]))
        simpa [σ.apply_symm_apply] using h
  · rintro (⟨u, hu, h0⟩ | ⟨u, v, huv, h1, hq, heq, h0⟩)
    · refine Or.inl ⟨σ.symm u, by simpa [σ.apply_symm_apply] using hu, fun w hw => ?_⟩
      exact h0 (σ w) (fun h => hw (by rw [← h, σ.symm_apply_apply]))
    · have hne : σ.symm u ≠ σ.symm v := fun h => ne_of_lt huv (σ.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inr ⟨σ.symm u, σ.symm v, hlt, by simpa using h1, by simpa using hq,
          by simpa using heq, fun w hwu hwv => ?_⟩
        exact h0 (σ w) (fun h => hwu (by rw [← h, σ.symm_apply_apply]))
          (fun h => hwv (by rw [← h, σ.symm_apply_apply]))
      · have h1' : 1 ≤ (idx v).1 := by rw [← heq]; exact h1
        have hq' : (idx v).1 ≤ q := by rw [← heq]; exact hq
        refine Or.inr ⟨σ.symm v, σ.symm u, hgt, by simpa using h1',
          by simpa using hq', by simpa using heq.symm, fun w hwv hwu => ?_⟩
        exact h0 (σ w) (fun h => hwu (by rw [← h, σ.symm_apply_apply]))
          (fun h => hwv (by rw [← h, σ.symm_apply_apply]))

/-- The pairing involution on `Fin (q + 2)` matching boundary entries of `bigCW F 3 q`:
`0 ↔ q + 1` and `i ↔ i` for `1 ≤ i ≤ q`. -/
@[expose] def cwFlip (q : ℕ) (x : Fin (q + 2)) : Fin (q + 2) :=
  if x.1 = 0 then ⟨q + 1, by omega⟩ else if x.1 ≤ q then x else 0

theorem cwFlip_involutive (q : ℕ) (x : Fin (q + 2)) : cwFlip q (cwFlip q x) = x := by
  dsimp only [cwFlip]
  by_cases h0 : x.1 = 0
  · simp only [h0, ↓reduceIte]
    have h1 : (⟨q + 1, by omega⟩ : Fin (q + 2)).1 ≠ 0 := by simp
    have h2 : ¬ ((⟨q + 1, by omega⟩ : Fin (q + 2)).1 ≤ q) := by simp
    simp only [h1, h2, ↓reduceIte]
    exact Fin.ext h0.symm
  · by_cases hq : x.1 ≤ q
    · simp only [h0, hq, ↓reduceIte]
    · simp only [h0, hq, ↓reduceIte, Fin.val_zero]
      have hx := x.2
      exact Fin.ext (by simp; omega)

theorem cwBlk_add_cwFlip (q : ℕ) (x : Fin (q + 2)) :
    (cwBlk q x).1 + (cwBlk q (cwFlip q x)).1 = 2 := by
  simp only [cwBlk_apply, cwFlip]
  by_cases h0 : x.1 = 0
  · simp [h0, show ¬ (q + 1 ≤ q) by omega]
  · by_cases hq : x.1 ≤ q
    · simp [h0, hq]
    · simp [h0, hq]

/-- Exact characterization of `bigCW F 3 q` when mode `2` equals `0`: it is the indicator of
`y = cwFlip q x`. -/
theorem bigCW3_at_z0 (F : Type*) [CommSemiring F] (q : ℕ) (x y : Fin (q + 2)) :
    bigCW F 3 q ![x, y, 0] = if y = cwFlip q x then 1 else 0 := by
  simp only [bigCW_apply, cwFlip]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro (⟨u, hu, h0⟩ | ⟨u, v, huv, h1, hq, heq, h0⟩)
    · fin_cases u
      · have hx : x.1 = q + 1 := hu
        have hy : y.1 = 0 := h0 1 (by decide)
        simp only [show x.1 ≠ 0 by omega, show ¬ (x.1 ≤ q) by omega, ↓reduceIte]
        exact Fin.ext hy
      · have hy : y.1 = q + 1 := hu
        have hx : x.1 = 0 := h0 0 (by decide)
        simp only [hx, ↓reduceIte]
        exact Fin.ext hy
      · simp at hu
    · fin_cases u <;> fin_cases v
      all_goals try exact absurd huv (by decide)
      · have h1' : 1 ≤ x.1 := h1
        have hq' : x.1 ≤ q := hq
        have heq' : x = y := heq
        simp only [show x.1 ≠ 0 by omega, hq', ↓reduceIte]
        exact heq'.symm
      · have h1' : 1 ≤ x.1 := h1
        have heq' : x = 0 := heq
        have : x.1 = 0 := congrArg Fin.val heq'
        omega
      · have h1' : 1 ≤ y.1 := h1
        have heq' : y = 0 := heq
        have : y.1 = 0 := congrArg Fin.val heq'
        omega
  · intro hy
    by_cases h0 : x.1 = 0
    · simp only [h0, ↓reduceIte] at hy
      refine Or.inl ⟨1, by simp [hy], fun w hw => ?_⟩
      fin_cases w
      · exact h0
      · exact absurd rfl hw
      · rfl
    · by_cases hq : x.1 ≤ q
      · simp only [h0, hq, ↓reduceIte] at hy
        refine Or.inr ⟨0, 1, by decide, by simp; omega, by simp [hq], by simp [hy],
          fun w hw0 hw1 => ?_⟩
        fin_cases w
        · exact absurd rfl hw0
        · exact absurd rfl hw1
        · rfl
      · simp only [h0, hq, ↓reduceIte] at hy
        have hx2 := x.2
        refine Or.inl ⟨0, by simp; omega, fun w hw => ?_⟩
        fin_cases w
        · exact absurd rfl hw
        · simp [hy]
        · rfl

theorem bigCW3_at_y0 (F : Type*) [CommSemiring F] (q : ℕ) (x z : Fin (q + 2)) :
    bigCW F 3 q ![x, 0, z] = if z = cwFlip q x then 1 else 0 := by
  have h := bigCW3_perm_eq (F := F) q (Equiv.swap (1 : Fin 3) 2) ![x, 0, z]
  have heq : (![x, 0, z] ∘ Equiv.swap (1 : Fin 3) 2) = ![x, z, 0] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [heq] at h
  rw [← h, bigCW3_at_z0]

theorem bigCW3_at_x0 (F : Type*) [CommSemiring F] (q : ℕ) (y z : Fin (q + 2)) :
    bigCW F 3 q ![0, y, z] = if z = cwFlip q y then 1 else 0 := by
  have h := bigCW3_perm_eq (F := F) q
    ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) ![0, y, z]
  have heq : (![0, y, z] ∘ ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1))) =
      ![y, z, 0] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [heq] at h
  rw [← h, bigCW3_at_z0]

/-- Unified boundary-block equivalence for `(bigCW F 3 q)^{\otimes ι}` when mode `2` has block
sum `0`: the block subtensor at `![s, 2 * |ι| - s, 0]` is mode-preservingly equivalent to
`mmTensor F 1 M 1`, where `M` is the cardinality of the `s`-slice. -/
theorem cwKronPi_boundary_z0_sameMode (F : Type*) [CommSemiring F]
    {ι : Type} [Fintype ι] [DecidableEq ι] (q s : ℕ) (hs : s ≤ 2 * Fintype.card ι) :
    let blk : (ι → Fin (q + 2)) → ℕ := fun x => ∑ t : ι, (cwBlk q (x t)).1
    let tgt : Fin 3 → ℕ := ![s, 2 * Fintype.card ι - s, 0]
    let T : Tensor F (fun j : Fin 3 => {x : ι → Fin (q + 2) // blk x = tgt j}) :=
      fun idx => (Tensor.kronPi fun _ : ι => bigCW F 3 q) (fun j t => (idx j).1 t)
    SameModeEquiv T (mmTensor F 1 (Fintype.card {x : ι → Fin (q + 2) // blk x = s}) 1) := by
  intro blk tgt T
  let M := Fintype.card {x : ι → Fin (q + 2) // blk x = s}
  let e0 : {x : ι → Fin (q + 2) // blk x = s} ≃ Fin M := Fintype.equivFin _
  have hflip_sum : ∀ x : ι → Fin (q + 2), blk (fun t => cwFlip q (x t)) + blk x =
      2 * Fintype.card ι := fun x => by
    dsimp only [blk]
    rw [← Finset.sum_add_distrib]
    simp_rw [add_comm (cwBlk q (cwFlip q (x _))).1, cwBlk_add_cwFlip]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  let flipEquiv : {x : ι → Fin (q + 2) // blk x = s} ≃
      {y : ι → Fin (q + 2) // blk y = 2 * Fintype.card ι - s} :=
    { toFun := fun x => ⟨fun t => cwFlip q (x.1 t), by have := hflip_sum x.1; have := x.2; omega⟩
      invFun := fun y => ⟨fun t => cwFlip q (y.1 t), by have := hflip_sum y.1; have := y.2; omega⟩
      left_inv := fun x => Subtype.ext (funext fun t => cwFlip_involutive q (x.1 t))
      right_inv := fun y => Subtype.ext (funext fun t => cwFlip_involutive q (y.1 t)) }
  have hzero_uniq : ∀ z : {z : ι → Fin (q + 2) // blk z = 0}, z.1 = fun _ => 0 := fun z => by
    funext t
    have hz : (cwBlk q (z.1 t)).1 = 0 := by
      have hle := Finset.single_le_sum (f := fun u : ι => (cwBlk q (z.1 u)).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      have h0 : ∑ u : ι, (cwBlk q (z.1 u)).1 = 0 := z.2
      omega
    simp only [cwBlk_apply] at hz
    by_cases h : (z.1 t).1 = 0
    · exact Fin.ext h
    · exfalso
      simp only [h, ↓reduceIte] at hz
      split_ifs at hz <;> simp at hz
  let e2 : {z : ι → Fin (q + 2) // blk z = 0} ≃ (Fin 1 × Fin 1) :=
    { toFun := fun _ => (0, 0)
      invFun := fun _ => ⟨fun _ => 0, by simp [blk, cwBlk_apply]⟩
      left_inv := fun z => Subtype.ext (hzero_uniq z).symm
      right_inv := fun ⟨_, _⟩ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  let eUnit : Unit ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _ }
  let eMode : ∀ j : Fin 3, {x : ι → Fin (q + 2) // blk x = tgt j} ≃ mmModes 1 M 1 j := fun j =>
    match j with
    | 0 => (Equiv.punitProd.{0} _).symm.trans (Equiv.prodCongr eUnit e0)
    | 1 => flipEquiv.symm.trans (e0.trans
        ((Equiv.prodPUnit.{0} _).symm.trans (Equiv.prodCongr (Equiv.refl (Fin M)) eUnit)))
    | 2 => e2
  refine ⟨eMode, fun idx => ?_⟩
  have hz : (idx 2).1 = fun _ => 0 := hzero_uniq (idx 2)
  have hLHS : T idx = ∏ t : ι, if (idx 1).1 t = cwFlip q ((idx 0).1 t) then (1 : F) else 0 := by
    simp only [T, Tensor.kronPi_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hvec : (fun j : Fin 3 => (idx j).1 t) = ![(idx 0).1 t, (idx 1).1 t, 0] := by
      funext j; fin_cases j <;> simp [hz]
    rw [hvec, bigCW3_at_z0]
  rw [hLHS]
  simp only [mmTensor_apply]
  have hcond : ((eMode 0 (idx 0)).2 = (eMode 1 (idx 1)).1 ∧
      (eMode 1 (idx 1)).2 = (eMode 2 (idx 2)).1 ∧
      (eMode 2 (idx 2)).2 = (eMode 0 (idx 0)).1) ↔
      ∀ t : ι, (idx 1).1 t = cwFlip q ((idx 0).1 t) := by
    have h12 : (eMode 1 (idx 1)).2 = (eMode 2 (idx 2)).1 := Subsingleton.elim _ _
    have h20 : (eMode 2 (idx 2)).2 = (eMode 0 (idx 0)).1 := Subsingleton.elim _ _
    simp only [h12, h20, and_true]
    have h0_eq : (eMode 0 (idx 0)).2 = e0 ⟨(idx 0).1, (idx 0).2⟩ := rfl
    have h1_eq : (eMode 1 (idx 1)).1 = e0 (flipEquiv.symm ⟨(idx 1).1, (idx 1).2⟩) := rfl
    rw [h0_eq, h1_eq, e0.apply_eq_iff_eq]
    constructor
    · intro h t
      have h' : flipEquiv ⟨(idx 0).1, (idx 0).2⟩ = ⟨(idx 1).1, (idx 1).2⟩ := by
        rw [h, flipEquiv.apply_symm_apply]
      exact (congrFun (congrArg Subtype.val h') t).symm
    · intro h
      have h' : flipEquiv ⟨(idx 0).1, (idx 0).2⟩ = ⟨(idx 1).1, (idx 1).2⟩ :=
        Subtype.ext (funext fun t => (h t).symm)
      rw [← h', flipEquiv.symm_apply_apply]
  by_cases hall : ∀ t : ι, (idx 1).1 t = cwFlip q ((idx 0).1 t)
  · rw [ite_eq_left_iff.mpr fun hc => absurd (hcond.mpr hall) hc]
    exact Finset.prod_eq_one fun t _ => by simp [hall t]
  · rw [ite_eq_right_iff.mpr fun hc => absurd (hcond.mp hc) hall]
    push Not at hall
    obtain ⟨t, ht⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

/-- Symmetric boundary-block equivalence when mode `1` has block sum `0` (`mmTensor F M 1 1`). -/
theorem cwKronPi_boundary_y0_sameMode (F : Type*) [CommSemiring F]
    {ι : Type} [Fintype ι] [DecidableEq ι] (q s : ℕ) (hs : s ≤ 2 * Fintype.card ι) :
    let blk : (ι → Fin (q + 2)) → ℕ := fun x => ∑ t : ι, (cwBlk q (x t)).1
    let tgt : Fin 3 → ℕ := ![s, 0, 2 * Fintype.card ι - s]
    let T : Tensor F (fun j : Fin 3 => {x : ι → Fin (q + 2) // blk x = tgt j}) :=
      fun idx => (Tensor.kronPi fun _ : ι => bigCW F 3 q) (fun j t => (idx j).1 t)
    SameModeEquiv T (mmTensor F (Fintype.card {x : ι → Fin (q + 2) // blk x = s}) 1 1) := by
  intro blk tgt T
  obtain ⟨eZ, heZ⟩ := cwKronPi_boundary_z0_sameMode F (ι := ι) q s hs
  let M := Fintype.card {x : ι → Fin (q + 2) // blk x = s}
  let eMode : ∀ j : Fin 3, {x : ι → Fin (q + 2) // blk x = tgt j} ≃ mmModes M 1 1 j := fun j =>
    match j with
    | 0 => (eZ 0).trans (Equiv.prodComm (Fin 1) (Fin M))
    | 1 => eZ 2
    | 2 => (eZ 1).trans (Equiv.prodComm (Fin M) (Fin 1))
  refine ⟨eMode, fun idx => ?_⟩
  let idx' : ∀ j : Fin 3, {x : ι → Fin (q + 2) // blk x = ![s, 2 * Fintype.card ι - s, 0] j} :=
    fun j => match j with
    | 0 => idx 0
    | 1 => idx 2
    | 2 => idx 1
  have hperm : T idx = (Tensor.kronPi fun _ : ι => bigCW F 3 q) (fun j t => (idx' j).1 t) := by
    simp only [T, Tensor.kronPi_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 := bigCW3_perm_eq (F := F) q (Equiv.swap (1 : Fin 3) 2) (fun j => (idx j).1 t)
    rw [← h1]
    congr 1; funext j; fin_cases j <;> simp [idx', Equiv.swap_apply_def]
  have hZ := heZ idx'
  dsimp only at hZ
  rw [hperm, hZ]
  simp only [mmTensor_apply]
  congr 1
  have h1 : (eMode 0 (idx 0)).2 = (eMode 1 (idx 1)).1 := Subsingleton.elim _ _
  have h2 : (eMode 1 (idx 1)).2 = (eMode 2 (idx 2)).1 := Subsingleton.elim _ _
  have h1' : (eZ 1 (idx' 1)).2 = (eZ 2 (idx' 2)).1 := Subsingleton.elim _ _
  have h2' : (eZ 2 (idx' 2)).2 = (eZ 0 (idx' 0)).1 := Subsingleton.elim _ _
  simp only [h1, h2, h1', h2', true_and, and_true]
  exact propext eq_comm

/-- Symmetric boundary-block equivalence when mode `0` has block sum `0` (`mmTensor F 1 1 M`). -/
theorem cwKronPi_boundary_x0_sameMode (F : Type*) [CommSemiring F]
    {ι : Type} [Fintype ι] [DecidableEq ι] (q s : ℕ) (hs : s ≤ 2 * Fintype.card ι) :
    let blk : (ι → Fin (q + 2)) → ℕ := fun x => ∑ t : ι, (cwBlk q (x t)).1
    let tgt : Fin 3 → ℕ := ![0, s, 2 * Fintype.card ι - s]
    let T : Tensor F (fun j : Fin 3 => {x : ι → Fin (q + 2) // blk x = tgt j}) :=
      fun idx => (Tensor.kronPi fun _ : ι => bigCW F 3 q) (fun j t => (idx j).1 t)
    SameModeEquiv T (mmTensor F 1 1 (Fintype.card {x : ι → Fin (q + 2) // blk x = s})) := by
  intro blk tgt T
  obtain ⟨eZ, heZ⟩ := cwKronPi_boundary_z0_sameMode F (ι := ι) q s hs
  let M := Fintype.card {x : ι → Fin (q + 2) // blk x = s}
  let eMode : ∀ j : Fin 3, {x : ι → Fin (q + 2) // blk x = tgt j} ≃ mmModes 1 1 M j := fun j =>
    match j with
    | 0 => eZ 2
    | 1 => eZ 0
    | 2 => eZ 1
  refine ⟨eMode, fun idx => ?_⟩
  let idx' : ∀ j : Fin 3, {x : ι → Fin (q + 2) // blk x = ![s, 2 * Fintype.card ι - s, 0] j} :=
    fun j => match j with
    | 0 => idx 1
    | 1 => idx 2
    | 2 => idx 0
  let σ : Fin 3 ≃ Fin 3 := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  have hperm : T idx = (Tensor.kronPi fun _ : ι => bigCW F 3 q) (fun j t => (idx' j).1 t) := by
    simp only [T, Tensor.kronPi_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 := bigCW3_perm_eq (F := F) q σ (fun j => (idx j).1 t)
    rw [← h1]
    congr 1; funext j; fin_cases j <;> simp [idx', σ, Equiv.swap_apply_def]
  have hZ := heZ idx'
  dsimp only at hZ
  rw [hperm, hZ]
  simp only [mmTensor_apply]
  congr 1
  have h01 : (eMode 0 (idx 0)).2 = (eMode 1 (idx 1)).1 := Subsingleton.elim _ _
  have h20 : (eMode 2 (idx 2)).2 = (eMode 0 (idx 0)).1 := Subsingleton.elim _ _
  have h12' : (eZ 1 (idx' 1)).2 = (eZ 2 (idx' 2)).1 := Subsingleton.elim _ _
  have h20' : (eZ 2 (idx' 2)).2 = (eZ 0 (idx' 0)).1 := Subsingleton.elim _ _
  simp only [h01, h20, h12', h20', true_and, and_true]
  rfl

/-! ### Section 2: Level-2 CW Tensor, Slice Cardinalities, and Interior Decompositions -/

/-- Exact slice cardinalities of `(bigCW F 3 q)^{\otimes 2}` for `s ∈ {0, …, 4}`. -/
@[expose] def cw2Coeff (q : ℕ) (s : ℕ) : ℕ :=
  match s with
  | 0 => 1
  | 1 => 2 * q
  | 2 => q ^ 2 + 2
  | 3 => 2 * q
  | 4 => 1
  | _ => 0

/-- Exact slice cardinalities of `(bigCW F 3 q)^{\otimes 4}` for `s ∈ {0, …, 8}`, defined as
the discrete convolution of `cw2Coeff q` with itself. -/
@[expose] def cw4Coeff (q : ℕ) (s : ℕ) : ℕ :=
  ∑ i : Fin 5, if i.1 ≤ s ∧ s - i.1 ≤ 4 then cw2Coeff q i.1 * cw2Coeff q (s - i.1) else 0

theorem cw4Coeff_zero (q : ℕ) : cw4Coeff q 0 = 1 := by simp [cw4Coeff, cw2Coeff]

theorem cw2Coeff_pos {q : ℕ} (hq : 1 ≤ q) {s : ℕ} (hs : s ≤ 4) : 0 < cw2Coeff q s := by
  interval_cases s <;> dsimp only [cw2Coeff] <;> nlinarith

theorem cw4Coeff_pos {q : ℕ} (hq : 1 ≤ q) {s : ℕ} (hs : s ≤ 8) : 0 < cw4Coeff q s := by
  have hi : ∃ i : Fin 5, i.1 ≤ s ∧ s - i.1 ≤ 4 := by
    by_cases h4 : s ≤ 4
    · exact ⟨⟨s, by omega⟩, le_rfl, by omega⟩
    · exact ⟨⟨4, by omega⟩, by simp; omega, by simp; omega⟩
  obtain ⟨i, hi1, hi2⟩ := hi
  have hp : 0 < cw2Coeff q i.1 * cw2Coeff q (s - i.1) :=
    Nat.mul_pos (cw2Coeff_pos hq (by omega)) (cw2Coeff_pos hq hi2)
  refine lt_of_lt_of_le hp ?_
  have hle := Finset.single_le_sum
    (f := fun k : Fin 5 => if k.1 ≤ s ∧ s - k.1 ≤ 4 then cw2Coeff q k.1 * cw2Coeff q (s - k.1)
      else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hval : (if i.1 ≤ s ∧ s - i.1 ≤ 4 then cw2Coeff q i.1 * cw2Coeff q (s - i.1) else 0) =
      cw2Coeff q i.1 * cw2Coeff q (s - i.1) := by simp [hi1, hi2]
  exact hval ▸ hle

/-- Second Kronecker power of `bigCW F 3 q`. -/
@[expose] def cw2Tensor (F : Type*) [CommSemiring F] (q : ℕ) :
    Tensor F (fun _ : Fin 3 => Fin 2 → Fin (q + 2)) :=
  (bigCW F 3 q).kronPow 2

/-- Level-2 block partition of `Fin 2 → Fin (q + 2)` into `Fin 5` by block sum. -/
@[expose] def cw2Blk (q : ℕ) (x : Fin 2 → Fin (q + 2)) : Fin 5 :=
  ⟨(cwBlk q (x 0)).1 + (cwBlk q (x 1)).1, by
    have := (cwBlk q (x 0)).2; have := (cwBlk q (x 1)).2; omega⟩

/-- Support of `cw2Tensor`: all triples in `Fin 3 → Fin 5` summing to `4`. -/
@[expose] def cw2Support : Finset (Fin 3 → Fin 5) :=
  Finset.univ.filter fun v => (v 0).1 + (v 1).1 + (v 2).1 = 4

theorem mem_cw2Support {v : Fin 3 → Fin 5} :
    v ∈ cw2Support ↔ (v 0).1 + (v 1).1 + (v 2).1 = 4 := by
  simp [cw2Support]

/-- Block subtensor of `cw2Tensor F q` at block triple `v : Fin 3 → Fin 5`. -/
@[expose] def cw2Block (F : Type*) [CommSemiring F] (q : ℕ) (v : Fin 3 → Fin 5) :
    Tensor F (fun j : Fin 3 => {x : Fin 2 → Fin (q + 2) // cw2Blk q x = v j}) :=
  fun idx => cw2Tensor F q (fun j => (idx j).1)

theorem card_cwBlk_fiber (q : ℕ) (b : Fin 3) :
    Fintype.card {x : Fin (q + 2) // cwBlk q x = b} = match b with | 0 => 1 | 1 => q | 2 => 1 := by
  fin_cases b
  · rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp [cwBlk_apply]⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
    simp only [cwBlk_apply] at hx
    by_cases h0 : x.1 = 0
    · exact Fin.ext h0
    · simp only [h0, ↓reduceIte] at hx
      split_ifs at hx <;> simp at hx
  · let e : Fin q ≃ {x : Fin (q + 2) // cwBlk q x = 1} :=
      { toFun := fun a => ⟨⟨a.1 + 1, by omega⟩, by simp [cwBlk_apply, a.2]⟩
        invFun := fun x => ⟨x.1.1 - 1, by
          have hx := x.2; simp only [cwBlk_apply] at hx
          by_cases h0 : x.1.1 = 0
          · simp [h0] at hx
          · simp only [h0, ↓reduceIte] at hx
            by_cases hq : x.1.1 ≤ q
            · omega
            · simp [hq] at hx⟩
        left_inv := fun a => Fin.ext (by simp)
        right_inv := fun x => Subtype.ext (Fin.ext (by
          have hx := x.2; simp only [cwBlk_apply] at hx
          by_cases h0 : x.1.1 = 0
          · simp [h0] at hx
          · dsimp only; omega)) }
    exact (Fintype.card_congr e.symm).trans (Fintype.card_fin q)
  · rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨q + 1, by omega⟩, by simp [cwBlk_apply, show ¬ (q + 1 ≤ q) by omega]⟩,
      fun ⟨x, hx⟩ => Subtype.ext ?_⟩
    simp only [cwBlk_apply] at hx
    by_cases h0 : x.1 = 0
    · simp [h0] at hx
    · simp only [h0, ↓reduceIte] at hx
      by_cases hq : x.1 ≤ q
      · simp [hq] at hx
      · have hx2 := x.2; exact Fin.ext (by simp; omega)

theorem card_cw2_slice (q : ℕ) (s : Fin 5) :
    Fintype.card {x : Fin 2 → Fin (q + 2) // ∑ t : Fin 2, (cwBlk q (x t)).1 = s.1} =
      cw2Coeff q s.1 := by
  classical
  let e : {x : Fin 2 → Fin (q + 2) // ∑ t : Fin 2, (cwBlk q (x t)).1 = s.1} ≃
      Σ p : {p : Fin 3 × Fin 3 // p.1.1 + p.2.1 = s.1},
        {x : Fin (q + 2) // cwBlk q x = p.1.1} × {x : Fin (q + 2) // cwBlk q x = p.1.2} :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨⟨(cwBlk q (x 0), cwBlk q (x 1)), by simpa [Fin.sum_univ_two] using hx⟩,
          ⟨x 0, rfl⟩, ⟨x 1, rfl⟩⟩
      invFun := fun ⟨⟨⟨b0, b1⟩, hb⟩, ⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ =>
        ⟨![x0, x1], by simp [Fin.sum_univ_two, hx0, hx1, hb]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun t => by fin_cases t <;> rfl)
      right_inv := fun ⟨⟨⟨b0, b1⟩, hb⟩, ⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ => by
        dsimp only at hx0 hx1 ⊢
        have h0 : cwBlk q x0 = b0 := hx0
        have h1 : cwBlk q x1 = b1 := hx1
        refine Sigma.ext (Subtype.ext (Prod.ext h0 h1)) ?_
        cases h0; cases h1; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_cwBlk_fiber]
  let f : Fin 3 × Fin 3 → ℕ := fun p =>
    (match p.1 with | 0 => 1 | 1 => q | 2 => 1) * (match p.2 with | 0 => 1 | 1 => q | 2 => 1)
  change ∑ x : {p : Fin 3 × Fin 3 // p.1.1 + p.2.1 = s.1}, f x.1 = cw2Coeff q s.1
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1.1 + p.2.1 = s.1)
    (fun _ => by simp) f]
  fin_cases s <;>
    simp [f, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three, cw2Coeff] <;> ring

theorem cw2Tensor_support {F : Type*} [CommSemiring F] {q : ℕ}
    (idx : Fin 3 → Fin 2 → Fin (q + 2)) (h : cw2Tensor F q idx ≠ 0) :
    (fun j => cw2Blk q (idx j)) ∈ cw2Support := by
  simp only [cw2Tensor, Tensor.kronPow_apply] at h
  rw [Fin.prod_univ_two] at h
  have h0 : bigCW F 3 q (fun j => idx j 0) ≠ 0 := left_ne_zero_of_mul h
  have h1 : bigCW F 3 q (fun j => idx j 1) ≠ 0 := right_ne_zero_of_mul h
  have hs0 := (Finset.mem_filter.mp (bigCW_outerSupport _ h0)).2
  have hs1 := (Finset.mem_filter.mp (bigCW_outerSupport _ h1)).2
  rw [Fin.sum_univ_three] at hs0 hs1
  dsimp only at hs0 hs1
  rw [cw2Support, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  dsimp only [cw2Blk]
  omega

/-- Helper reindexing `mmTensor F a b c` when dimensions are equal. -/
private theorem mmTensor_congr_sameMode {F : Type*} [CommSemiring F] {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    SameModeEquiv (mmTensor F a₁ b₁ c₁) (mmTensor F a₂ b₂ c₂) := by
  subst ha; subst hb; subst hc
  exact SameModeEquiv.refl _

/-- Unified boundary equivalences for `cw2Block F q v`. -/
theorem cw2Block_boundary_z0_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 5} (hv : v ∈ cw2Support) (hz : v 2 = 0) :
    SameModeEquiv (cw2Block F q v) (mmTensor F 1 (cw2Coeff q (v 0).1) 1) := by
  have hsum := (Finset.mem_filter.mp hv).2
  have hv2 : (v 2).1 = 0 := congrArg Fin.val hz
  have hle : (v 0).1 ≤ 2 * Fintype.card (Fin 2) := by simp; omega
  have h1 : (v 1).1 = 2 * Fintype.card (Fin 2) - (v 0).1 := by simp; omega
  have htgt : ∀ j : Fin 3,
      (v j).1 = (![(v 0).1, 2 * Fintype.card (Fin 2) - (v 0).1, 0] : Fin 3 → ℕ) j := by
    intro j; fin_cases j <;> simp [h1, hv2]
  have hre : SameModeEquiv (cw2Block F q v)
      (fun idx : ∀ j : Fin 3, {x : Fin 2 → Fin (q + 2) //
          ∑ t : Fin 2, (cwBlk q (x t)).1 = ![(v 0).1, 2 * Fintype.card (Fin 2) - (v 0).1, 0] j} =>
        (Tensor.kronPi fun _ : Fin 2 => bigCW F 3 q) (fun j t => (idx j).1 t)) := by
    refine ⟨fun j => Equiv.subtypeEquivRight fun x => by
      rw [Fin.ext_iff, htgt j]; dsimp only [cw2Blk]; rw [Fin.sum_univ_two], fun idx => rfl⟩
  exact hre.trans ((cwKronPi_boundary_z0_sameMode F (ι := Fin 2) q (v 0).1 hle).trans
    (mmTensor_congr_sameMode rfl (card_cw2_slice q (v 0)) rfl))

theorem cw2Block_boundary_y0_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 5} (hv : v ∈ cw2Support) (hy : v 1 = 0) :
    SameModeEquiv (cw2Block F q v) (mmTensor F (cw2Coeff q (v 0).1) 1 1) := by
  have hsum := (Finset.mem_filter.mp hv).2
  have hv1 : (v 1).1 = 0 := congrArg Fin.val hy
  have hle : (v 0).1 ≤ 2 * Fintype.card (Fin 2) := by simp; omega
  have h2 : (v 2).1 = 2 * Fintype.card (Fin 2) - (v 0).1 := by simp; omega
  have htgt : ∀ j : Fin 3,
      (v j).1 = (![(v 0).1, 0, 2 * Fintype.card (Fin 2) - (v 0).1] : Fin 3 → ℕ) j := by
    intro j; fin_cases j <;> simp [h2, hv1]
  have hre : SameModeEquiv (cw2Block F q v)
      (fun idx : ∀ j : Fin 3, {x : Fin 2 → Fin (q + 2) //
          ∑ t : Fin 2, (cwBlk q (x t)).1 = ![(v 0).1, 0, 2 * Fintype.card (Fin 2) - (v 0).1] j} =>
        (Tensor.kronPi fun _ : Fin 2 => bigCW F 3 q) (fun j t => (idx j).1 t)) := by
    refine ⟨fun j => Equiv.subtypeEquivRight fun x => by
      rw [Fin.ext_iff, htgt j]; dsimp only [cw2Blk]; rw [Fin.sum_univ_two], fun idx => rfl⟩
  exact hre.trans ((cwKronPi_boundary_y0_sameMode F (ι := Fin 2) q (v 0).1 hle).trans
    (mmTensor_congr_sameMode (card_cw2_slice q (v 0)) rfl rfl))

theorem cw2Block_boundary_x0_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 5} (hv : v ∈ cw2Support) (hx : v 0 = 0) :
    SameModeEquiv (cw2Block F q v) (mmTensor F 1 1 (cw2Coeff q (v 1).1)) := by
  have hsum := (Finset.mem_filter.mp hv).2
  have hv0 : (v 0).1 = 0 := congrArg Fin.val hx
  have hle : (v 1).1 ≤ 2 * Fintype.card (Fin 2) := by simp; omega
  have h2 : (v 2).1 = 2 * Fintype.card (Fin 2) - (v 1).1 := by simp; omega
  have htgt : ∀ j : Fin 3,
      (v j).1 = (![0, (v 1).1, 2 * Fintype.card (Fin 2) - (v 1).1] : Fin 3 → ℕ) j := by
    intro j; fin_cases j <;> simp [h2, hv0]
  have hre : SameModeEquiv (cw2Block F q v)
      (fun idx : ∀ j : Fin 3, {x : Fin 2 → Fin (q + 2) //
          ∑ t : Fin 2, (cwBlk q (x t)).1 = ![0, (v 1).1, 2 * Fintype.card (Fin 2) - (v 1).1] j} =>
        (Tensor.kronPi fun _ : Fin 2 => bigCW F 3 q) (fun j t => (idx j).1 t)) := by
    refine ⟨fun j => Equiv.subtypeEquivRight fun x => by
      rw [Fin.ext_iff, htgt j]; dsimp only [cw2Blk]; rw [Fin.sum_univ_two], fun idx => rfl⟩
  exact hre.trans ((cwKronPi_boundary_x0_sameMode F (ι := Fin 2) q (v 1).1 hle).trans
    (mmTensor_congr_sameMode rfl rfl (card_cw2_slice q (v 1))))

/-- The 3 interior level-2 blocks: `(1, 1, 2)`, `(2, 1, 1)`, and `(1, 2, 1)`. -/
@[expose] def cw2IntVec (r : Fin 3) : Fin 3 → Fin 5 :=
  match r with
  | 0 => ![1, 1, 2]
  | 1 => ![2, 1, 1]
  | 2 => ![1, 2, 1]

theorem cw2IntVec_mem (r : Fin 3) : cw2IntVec r ∈ cw2Support := by
  fin_cases r <;> decide

/-- Fine 4-element tight support of interior level-2 block `cw2IntVec r`. -/
@[expose] def cw2IntSupport (r : Fin 3) : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun w =>
    (w 0).1 + (w 1).1 + (w 2).1 = 2 ∧
    (w 0).1 ≤ (cw2IntVec r 0).1 ∧ (w 1).1 ≤ (cw2IntVec r 1).1 ∧ (w 2).1 ≤ (cw2IntVec r 2).1

/-- Tightness certificate `α(j, b)` for every `cw2IntSupport r`: `b₀ + b₁ + (b₂ - 2) = 0`. -/
@[expose] def cw2IntTight : Fin 3 → Fin 3 → ℤ :=
  fun j b => if j = 2 then (b.1 : ℤ) - 2 else (b.1 : ℤ)

theorem cw2IntSupport_tight (r : Fin 3) : IsTightOn (cw2IntSupport r) cw2IntTight := by
  refine ⟨fun j a b h => ?_, fun w hw => ?_⟩
  · dsimp only [cw2IntTight] at h
    split_ifs at h <;> exact Fin.ext (by omega)
  · have hsum := (Finset.mem_filter.mp hw).2.1
    rw [Fin.sum_univ_three]
    dsimp only [cw2IntTight]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    omega

theorem cw2IntSupport_nonempty (r : Fin 3) : (cw2IntSupport r).Nonempty := by
  fin_cases r
  · exact ⟨![1, 1, 0], by decide⟩
  · exact ⟨![2, 0, 0], by decide⟩
  · exact ⟨![0, 2, 0], by decide⟩

/-- Dimensions `(a, b, c)` of a single-copy `bigCW F 3 q` block `b : Fin 3 → Fin 3`. -/
@[expose] def cw1Dims (q : ℕ) (b : Fin 3 → Fin 3) : ℕ × ℕ × ℕ :=
  if (b 0).1 = 1 ∧ (b 1).1 = 1 then (1, q, 1)
  else if (b 1).1 = 1 ∧ (b 2).1 = 1 then (1, 1, q)
  else if (b 0).1 = 1 ∧ (b 2).1 = 1 then (q, 1, 1)
  else (1, 1, 1)

theorem bigCW3_block_sameMode (F : Type*) [CommSemiring F] (q : ℕ) (b : Fin 3 → Fin 3)
    (hb : (b 0).1 + (b 1).1 + (b 2).1 = 2) :
    SameModeEquiv
      (fun idx : ∀ j : Fin 3, {x : Fin (q + 2) // cwBlk q x = b j} =>
        bigCW F 3 q (fun j => (idx j).1))
      (mmTensor F (cw1Dims q b).1 (cw1Dims q b).2.1 (cw1Dims q b).2.2) := by
  have hz_or : b 2 = 0 ∨ b 1 = 0 ∨ b 0 = 0 := by
    by_contra h; push Not at h
    have h0 : 1 ≤ (b 0).1 := Nat.pos_of_ne_zero fun h' => h.2.2 (Fin.ext h')
    have h1 : 1 ≤ (b 1).1 := Nat.pos_of_ne_zero fun h' => h.2.1 (Fin.ext h')
    have h2 : 1 ≤ (b 2).1 := Nat.pos_of_ne_zero fun h' => h.1 (Fin.ext h')
    omega
  have h1slice : ∀ s : Fin 3,
      Fintype.card {x : Fin 1 → Fin (q + 2) // ∑ t : Fin 1, (cwBlk q (x t)).1 = s.1} =
        match s with | 0 => 1 | 1 => q | 2 => 1 := fun s => by
    let e : {x : Fin 1 → Fin (q + 2) // ∑ t : Fin 1, (cwBlk q (x t)).1 = s.1} ≃
        {x : Fin (q + 2) // cwBlk q x = s} :=
      { toFun := fun ⟨x, hx⟩ => ⟨x 0, Fin.ext (by simpa using hx)⟩
        invFun := fun ⟨x, hx⟩ => ⟨fun _ => x, by simp [hx]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun t => by fin_cases t; rfl)
        right_inv := fun ⟨_, _⟩ => rfl }
    exact (Fintype.card_congr e).trans (card_cwBlk_fiber q s)
  have hre1 : ∀ tgt : Fin 3 → ℕ, (∀ j, (b j).1 = tgt j) →
      SameModeEquiv
        (fun idx : ∀ j : Fin 3, {x : Fin (q + 2) // cwBlk q x = b j} =>
          bigCW F 3 q (fun j => (idx j).1))
        (fun idx : ∀ j : Fin 3, {x : Fin 1 → Fin (q + 2) //
            ∑ t : Fin 1, (cwBlk q (x t)).1 = tgt j} =>
          (Tensor.kronPi fun _ : Fin 1 => bigCW F 3 q) (fun j t => (idx j).1 t)) := fun tgt ht => by
    refine ⟨fun j =>
      { toFun := fun ⟨x, hx⟩ => ⟨fun _ => x, by simp [hx, ht j]⟩
        invFun := fun ⟨x, hx⟩ => ⟨x 0, Fin.ext (by
          rw [Fin.sum_univ_one] at hx; rw [ht j]; exact hx)⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun t => by fin_cases t; rfl) },
      fun idx => by simp only [Tensor.kronPi_apply, Fin.prod_univ_one]; rfl⟩
  rcases hz_or with hz | hy | hx
  · have hv2 : (b 2).1 = 0 := congrArg Fin.val hz
    have hle : (b 0).1 ≤ 2 * Fintype.card (Fin 1) := by simp; omega
    have h1 : (b 1).1 = 2 * Fintype.card (Fin 1) - (b 0).1 := by simp; omega
    have hdim : cw1Dims q b = (1, match b 0 with | 0 => 1 | 1 => q | 2 => 1, 1) := by
      generalize hx0 : b 0 = x0
      generalize hx1 : b 1 = x1
      rw [hx0, hx1, hv2] at hb
      dsimp only [cw1Dims]; rw [hx0, hx1, hz]
      fin_cases x0 <;> fin_cases x1 <;> simp at hb ⊢
    rw [hdim]
    exact (hre1 ![(b 0).1, 2 * Fintype.card (Fin 1) - (b 0).1, 0] (fun j => by
        fin_cases j <;> simp [h1, hv2])).trans
      ((cwKronPi_boundary_z0_sameMode F (ι := Fin 1) q (b 0).1 hle).trans
        (mmTensor_congr_sameMode rfl (h1slice (b 0)) rfl))
  · have hv1 : (b 1).1 = 0 := congrArg Fin.val hy
    have hle : (b 0).1 ≤ 2 * Fintype.card (Fin 1) := by simp; omega
    have h2 : (b 2).1 = 2 * Fintype.card (Fin 1) - (b 0).1 := by simp; omega
    have hdim : cw1Dims q b = (match b 0 with | 0 => 1 | 1 => q | 2 => 1, 1, 1) := by
      generalize hx0 : b 0 = x0
      generalize hx2 : b 2 = x2
      rw [hx0, hv1, hx2] at hb
      dsimp only [cw1Dims]; rw [hx0, hy, hx2]
      fin_cases x0 <;> fin_cases x2 <;> simp at hb ⊢
    rw [hdim]
    exact (hre1 ![(b 0).1, 0, 2 * Fintype.card (Fin 1) - (b 0).1] (fun j => by
        fin_cases j <;> simp [h2, hv1])).trans
      ((cwKronPi_boundary_y0_sameMode F (ι := Fin 1) q (b 0).1 hle).trans
        (mmTensor_congr_sameMode (h1slice (b 0)) rfl rfl))
  · have hv0 : (b 0).1 = 0 := congrArg Fin.val hx
    have hle : (b 1).1 ≤ 2 * Fintype.card (Fin 1) := by simp; omega
    have h2 : (b 2).1 = 2 * Fintype.card (Fin 1) - (b 1).1 := by simp; omega
    have hdim : cw1Dims q b = (1, 1, match b 1 with | 0 => 1 | 1 => q | 2 => 1) := by
      generalize hx1 : b 1 = x1
      generalize hx2 : b 2 = x2
      rw [hv0, hx1, hx2] at hb
      dsimp only [cw1Dims]; rw [hx, hx1, hx2]
      fin_cases x1 <;> fin_cases x2 <;> simp at hb ⊢
    rw [hdim]
    exact (hre1 ![0, (b 1).1, 2 * Fintype.card (Fin 1) - (b 1).1] (fun j => by
        fin_cases j <;> simp [h2, hv0])).trans
      ((cwKronPi_boundary_x0_sameMode F (ι := Fin 1) q (b 1).1 hle).trans
        (mmTensor_congr_sameMode rfl rfl (h1slice (b 1))))

/-- Complementary single-copy block triple `v - w` for `w ∈ cw2IntSupport r`. -/
@[expose] def cw2IntRem (r : Fin 3) (w : Fin 3 → Fin 3) : Fin 3 → Fin 3 :=
  fun j => ⟨(cw2IntVec r j).1 - (w j).1, by
    have : (cw2IntVec r j).1 ≤ 2 := by fin_cases r <;> fin_cases j <;> decide
    omega⟩

/-- Product `mmTensor` dimensions of the sub-block `w ∈ cw2IntSupport r` of
`cw2Block F q (cw2IntVec r)`. -/
@[expose] def cw2IntSubDims (q : ℕ) (r : Fin 3) (w : Fin 3 → Fin 3) : ℕ × ℕ × ℕ :=
  let d0 := cw1Dims q w
  let d1 := cw1Dims q (cw2IntRem r w)
  (d0.1 * d1.1, d0.2.1 * d1.2.1, d0.2.2 * d1.2.2)

/-- Every sub-block `w ∈ cw2IntSupport r` of `cw2Block F q (cw2IntVec r)` is mode-preservingly
equivalent to `mmTensor` of `cw2IntSubDims q r w`. -/
theorem cw2Int_subblock_sameMode (F : Type*) [CommSemiring F] (q : ℕ) (r : Fin 3)
    (w : cw2IntSupport r) :
    SameModeEquiv
      (fun idx : ∀ j : Fin 3,
          {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec r j} //
            cwBlk q (x.1 0) = w.1 j} =>
        cw2Block F q (cw2IntVec r) (fun j => (idx j).1))
      (mmTensor F (cw2IntSubDims q r w.1).1 (cw2IntSubDims q r w.1).2.1
        (cw2IntSubDims q r w.1).2.2) := by
  have hw := (Finset.mem_filter.mp w.2).2
  have hsum0 : (w.1 0).1 + (w.1 1).1 + (w.1 2).1 = 2 := hw.1
  have hsum_v : (cw2IntVec r 0).1 + (cw2IntVec r 1).1 + (cw2IntVec r 2).1 = 4 := by
    fin_cases r <;> decide
  have hsum1 : (cw2IntRem r w.1 0).1 + (cw2IntRem r w.1 1).1 + (cw2IntRem r w.1 2).1 = 2 := by
    dsimp only [cw2IntRem]
    have h0 := hw.2.1; have h1 := hw.2.2.1; have h2 := hw.2.2.2
    omega
  have hsplit : SameModeEquiv
      (fun idx : ∀ j : Fin 3,
          {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec r j} //
            cwBlk q (x.1 0) = w.1 j} =>
        cw2Block F q (cw2IntVec r) (fun j => (idx j).1))
      (Tensor.kron
        (fun idx : ∀ j : Fin 3, {x : Fin (q + 2) // cwBlk q x = w.1 j} =>
          bigCW F 3 q (fun j => (idx j).1))
        (fun idx : ∀ j : Fin 3, {x : Fin (q + 2) // cwBlk q x = cw2IntRem r w.1 j} =>
          bigCW F 3 q (fun j => (idx j).1))) := by
    let eMode : ∀ j : Fin 3,
        {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec r j} //
          cwBlk q (x.1 0) = w.1 j} ≃
        ({x : Fin (q + 2) // cwBlk q x = w.1 j} ×
          {x : Fin (q + 2) // cwBlk q x = cw2IntRem r w.1 j}) := fun j =>
      { toFun := fun ⟨⟨x, hx⟩, hx0⟩ =>
          (⟨x 0, hx0⟩, ⟨x 1, Fin.ext (by
            have h : (cwBlk q (x 0)).1 + (cwBlk q (x 1)).1 = (cw2IntVec r j).1 :=
              congrArg Fin.val hx
            have h0 : (cwBlk q (x 0)).1 = (w.1 j).1 := congrArg Fin.val hx0
            dsimp only [cw2IntRem]; omega)⟩)
        invFun := fun ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ =>
          ⟨⟨![x0, x1], Fin.ext (by
            dsimp only [cw2Blk]
            have h0 : (cwBlk q x0).1 = (w.1 j).1 := congrArg Fin.val hx0
            have h1 : (cwBlk q x1).1 = (cw2IntVec r j).1 - (w.1 j).1 := congrArg Fin.val hx1
            have hle : (w.1 j).1 ≤ (cw2IntVec r j).1 := by
              fin_cases j
              · exact hw.2.1
              · exact hw.2.2.1
              · exact hw.2.2.2
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
            omega)⟩, by simpa using hx0⟩
        left_inv := fun ⟨⟨x, _⟩, _⟩ =>
          Subtype.ext (Subtype.ext (funext fun t => by fin_cases t <;> rfl))
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    refine ⟨eMode, fun idx => ?_⟩
    simp only [cw2Block, cw2Tensor, Tensor.kronPow_apply, Tensor.kron_apply, Fin.prod_univ_two,
      eMode, Equiv.coe_fn_mk]
  have hb0 := bigCW3_block_sameMode F q w.1 hsum0
  have hb1 := bigCW3_block_sameMode F q (cw2IntRem r w.1) hsum1
  have hk := mmTensor_kron_sameMode F
    (cw1Dims q w.1).1 (cw1Dims q w.1).2.1 (cw1Dims q w.1).2.2
    (cw1Dims q (cw2IntRem r w.1)).1 (cw1Dims q (cw2IntRem r w.1)).2.1
    (cw1Dims q (cw2IntRem r w.1)).2.2
  exact hsplit.trans ((hb0.kron hb1).trans hk)

/-- Support membership for the fine block partition `x ↦ cwBlk q (x.1 0)` on `cw2Block`. -/
theorem cw2Int_fineSupport {F : Type*} [CommSemiring F] {q : ℕ} (r : Fin 3)
    (idx : ∀ j : Fin 3, {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec r j})
    (h : cw2Block F q (cw2IntVec r) idx ≠ 0) :
    (fun j => cwBlk q ((idx j).1 0)) ∈ cw2IntSupport r := by
  simp only [cw2Block, cw2Tensor, Tensor.kronPow_apply] at h
  rw [Fin.prod_univ_two] at h
  have h0 : bigCW F 3 q (fun j => (idx j).1 0) ≠ 0 := left_ne_zero_of_mul h
  have hs0 := (Finset.mem_filter.mp (bigCW_outerSupport _ h0)).2
  rw [Fin.sum_univ_three] at hs0
  dsimp only at hs0
  rw [cw2IntSupport, Finset.mem_filter]
  have h0j := congrArg Fin.val (idx 0).2
  have h1j := congrArg Fin.val (idx 1).2
  have h2j := congrArg Fin.val (idx 2).2
  dsimp only [cw2Blk] at h0j h1j h2j
  refine ⟨Finset.mem_univ _, hs0, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-! ### Section 3: Fourth-Power CW Tensor, Boundary & Interior Split Decompositions -/

/-- Fourth Kronecker power of `bigCW F 3 q`, structured as `(cw2Tensor F q)^{\otimes 2}`. -/
@[expose] def cw4Tensor (F : Type*) [CommSemiring F] (q : ℕ) :
    Tensor F (fun _ : Fin 3 => Fin 2 → Fin 2 → Fin (q + 2)) :=
  (cw2Tensor F q).kronPow 2

/-- Level-4 block partition into `Fin 9` by summing the two level-2 block indices. -/
@[expose] def cw4Blk (q : ℕ) (x : Fin 2 → Fin 2 → Fin (q + 2)) : Fin 9 :=
  ⟨(cw2Blk q (x 0)).1 + (cw2Blk q (x 1)).1, by
    have := (cw2Blk q (x 0)).2; have := (cw2Blk q (x 1)).2; omega⟩

/-- Support of `cw4Tensor`: all 45 triples in `Fin 3 → Fin 9` summing to `8`. -/
@[expose] def cw4Support : Finset (Fin 3 → Fin 9) :=
  Finset.univ.filter fun v => (v 0).1 + (v 1).1 + (v 2).1 = 8

theorem mem_cw4Support {v : Fin 3 → Fin 9} :
    v ∈ cw4Support ↔ (v 0).1 + (v 1).1 + (v 2).1 = 8 := by
  simp [cw4Support]

/-- The 21 interior level-4 blocks: `v ∈ cw4Support` with all three coordinates nonzero. -/
@[expose] def cw4IntSupport : Finset (Fin 3 → Fin 9) :=
  cw4Support.filter fun v => v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0

theorem mem_cw4IntSupport {v : Fin 3 → Fin 9} :
    v ∈ cw4IntSupport ↔ v ∈ cw4Support ∧ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 := by
  simp [cw4IntSupport]

/-- Tightness certificate for `cw4Support`: `v₀ + v₁ + (v₂ - 8) = 0`. -/
@[expose] def cw4Tight : Fin 3 → Fin 9 → ℤ :=
  fun j b => if j = 2 then (b.1 : ℤ) - 8 else (b.1 : ℤ)

theorem cw4Support_tight : IsTightOn cw4Support cw4Tight := by
  refine ⟨fun j a b h => ?_, fun v hv => ?_⟩
  · dsimp only [cw4Tight] at h
    split_ifs at h <;> exact Fin.ext (by omega)
  · have hsum := (Finset.mem_filter.mp hv).2
    rw [Fin.sum_univ_three]
    dsimp only [cw4Tight]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    omega

theorem cw4Support_nonempty : cw4Support.Nonempty := ⟨![2, 2, 4], by decide⟩

theorem cw4IntSupport_nonempty : cw4IntSupport.Nonempty := ⟨![2, 2, 4], by decide⟩

/-- Level-4 block subtensor of `cw4Tensor F q` at `v : Fin 3 → Fin 9`. -/
@[expose] def cw4Block (F : Type*) [CommSemiring F] (q : ℕ) (v : Fin 3 → Fin 9) :
    Tensor F (fun j : Fin 3 => {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = v j}) :=
  fun idx => cw4Tensor F q (fun j => (idx j).1)

theorem cw4Tensor_support {F : Type*} [CommSemiring F] {q : ℕ}
    (idx : Fin 3 → Fin 2 → Fin 2 → Fin (q + 2)) (h : cw4Tensor F q idx ≠ 0) :
    (fun j => cw4Blk q (idx j)) ∈ cw4Support := by
  simp only [cw4Tensor, Tensor.kronPow_apply] at h
  rw [Fin.prod_univ_two] at h
  have h0 : cw2Tensor F q (fun j => idx j 0) ≠ 0 := left_ne_zero_of_mul h
  have h1 : cw2Tensor F q (fun j => idx j 1) ≠ 0 := right_ne_zero_of_mul h
  have hs0 := (Finset.mem_filter.mp (cw2Tensor_support _ h0)).2
  have hs1 := (Finset.mem_filter.mp (cw2Tensor_support _ h1)).2
  dsimp only at hs0 hs1
  rw [cw4Support, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  dsimp only [cw4Blk]
  omega

theorem hasBorderRankLe_cw4Tensor (F : Type*) [CommRing F] (q : ℕ) :
    HasBorderRankLe (cw4Tensor F q) ((q + 2) ^ 4) := by
  have h1 : HasBorderRankLe (bigCW F 3 q) (q + 2) := lem_brank_bigCW F
  have h2 : HasBorderRankLe (cw2Tensor F q) ((q + 2) ^ 2) := by
    have hp := HasBorderRankLe.kronPi (fun _ : Fin 2 => h1)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  have h4 : HasBorderRankLe (cw4Tensor F q) (((q + 2) ^ 2) ^ 2) := by
    have hp := HasBorderRankLe.kronPi (fun _ : Fin 2 => h2)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  rwa [← pow_mul] at h4

theorem card_cw4_slice (q : ℕ) (s : Fin 9) :
    Fintype.card {x : Fin 2 × Fin 2 → Fin (q + 2) //
        ∑ t : Fin 2 × Fin 2, (cwBlk q (x t)).1 = s.1} = cw4Coeff q s.1 := by
  classical
  let e : {x : Fin 2 × Fin 2 → Fin (q + 2) //
      ∑ t : Fin 2 × Fin 2, (cwBlk q (x t)).1 = s.1} ≃
      Σ i : {i : Fin 5 // i.1 ≤ s.1 ∧ s.1 - i.1 ≤ 4},
        {x : Fin 2 → Fin (q + 2) // ∑ t : Fin 2, (cwBlk q (x t)).1 = i.1.1} ×
        {x : Fin 2 → Fin (q + 2) // ∑ t : Fin 2, (cwBlk q (x t)).1 = s.1 - i.1.1} :=
    { toFun := fun ⟨x, hx⟩ =>
        let s0 : Fin 5 := cw2Blk q (fun b => x (0, b))
        let s1 : Fin 5 := cw2Blk q (fun b => x (1, b))
        have hsum : s0.1 + s1.1 = s.1 := by
          rw [Fintype.sum_prod_type, Fin.sum_univ_two] at hx
          simpa [s0, s1, cw2Blk, Fin.sum_univ_two] using hx
        ⟨⟨s0, by omega, by have := s1.2; omega⟩,
          ⟨fun b => x (0, b), by simp [s0, cw2Blk, Fin.sum_univ_two]⟩,
          ⟨fun b => x (1, b), by
            have h1 : ∑ t : Fin 2, (cwBlk q ((fun b => x (1, b)) t)).1 = s1.1 := by
              simp [s1, cw2Blk, Fin.sum_univ_two]
            change ∑ t : Fin 2, (cwBlk q ((fun b => x (1, b)) t)).1 = s.1 - s0.1
            omega⟩⟩
      invFun := fun ⟨⟨i, hi1, hi2⟩, ⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ =>
        ⟨fun p => if p.1 = 0 then x0 p.2 else x1 p.2, by
          rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hx0, hx1]
          omega⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun ⟨a, b⟩ => by fin_cases a <;> rfl)
      right_inv := fun ⟨⟨i, hi1, hi2⟩, ⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ => by
        have hs0 : cw2Blk q x0 = i := Fin.ext (by simpa [cw2Blk, Fin.sum_univ_two] using hx0)
        refine Sigma.ext (Subtype.ext hs0) ?_
        cases hs0; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_prod]
  have hterm : ∀ i : {i : Fin 5 // i.1 ≤ s.1 ∧ s.1 - i.1 ≤ 4},
      Fintype.card {x : Fin 2 → Fin (q + 2) // ∑ t : Fin 2, (cwBlk q (x t)).1 = i.1.1} *
        Fintype.card {x : Fin 2 → Fin (q + 2) // ∑ t : Fin 2, (cwBlk q (x t)).1 = s.1 - i.1.1} =
      cw2Coeff q i.1.1 * cw2Coeff q (s.1 - i.1.1) := fun ⟨i, hi1, hi2⟩ => by
    rw [card_cw2_slice q i, card_cw2_slice q ⟨s.1 - i.1, by omega⟩]
  simp_rw [hterm]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin 5 => i.1 ≤ s.1 ∧ s.1 - i.1 ≤ 4)
    (fun _ => by simp) (fun i : Fin 5 => cw2Coeff q i.1 * cw2Coeff q (s.1 - i.1))]
  rw [Finset.sum_filter]
  rfl

private lemma cw4Block_re_prod (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 9} (tgt : Fin 3 → ℕ) (ht : ∀ j, (v j).1 = tgt j) :
    SameModeEquiv (cw4Block F q v)
      (fun idx : ∀ j : Fin 3, {x : Fin 2 × Fin 2 → Fin (q + 2) //
          ∑ p : Fin 2 × Fin 2, (cwBlk q (x p)).1 = tgt j} =>
        (Tensor.kronPi fun _ : Fin 2 × Fin 2 => bigCW F 3 q) (fun j p => (idx j).1 p)) := by
  have hsum_eq : ∀ x : Fin 2 → Fin 2 → Fin (q + 2),
      ∑ p : Fin 2 × Fin 2, (cwBlk q (x p.1 p.2)).1 = (cw4Blk q x).1 := fun x => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  refine ⟨fun j =>
    { toFun := fun ⟨x, hx⟩ => ⟨fun p => x p.1 p.2, by rw [hsum_eq, hx, ht j]⟩
      invFun := fun ⟨x, hx⟩ => ⟨fun a b => x (a, b),
        Fin.ext (by rw [← hsum_eq, ht j]; exact hx)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun idx => ?_⟩
  simp only [cw4Block, cw4Tensor, cw2Tensor, Tensor.kronPow_apply, Tensor.kronPi_apply,
    Fintype.prod_prod_type]; rfl

theorem cw4Block_boundary_z0_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 9} (hv : v ∈ cw4Support) (hz : v 2 = 0) :
    SameModeEquiv (cw4Block F q v) (mmTensor F 1 (cw4Coeff q (v 0).1) 1) := by
  have hsum := (Finset.mem_filter.mp hv).2
  have hv2 : (v 2).1 = 0 := congrArg Fin.val hz
  have hle : (v 0).1 ≤ 2 * Fintype.card (Fin 2 × Fin 2) := by simp; omega
  have h1 : (v 1).1 = 2 * Fintype.card (Fin 2 × Fin 2) - (v 0).1 := by simp; omega
  exact (cw4Block_re_prod F q ![(v 0).1, 2 * Fintype.card (Fin 2 × Fin 2) - (v 0).1, 0]
      (fun j => by fin_cases j <;> simp [h1, hv2])).trans
    ((cwKronPi_boundary_z0_sameMode F (ι := Fin 2 × Fin 2) q (v 0).1 hle).trans
      (mmTensor_congr_sameMode rfl (card_cw4_slice q (v 0)) rfl))

theorem cw4Block_boundary_y0_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 9} (hv : v ∈ cw4Support) (hy : v 1 = 0) :
    SameModeEquiv (cw4Block F q v) (mmTensor F (cw4Coeff q (v 0).1) 1 1) := by
  have hsum := (Finset.mem_filter.mp hv).2
  have hv1 : (v 1).1 = 0 := congrArg Fin.val hy
  have hle : (v 0).1 ≤ 2 * Fintype.card (Fin 2 × Fin 2) := by simp; omega
  have h2 : (v 2).1 = 2 * Fintype.card (Fin 2 × Fin 2) - (v 0).1 := by simp; omega
  exact (cw4Block_re_prod F q ![(v 0).1, 0, 2 * Fintype.card (Fin 2 × Fin 2) - (v 0).1]
      (fun j => by fin_cases j <;> simp [h2, hv1])).trans
    ((cwKronPi_boundary_y0_sameMode F (ι := Fin 2 × Fin 2) q (v 0).1 hle).trans
      (mmTensor_congr_sameMode (card_cw4_slice q (v 0)) rfl rfl))

theorem cw4Block_boundary_x0_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 9} (hv : v ∈ cw4Support) (hx : v 0 = 0) :
    SameModeEquiv (cw4Block F q v) (mmTensor F 1 1 (cw4Coeff q (v 1).1)) := by
  have hsum := (Finset.mem_filter.mp hv).2
  have hv0 : (v 0).1 = 0 := congrArg Fin.val hx
  have hle : (v 1).1 ≤ 2 * Fintype.card (Fin 2 × Fin 2) := by simp; omega
  have h2 : (v 2).1 = 2 * Fintype.card (Fin 2 × Fin 2) - (v 1).1 := by simp; omega
  exact (cw4Block_re_prod F q ![0, (v 1).1, 2 * Fintype.card (Fin 2 × Fin 2) - (v 1).1]
      (fun j => by fin_cases j <;> simp [h2, hv0])).trans
    ((cwKronPi_boundary_x0_sameMode F (ι := Fin 2 × Fin 2) q (v 1).1 hle).trans
      (mmTensor_congr_sameMode rfl rfl (card_cw4_slice q (v 1))))

/-- Valid level-2 splits `w ∈ cw2Support` of a level-4 block `v : Fin 3 → Fin 9` such that
`v - w ∈ cw2Support`. -/
@[expose] def cw4Splits (v : Fin 3 → Fin 9) : Finset (Fin 3 → Fin 5) :=
  cw2Support.filter fun w =>
    (w 0).1 ≤ (v 0).1 ∧ (w 1).1 ≤ (v 1).1 ∧ (w 2).1 ≤ (v 2).1 ∧
    (v 0).1 - (w 0).1 ≤ 4 ∧ (v 1).1 - (w 1).1 ≤ 4 ∧ (v 2).1 - (w 2).1 ≤ 4

theorem mem_cw4Splits {v : Fin 3 → Fin 9} {w : Fin 3 → Fin 5} :
    w ∈ cw4Splits v ↔ w ∈ cw2Support ∧
      (w 0).1 ≤ (v 0).1 ∧ (w 1).1 ≤ (v 1).1 ∧ (w 2).1 ≤ (v 2).1 ∧
      (v 0).1 - (w 0).1 ≤ 4 ∧ (v 1).1 - (w 1).1 ≤ 4 ∧ (v 2).1 - (w 2).1 ≤ 4 := by
  simp [cw4Splits]

/-- Complementary level-2 block `v - w` for a split `w ∈ cw4Splits v`. -/
@[expose] def cw4SplitRem (v : Fin 3 → Fin 9) (w : Fin 3 → Fin 5) : Fin 3 → Fin 5 :=
  fun j => ⟨min 4 ((v j).1 - (w j).1), by omega⟩

theorem cw4SplitRem_mem {v : Fin 3 → Fin 9} (hv : v ∈ cw4Support) {w : Fin 3 → Fin 5}
    (hw : w ∈ cw4Splits v) : cw4SplitRem v w ∈ cw2Support := by
  have hvs := (Finset.mem_filter.mp hv).2
  obtain ⟨hw2, h0, h1, h2, r0, r1, r2⟩ := Finset.mem_filter.mp hw
  have hws := (Finset.mem_filter.mp hw2).2
  rw [cw2Support, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  dsimp only [cw4SplitRem]
  omega

/-- Tightness certificate for `cw4Splits v`: `w₀ + w₁ + (w₂ - 4) = 0`. -/
@[expose] def cw2Tight : Fin 3 → Fin 5 → ℤ :=
  fun j b => if j = 2 then (b.1 : ℤ) - 4 else (b.1 : ℤ)

theorem cw4Splits_tight (v : Fin 3 → Fin 9) : IsTightOn (cw4Splits v) cw2Tight := by
  refine ⟨fun j a b h => ?_, fun w hw => ?_⟩
  · dsimp only [cw2Tight] at h
    split_ifs at h <;> exact Fin.ext (by omega)
  · have hws := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    rw [Fin.sum_univ_three]
    dsimp only [cw2Tight]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    omega

theorem cw4Splits_nonempty {v : Fin 3 → Fin 9} (hv : v ∈ cw4Support) : (cw4Splits v).Nonempty := by
  have hvs := (Finset.mem_filter.mp hv).2
  let a := min (v 0).1 4
  let b := min (v 1).1 (4 - a)
  let c := 4 - a - b
  refine ⟨![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩], ?_⟩
  rw [cw4Splits, Finset.mem_filter, cw2Support, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, by change a + b + c = 4; dsimp only [a, b, c]; omega⟩, ?_⟩
  change a ≤ (v 0).1 ∧ b ≤ (v 1).1 ∧ c ≤ (v 2).1 ∧
    (v 0).1 - a ≤ 4 ∧ (v 1).1 - b ≤ 4 ∧ (v 2).1 - c ≤ 4
  dsimp only [a, b, c]; omega

theorem cw4Block_midSupport {F : Type*} [CommSemiring F] {q : ℕ}
    {v : Fin 3 → Fin 9}
    (idx : ∀ j : Fin 3, {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = v j})
    (h : cw4Block F q v idx ≠ 0) :
    (fun j => cw2Blk q ((idx j).1 0)) ∈ cw4Splits v := by
  simp only [cw4Block, cw4Tensor, Tensor.kronPow_apply] at h
  rw [Fin.prod_univ_two] at h
  have h0 := cw2Tensor_support _ (left_ne_zero_of_mul h)
  rw [cw4Splits, Finset.mem_filter]
  refine ⟨h0, ?_⟩
  have hj : ∀ j : Fin 3, (cw2Blk q ((idx j).1 0)).1 + (cw2Blk q ((idx j).1 1)).1 = (v j).1 :=
    fun j => congrArg Fin.val (idx j).2
  have hb0 := (cw2Blk q ((idx 0).1 1)).2
  have hb1 := (cw2Blk q ((idx 1).1 1)).2
  have hb2 := (cw2Blk q ((idx 2).1 1)).2
  have h0j := hj 0; have h1j := hj 1; have h2j := hj 2
  dsimp only
  omega

/-- Every Stage-2 sub-block `w ∈ cw4Splits v` of `cw4Block F q v` is mode-preservingly equivalent
to `(cw2Block F q w).kron (cw2Block F q (cw4SplitRem v w))`. -/
theorem cw4Block_midSubblock_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 9} (w : cw4Splits v) :
    SameModeEquiv
      (fun idx : ∀ j : Fin 3,
          {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = v j} //
            cw2Blk q (x.1 0) = w.1 j} =>
        cw4Block F q v (fun j => (idx j).1))
      ((cw2Block F q w.1).kron (cw2Block F q (cw4SplitRem v w.1))) := by
  obtain ⟨_, h0, h1, h2, r0, r1, r2⟩ := Finset.mem_filter.mp w.2
  have hle : ∀ j : Fin 3, (w.1 j).1 ≤ (v j).1 ∧ (v j).1 - (w.1 j).1 ≤ 4 := fun j => by
    fin_cases j
    · exact ⟨h0, r0⟩
    · exact ⟨h1, r1⟩
    · exact ⟨h2, r2⟩
  let eMode : ∀ j : Fin 3,
      {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = v j} //
        cw2Blk q (x.1 0) = w.1 j} ≃
      ({x : Fin 2 → Fin (q + 2) // cw2Blk q x = w.1 j} ×
        {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw4SplitRem v w.1 j}) := fun j =>
    { toFun := fun ⟨⟨x, hx⟩, hx0⟩ =>
        (⟨x 0, hx0⟩, ⟨x 1, Fin.ext (by
          have h : (cw2Blk q (x 0)).1 + (cw2Blk q (x 1)).1 = (v j).1 := congrArg Fin.val hx
          have h0' : (cw2Blk q (x 0)).1 = (w.1 j).1 := congrArg Fin.val hx0
          have hr := (hle j).2
          dsimp only [cw4SplitRem]; rw [min_eq_right hr]; omega)⟩)
      invFun := fun ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ =>
        ⟨⟨![x0, x1], Fin.ext (by
          dsimp only [cw4Blk]
          have h0' : (cw2Blk q x0).1 = (w.1 j).1 := congrArg Fin.val hx0
          have h1' : (cw2Blk q x1).1 = (v j).1 - (w.1 j).1 := by
            have := congrArg Fin.val hx1
            dsimp only [cw4SplitRem] at this
            have hr := (hle j).2
            omega
          have hl := (hle j).1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0', h1']
          omega)⟩, by simpa using hx0⟩
      left_inv := fun ⟨⟨x, _⟩, _⟩ =>
        Subtype.ext (Subtype.ext (funext fun t => by fin_cases t <;> rfl))
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  refine ⟨eMode, fun idx => ?_⟩
  simp only [cw4Block, cw4Tensor, Tensor.kronPow_apply, Tensor.kron_apply, cw2Block,
    Fin.prod_univ_two, eMode, Equiv.coe_fn_mk]

/-- Every boundary `v : cw4Support` maps to an explicit `mmTensor` triple `(a, b, c)`. -/
@[expose] def cw4BndDims (q : ℕ) (v : Fin 3 → Fin 9) : ℕ × ℕ × ℕ :=
  if v 2 = 0 then (1, cw4Coeff q (v 0).1, 1)
  else if v 1 = 0 then (cw4Coeff q (v 0).1, 1, 1)
  else (1, 1, cw4Coeff q (v 1).1)

theorem cw4BndDims_eq (q : ℕ) (v : Fin 3 → Fin 9) :
    cw4BndDims q v =
      if v 2 = 0 then (1, cw4Coeff q (v 0).1, 1)
      else if v 1 = 0 then (cw4Coeff q (v 0).1, 1, 1)
      else (1, 1, cw4Coeff q (v 1).1) := rfl

theorem cw4Block_bnd_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {v : Fin 3 → Fin 9} (hv : v ∈ cw4Support) (hbnd : v ∉ cw4IntSupport) :
    SameModeEquiv (cw4Block F q v)
      (mmTensor F (cw4BndDims q v).1 (cw4BndDims q v).2.1 (cw4BndDims q v).2.2) := by
  by_cases h2 : v 2 = 0
  · have hd : cw4BndDims q v = (1, cw4Coeff q (v 0).1, 1) := by simp [cw4BndDims, h2]
    exact (cw4Block_boundary_z0_sameMode F q hv h2).trans
      (mmTensor_congr_sameMode (congrArg Prod.fst hd).symm
        (congrArg (fun x => x.2.1) hd).symm (congrArg (fun x => x.2.2) hd).symm)
  · by_cases h1 : v 1 = 0
    · have hd : cw4BndDims q v = (cw4Coeff q (v 0).1, 1, 1) := by simp [cw4BndDims, h2, h1]
      exact (cw4Block_boundary_y0_sameMode F q hv h1).trans
        (mmTensor_congr_sameMode (congrArg Prod.fst hd).symm
          (congrArg (fun x => x.2.1) hd).symm (congrArg (fun x => x.2.2) hd).symm)
    · have h0 : v 0 = 0 := by
        by_contra h0
        exact hbnd (Finset.mem_filter.mpr ⟨hv, h0, h1, h2⟩)
      have hd : cw4BndDims q v = (1, 1, cw4Coeff q (v 1).1) := by simp [cw4BndDims, h2, h1]
      exact (cw4Block_boundary_x0_sameMode F q hv h0).trans
        (mmTensor_congr_sameMode (congrArg Prod.fst hd).symm
          (congrArg (fun x => x.2.1) hd).symm (congrArg (fun x => x.2.2) hd).symm)

/-- Every boundary `u : cw2Support` maps to an explicit `mmTensor` triple `(a, b, c)`. -/
@[expose] def cw2BndDims (q : ℕ) (u : Fin 3 → Fin 5) : ℕ × ℕ × ℕ :=
  if u 2 = 0 then (1, cw2Coeff q (u 0).1, 1)
  else if u 1 = 0 then (cw2Coeff q (u 0).1, 1, 1)
  else (1, 1, cw2Coeff q (u 1).1)

theorem cw2BndDims_eq (q : ℕ) (u : Fin 3 → Fin 5) :
    cw2BndDims q u =
      if u 2 = 0 then (1, cw2Coeff q (u 0).1, 1)
      else if u 1 = 0 then (cw2Coeff q (u 0).1, 1, 1)
      else (1, 1, cw2Coeff q (u 1).1) := rfl

theorem cw2Support_isInt_iff (u : cw2Support) :
    (u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0) ↔ ∃ r : Fin 3, u.1 = cw2IntVec r := by
  have hsum := (Finset.mem_filter.mp u.2).2
  constructor
  · rintro ⟨h0, h1, h2⟩
    have p0 : 1 ≤ (u.1 0).1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
    have p1 : 1 ≤ (u.1 1).1 := Nat.pos_of_ne_zero fun h => h1 (Fin.ext h)
    have p2 : 1 ≤ (u.1 2).1 := Nat.pos_of_ne_zero fun h => h2 (Fin.ext h)
    by_cases c0 : (u.1 0).1 = 2
    · exact ⟨1, funext fun j => by fin_cases j <;> apply Fin.ext <;> dsimp [cw2IntVec] <;> omega⟩
    · by_cases c1 : (u.1 1).1 = 2
      · exact ⟨2, funext fun j => by fin_cases j <;> apply Fin.ext <;> dsimp [cw2IntVec] <;> omega⟩
      · exact ⟨0, funext fun j => by fin_cases j <;> apply Fin.ext <;> dsimp [cw2IntVec] <;> omega⟩
  · rintro ⟨r, hr⟩
    rw [hr]; fin_cases r <;> decide

theorem cw2Block_bnd_sameMode (F : Type*) [CommSemiring F] (q : ℕ)
    {u : Fin 3 → Fin 5} (hu : u ∈ cw2Support) (hbnd : ¬ (u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0)) :
    SameModeEquiv (cw2Block F q u)
      (mmTensor F (cw2BndDims q u).1 (cw2BndDims q u).2.1 (cw2BndDims q u).2.2) := by
  by_cases h2 : u 2 = 0
  · have hd : cw2BndDims q u = (1, cw2Coeff q (u 0).1, 1) := by simp [cw2BndDims, h2]
    exact (cw2Block_boundary_z0_sameMode F q hu h2).trans
      (mmTensor_congr_sameMode (congrArg Prod.fst hd).symm
        (congrArg (fun x => x.2.1) hd).symm (congrArg (fun x => x.2.2) hd).symm)
  · by_cases h1 : u 1 = 0
    · have hd : cw2BndDims q u = (cw2Coeff q (u 0).1, 1, 1) := by simp [cw2BndDims, h2, h1]
      exact (cw2Block_boundary_y0_sameMode F q hu h1).trans
        (mmTensor_congr_sameMode (congrArg Prod.fst hd).symm
          (congrArg (fun x => x.2.1) hd).symm (congrArg (fun x => x.2.2) hd).symm)
    · have h0 : u 0 = 0 := by
        by_contra h0; exact hbnd ⟨h0, h1, h2⟩
      have hd : cw2BndDims q u = (1, 1, cw2Coeff q (u 1).1) := by simp [cw2BndDims, h2, h1]
      exact (cw2Block_boundary_x0_sameMode F q hu h0).trans
        (mmTensor_congr_sameMode (congrArg Prod.fst hd).symm
          (congrArg (fun x => x.2.1) hd).symm (congrArg (fun x => x.2.2) hd).symm)

end

end Papers.arxiv_2602_11975
