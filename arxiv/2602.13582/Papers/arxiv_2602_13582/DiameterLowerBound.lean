module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard and Luca Sabatini,
"Expanding groups with large diameter", arXiv:2602.13582 (v1),
https://arxiv.org/abs/2602.13582. Original paper copyright (c) 2026 Sean Eberhard and
Luca Sabatini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_13582.Defs

import Mathlib.GroupTheory.Perm.Fin

/-!
# Generating Sets and Lee-Metric Diameter Lower Bounds (`arXiv:2602.13582v1`)

Formalizes the group cardinality of `G_{n, p} = V₀ ⋊ S_n`, the bounded-size generating set
`Y = {(1, -1, 0, …, 0), (1, 2), (1, 2, …, n)}`, connectivity of `Cay(G_{n, p}, Y)`, and the
sharp Lee-metric diameter lower bounds `⌊p / 2⌋` and `⌊n / 2⌋ ⌊p / 2⌋` from Section 1 of
Sean Eberhard and Luca Sabatini, *Expanding groups with large diameter* (`arXiv:2602.13582v1`).
-/

namespace Papers.arxiv_2602_13582

open scoped BigOperators Papers.arxiv_2602_13582

public section

/-! ### Group Cardinality and Nontriviality -/

/-- Scoped `Fintype` instance for `EberhardSabatiniGroup n p`. -/
scoped instance instFintypeEberhardSabatiniGroup (n p : ℕ) [NeZero p] :
    Fintype (EberhardSabatiniGroup n p) :=
  Fintype.ofEquiv (Multiplicative (deletedPermSubmodule n p) × Equiv.Perm (Fin n))
    { toFun x := ⟨x.1, x.2⟩, invFun g := (g.left, g.right),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

private def deletedPermSuccEquiv {m p : ℕ} :
    deletedPermSubmodule (m + 1) p ≃ (Fin m → ZMod p) where
  toFun v i := v.1 i.succ
  invFun f :=
    ⟨Fin.cons (-∑ i : Fin m, f i) f, by rw [mem_deletedPermSubmodule_iff, Fin.sum_univ_succ]; simp⟩
  left_inv v := by
    ext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    have hsum : v.1 0 + ∑ i : Fin m, v.1 i.succ = 0 := by
      simpa [Fin.sum_univ_succ] using mem_deletedPermSubmodule_iff.mp v.2
    simp [eq_neg_of_add_eq_zero_left hsum]
  right_inv _ := rfl

private lemma card_deletedPermSubmodule' {n p : ℕ} [NeZero p] (hn : 1 ≤ n) :
    Fintype.card (deletedPermSubmodule n p) = p ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Nat.add_sub_cancel, Fintype.card_congr deletedPermSuccEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Cardinality of the semidirect product group `G_{n, p} = V₀ ⋊ S_n` for `1 ≤ n`. -/
theorem card_eberhardSabatiniGroup {n p : ℕ} [NeZero p] (hn : 1 ≤ n) :
    Fintype.card (EberhardSabatiniGroup n p) = p ^ (n - 1) * Nat.factorial n := by
  let e : EberhardSabatiniGroup n p ≃
      Multiplicative (deletedPermSubmodule n p) × Equiv.Perm (Fin n) :=
    { toFun g := (g.left, g.right), invFun x := ⟨x.1, x.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd,
    card_deletedPermSubmodule' hn, Fintype.card_perm, Fintype.card_fin]

/-- For `2 ≤ n` and `p ≠ 0`, `EberhardSabatiniGroup n p` is nontrivial. -/
theorem nontrivial_eberhardSabatiniGroup {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    Nontrivial (EberhardSabatiniGroup n p) := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [card_eberhardSabatiniGroup (by omega : 1 ≤ n)]
  have hp : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (NeZero.pos p)
  have hfact : 2 ≤ Nat.factorial n := hn.trans (Nat.self_le_factorial n)
  nlinarith

/-! ### Standard Difference Vector and Generating Sets -/

/-- The standard difference vector `(1, -1, 0, …, 0)` in `deletedPermSubmodule n p`
(zero when `n < 2`). -/
def stdDiffVec (n p : ℕ) : deletedPermSubmodule n p :=
  ⟨fun i : Fin n ↦
    if 2 ≤ n then
      if (i : ℕ) = 0 then (1 : ZMod p) else if (i : ℕ) = 1 then (-1 : ZMod p) else 0
    else 0,
    by
      by_cases hn : 2 ≤ n
      · have heq :
            (fun i : Fin n ↦
              if 2 ≤ n then
                if (i : ℕ) = 0 then (1 : ZMod p) else if (i : ℕ) = 1 then (-1 : ZMod p) else 0
              else 0) =
              (Equiv.Perm.rootVec (ZMod p) n ⟨0, by omega⟩ ⟨1, by omega⟩ : Fin n → ZMod p) := by
          ext i
          rw [Equiv.Perm.rootVec_coe, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
          simp [hn, Fin.ext_iff]
          split_ifs <;> simp_all
        rw [heq]
        exact (Equiv.Perm.rootVec (ZMod p) n ⟨0, by omega⟩ ⟨1, by omega⟩).2
      · rw [mem_deletedPermSubmodule_iff]; simp [hn]⟩

lemma stdDiffVec_def (n p : ℕ) :
    (stdDiffVec n p : Fin n → ZMod p) = fun i : Fin n ↦
      if 2 ≤ n then
        if (i : ℕ) = 0 then (1 : ZMod p) else if (i : ℕ) = 1 then (-1 : ZMod p) else 0
      else 0 := (rfl)

@[simp, grind =]
lemma stdDiffVec_coe_apply (n p : ℕ) (i : Fin n) :
    (stdDiffVec n p : Fin n → ZMod p) i =
      if 2 ≤ n then
        if (i : ℕ) = 0 then (1 : ZMod p) else if (i : ℕ) = 1 then (-1 : ZMod p) else 0
      else 0 := (rfl)

/-- The standard two-element generating set `{(0 1), finRotate n}` of `Equiv.Perm (Fin n)` for
`2 ≤ n` (empty for `n < 2`). -/
def stdPermGenFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  if h : 2 ≤ n then {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n} else ∅

lemma stdPermGenFinset_def (n : ℕ) :
    stdPermGenFinset n =
      if h : 2 ≤ n then {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n} else ∅ := (rfl)

@[simp, grind =]
lemma mem_stdPermGenFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ stdPermGenFinset n ↔
      ∃ h : 2 ≤ n, σ = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∨ σ = finRotate n := by
  rw [stdPermGenFinset_def]; split_ifs with h <;> simp [h]

/-- `stdPermGenFinset n` has cardinality at most `2`. -/
theorem card_stdPermGenFinset_le_two (n : ℕ) : (stdPermGenFinset n).card ≤ 2 := by
  rw [stdPermGenFinset_def]; split_ifs with h
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

private lemma conj_swap_eq_swap {α : Type*} [DecidableEq α] (r : Equiv.Perm α) (a b : α) :
    r * Equiv.swap a b * r⁻¹ = Equiv.swap (r a) (r b) := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
  by_cases h1 : r.symm x = a
  · simp [r.symm_apply_eq.mp h1]
  · by_cases h2 : r.symm x = b
    · simp [r.symm_apply_eq.mp h2, show r b ≠ r a from fun h ↦ h1 (h2.trans (r.injective h))]
    · have h1' : x ≠ r a := fun h ↦ h1 (r.symm_apply_eq.mpr h)
      have h2' : x ≠ r b := fun h ↦ h2 (r.symm_apply_eq.mpr h)
      simp [h1, h2, h1', h2']

private lemma adj_swap_mem_closure {m : ℕ} {H : Subgroup (Equiv.Perm (Fin (m + 2)))}
    (h01 : Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ H)
    (hrot : finRotate (m + 2) ∈ H) (k : Fin (m + 1)) :
    Equiv.swap (⟨k.1, by omega⟩ : Fin (m + 2)) ⟨k.1 + 1, by omega⟩ ∈ H := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact h01
  | succ k ih =>
    have hconj := mul_mem (mul_mem hrot (ih (by omega))) (inv_mem hrot)
    rwa [conj_swap_eq_swap, finRotate_of_lt (n := m + 1) (by omega),
      finRotate_of_lt (n := m + 1) (by omega)] at hconj

private lemma swap_mem_closure_of_lt {m : ℕ} {H : Subgroup (Equiv.Perm (Fin (m + 2)))}
    (hadj : ∀ k : Fin (m + 1),
      Equiv.swap (⟨k.1, by omega⟩ : Fin (m + 2)) ⟨k.1 + 1, by omega⟩ ∈ H)
    {i j : Fin (m + 2)} (hij : i < j) : Equiv.swap i j ∈ H := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact absurd hij (Fin.not_lt_zero _)
  | succ j ih =>
    have hij_nat : i.1 < j + 1 := hij
    by_cases hstep : i.1 = j
    · exact (Fin.ext hstep : i = ⟨j, by omega⟩) ▸ hadj ⟨j, by omega⟩
    · have hconj :=
        mul_mem (mul_mem (hadj ⟨j, by omega⟩) (ih (by omega) (by rw [Fin.lt_def]; dsimp; omega)))
          (inv_mem (hadj ⟨j, by omega⟩))
      rw [conj_swap_eq_swap] at hconj
      have hs1 : Equiv.swap (⟨j, by omega⟩ : Fin (m + 2)) ⟨j + 1, hj⟩ i = i :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      rwa [hs1, Equiv.swap_apply_left] at hconj

/-- `stdPermGenFinset n` generates `Equiv.Perm (Fin n)` for every `n : ℕ`. -/
theorem closure_stdPermGenFinset_eq_top (n : ℕ) :
    Subgroup.closure (stdPermGenFinset n : Set (Equiv.Perm (Fin n))) = ⊤ := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    let H := Subgroup.closure (stdPermGenFinset (m + 2) : Set (Equiv.Perm (Fin (m + 2))))
    have h01 : Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ H :=
      Subgroup.subset_closure (mem_stdPermGenFinset_iff.mpr ⟨by omega, Or.inl rfl⟩)
    have hrot : finRotate (m + 2) ∈ H :=
      Subgroup.subset_closure (mem_stdPermGenFinset_iff.mpr ⟨by omega, Or.inr rfl⟩)
    have hswap : ∀ a b : Fin (m + 2), Equiv.swap a b ∈ H := fun a b ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact swap_mem_closure_of_lt (adj_swap_mem_closure h01 hrot) hlt
      · rw [Equiv.swap_self]; exact one_mem H
      · rw [Equiv.swap_comm]; exact swap_mem_closure_of_lt (adj_swap_mem_closure h01 hrot) hgt
    rw [eq_top_iff]
    exact fun σ _ ↦ σ.swap_induction_on (one_mem H) fun {σ} a b _ hσ ↦ mul_mem (hswap a b) hσ
  · rw [eq_top_iff]; intro σ _
    have : Subsingleton (Equiv.Perm (Fin n)) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_perm, Fintype.card_fin]
      have hn2 : n < 2 := Nat.not_le.mp hn; interval_cases n <;> simp
    rw [Subsingleton.elim σ 1]; exact one_mem _

/-- The bounded-size generating set `Y = {v_std} ∪ T` of `EberhardSabatiniGroup n p`. -/
def largeDiamGenFinset (n p : ℕ) : Finset (EberhardSabatiniGroup n p) :=
  insert (SemidirectProduct.inl (Multiplicative.ofAdd (stdDiffVec n p)))
    ((stdPermGenFinset n).image SemidirectProduct.inr)

lemma largeDiamGenFinset_def (n p : ℕ) :
    largeDiamGenFinset n p =
      insert (SemidirectProduct.inl (Multiplicative.ofAdd (stdDiffVec n p)))
        ((stdPermGenFinset n).image SemidirectProduct.inr) := (rfl)

@[simp, grind =]
lemma mem_largeDiamGenFinset_iff {n p : ℕ} {g : EberhardSabatiniGroup n p} :
    g ∈ largeDiamGenFinset n p ↔
      g = SemidirectProduct.inl (Multiplicative.ofAdd (stdDiffVec n p)) ∨
        ∃ τ ∈ stdPermGenFinset n, SemidirectProduct.inr τ = g := by
  simp [largeDiamGenFinset_def]

/-- `largeDiamGenFinset n p` has cardinality at most `3`. -/
theorem card_largeDiamGenFinset_le_three (n p : ℕ) :
    (largeDiamGenFinset n p).card ≤ 3 := by
  rw [largeDiamGenFinset_def]
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (card_stdPermGenFinset_le_two n)) 1)

/-- `largeDiamGenFinset n p` is always nonempty. -/
theorem largeDiamGenFinset_nonempty (n p : ℕ) :
    (largeDiamGenFinset n p).Nonempty :=
  Finset.insert_nonempty _ _

private lemma deletedPermMulAction_stdDiffVec_eq_rootVec {n p : ℕ} (hn : 2 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin n),
      deletedPermMulAction n p σ (Multiplicative.ofAdd (stdDiffVec n p)) =
        Multiplicative.ofAdd (Equiv.Perm.rootVec (ZMod p) n i j) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  have hσ₁_i₁_ne : σ₁ i₁ ≠ i := fun heq ↦ h01 <|
    ((Equiv.swap_apply_self i₀ i i₁).symm.trans
      ((congrArg σ₁ heq).trans (Equiv.swap_apply_right i₀ i))).symm
  let σ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ i₁) j * σ₁
  have hσ0 : σ i₀ = i := by
    change Equiv.swap (σ₁ i₁) j (σ₁ i₀) = i
    rw [Equiv.swap_apply_left i₀ i]; exact Equiv.swap_apply_of_ne_of_ne hσ₁_i₁_ne.symm hij
  have hσ1 : σ i₁ = j := Equiv.swap_apply_left (σ₁ i₁) j
  refine ⟨σ, Multiplicative.toAdd.injective (Subtype.ext (funext fun k ↦ ?_))⟩
  rw [toAdd_deletedPermMulAction_coe_apply]
  change (stdDiffVec n p : Fin n → ZMod p) (σ.symm k) =
    (Equiv.Perm.rootVec (ZMod p) n i j : Fin n → ZMod p) k
  rw [Equiv.Perm.rootVec_coe, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [stdDiffVec_coe_apply, hn]
  by_cases hki : k = i
  · subst hki; have : σ.symm k = i₀ := σ.injective (by simpa using hσ0.symm); simp [this, i₀, hij]
  · by_cases hkj : k = j
    · subst hkj; have : σ.symm k = i₁ := σ.injective (by simpa using hσ1.symm)
      simp [this, i₁, hki]
    · have h0 : (σ.symm k : ℕ) ≠ 0 := fun h0 ↦
        hki ((σ.apply_symm_apply k).symm.trans ((congrArg σ (Fin.ext h0)).trans hσ0))
      have h1 : (σ.symm k : ℕ) ≠ 1 := fun h1 ↦
        hkj ((σ.apply_symm_apply k).symm.trans ((congrArg σ (Fin.ext h1)).trans hσ1))
      simp [hki, hkj, h0, h1]

private lemma inl_prod_mem_subgroup {n p : ℕ} {K : Subgroup (EberhardSabatiniGroup n p)}
    {ι : Type*} (s : Finset ι) (f : ι → deletedPermSubmodule n p)
    (hf : ∀ i ∈ s, SemidirectProduct.inl (Multiplicative.ofAdd (f i)) ∈ K) :
    SemidirectProduct.inl (Multiplicative.ofAdd (∑ i ∈ s, f i)) ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one_mem K
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ofAdd_add, map_mul]
    exact mul_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma deletedPermSubmodule_eq_sum_rootVec {n p : ℕ} [NeZero p] (hn : 1 ≤ n)
    (v : deletedPermSubmodule n p) :
    v = ∑ i : Fin n, (v.1 i).val • Equiv.Perm.rootVec (ZMod p) n i ⟨0, by omega⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine Subtype.ext (funext fun k ↦ ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  have hterm (i : Fin n) :
      (((v.1 i).val • Equiv.Perm.rootVec (ZMod p) n i i₀ : deletedPermSubmodule n p) :
          Fin n → ZMod p) k =
        (if k = i then v.1 i else 0) - (if k = i₀ then v.1 i else 0) := by
    change (v.1 i).val • (Equiv.Perm.rootVec (ZMod p) n i i₀ : Fin n → ZMod p) k = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, Equiv.Perm.rootVec_coe, Pi.sub_apply,
      Pi.single_apply, Pi.single_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib]
  simp [mem_deletedPermSubmodule_iff.mp v.2]

/-- For `2 ≤ n` and `p ≠ 0`, `largeDiamGenFinset n p` generates `EberhardSabatiniGroup n p`. -/
theorem closure_largeDiamGenFinset_eq_top {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    Subgroup.closure (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p)) = ⊤ := by
  let K := Subgroup.closure (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))
  have hinr : ∀ σ : Equiv.Perm (Fin n), SemidirectProduct.inr σ ∈ K := by
    have htop : K.comap SemidirectProduct.inr = ⊤ := by
      rw [eq_top_iff, ← closure_stdPermGenFinset_eq_top n, Subgroup.closure_le]
      exact fun τ hτ ↦ Subgroup.subset_closure
        (Finset.mem_coe.mpr (mem_largeDiamGenFinset_iff.mpr (Or.inr ⟨τ, hτ, rfl⟩)))
    exact fun σ ↦ by change σ ∈ K.comap SemidirectProduct.inr; rw [htop]; exact Subgroup.mem_top σ
  have hstd_mem : SemidirectProduct.inl (Multiplicative.ofAdd (stdDiffVec n p)) ∈ K :=
    Subgroup.subset_closure (Finset.mem_coe.mpr (mem_largeDiamGenFinset_iff.mpr (Or.inl rfl)))
  have helem : ∀ i j : Fin n,
      SemidirectProduct.inl (Multiplicative.ofAdd (Equiv.Perm.rootVec (ZMod p) n i j)) ∈ K := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hzero : Equiv.Perm.rootVec (ZMod p) n i i = 0 := by
        ext k; simp [Equiv.Perm.rootVec_coe]
      rw [hzero, ofAdd_zero, map_one]; exact one_mem K
    · obtain ⟨σ, hσ⟩ := deletedPermMulAction_stdDiffVec_eq_rootVec (p := p) hn hij
      have hconj := mul_mem (mul_mem (hinr σ) hstd_mem) (inv_mem (hinr σ))
      have heq :
          SemidirectProduct.inr (φ := deletedPermMulAction n p) σ *
            SemidirectProduct.inl (Multiplicative.ofAdd (stdDiffVec n p)) *
            (SemidirectProduct.inr (φ := deletedPermMulAction n p) σ)⁻¹ =
            SemidirectProduct.inl
              (deletedPermMulAction n p σ (Multiplicative.ofAdd (stdDiffVec n p))) := by
        apply SemidirectProduct.ext
        · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
          simp
        · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      rwa [heq, hσ] at hconj
  have hinl : ∀ v : deletedPermSubmodule n p,
      SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K := fun v ↦ by
    rw [deletedPermSubmodule_eq_sum_rootVec (by omega : 1 ≤ n) v]
    refine inl_prod_mem_subgroup Finset.univ _ fun i _ ↦ ?_
    rw [ofAdd_nsmul, map_pow]; exact pow_mem (helem i ⟨0, by omega⟩) _
  rw [eq_top_iff]; intro g _
  have hfac : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by ext <;> simp
  rw [hfac]; exact mul_mem (hinl (Multiplicative.toAdd g.left)) (hinr g.right)

/-- For `2 ≤ n` and `p ≠ 0`, the Cayley graph `SimpleGraph.mulCayley (largeDiamGenFinset n p)`
is connected. -/
theorem connected_mulCayley_largeDiamGenFinset {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).Connected := by
  let S : Set (EberhardSabatiniGroup n p) := largeDiamGenFinset n p
  refine ⟨fun u v ↦ ?_⟩
  suffices hreach : ∀ x ∈ Subgroup.closure S, ∀ a : EberhardSabatiniGroup n p,
      (SimpleGraph.mulCayley S).Reachable a (a * x) by
    simpa using
      hreach (u⁻¹ * v) ((closure_largeDiamGenFinset_eq_top (p := p) hn) ▸ Subgroup.mem_top _) u
  intro x hx
  refine Subgroup.closure_induction
    (fun s hs a ↦ ?_) (fun a ↦ by simp)
    (fun x y _ _ ihx ihy a ↦ by rw [← mul_assoc]; exact (ihx a).trans (ihy (a * x)))
    (fun x _ ihx a ↦ by
      have h := ihx (a * x⁻¹); rw [inv_mul_cancel_right] at h; exact h.symm) hx
  by_cases has : a = a * s
  · rw [← has]
  · exact ((SimpleGraph.mulCayley_adj S a (a * s)).mpr ⟨has, Or.inl (by simp [hs])⟩).reachable

/-! ### Lee Weight on `ZMod p` and `EberhardSabatiniGroup n p` -/

lemma leeWeight_natCast_half (p : ℕ) [NeZero p] :
    ZMod.leeWeight ((p / 2 : ℕ) : ZMod p) = p / 2 := by
  rw [ZMod.leeWeight_def, ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos p) (by decide))]
  omega

/-! ### One-Step Lee-Norm Lipschitz Bounds -/

private lemma leeWeight_stdDiffVec_apply_le_one (n p : ℕ) [NeZero p] (j : Fin n) :
    ZMod.leeWeight ((stdDiffVec n p : Fin n → ZMod p) j) ≤ 1 := by
  have h1 : ZMod.leeWeight (1 : ZMod p) ≤ 1 := by
    rcases eq_or_ne p 1 with rfl | hp1
    · simp [Subsingleton.elim (1 : ZMod 1) 0]
    · have hp2 : 2 ≤ p := by have := NeZero.pos p; omega
      rw [ZMod.leeWeight_one hp2]
  rw [stdDiffVec_coe_apply]; split_ifs
  · exact h1
  · rwa [ZMod.leeWeight_neg]
  · simp
  · simp

private lemma sum_leeWeight_stdDiffVec_perm_le (n p : ℕ) [NeZero p] (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, ZMod.leeWeight ((stdDiffVec n p : Fin n → ZMod p) (σ.symm i)) ≤ 2 := by
  by_cases hn : 2 ≤ n
  · have hiff0 (i : Fin n) : (σ.symm i : ℕ) = 0 ↔ i = σ ⟨0, by omega⟩ :=
      ⟨fun h ↦ σ.symm_apply_eq.mp (Fin.ext h), fun h ↦ congrArg Fin.val (σ.symm_apply_eq.mpr h)⟩
    have hiff1 (i : Fin n) : (σ.symm i : ℕ) = 1 ↔ i = σ ⟨1, by omega⟩ :=
      ⟨fun h ↦ σ.symm_apply_eq.mp (Fin.ext h), fun h ↦ congrArg Fin.val (σ.symm_apply_eq.mpr h)⟩
    have h1 : ZMod.leeWeight (1 : ZMod p) ≤ 1 := by
      rcases eq_or_ne p 1 with rfl | hp1
      · simp [Subsingleton.elim (1 : ZMod 1) 0]
      · have hp2 : 2 ≤ p := by have := NeZero.pos p; omega
        rw [ZMod.leeWeight_one hp2]
    have hpt (i : Fin n) :
        ZMod.leeWeight ((stdDiffVec n p : Fin n → ZMod p) (σ.symm i)) ≤
          (if i = σ ⟨0, by omega⟩ then 1 else 0) + (if i = σ ⟨1, by omega⟩ then 1 else 0) := by
      simp only [stdDiffVec_coe_apply, hn, ↓reduceIte, hiff0, hiff1]
      split_ifs <;> simp <;> omega
    calc
      ∑ i : Fin n, ZMod.leeWeight ((stdDiffVec n p : Fin n → ZMod p) (σ.symm i))
          ≤ ∑ i : Fin n,
              ((if i = σ ⟨0, by omega⟩ then 1 else 0) +
                (if i = σ ⟨1, by omega⟩ then 1 else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 := by simp [Finset.sum_add_distrib]
  · have hzero : stdDiffVec n p = 0 := by ext i; simp [stdDiffVec_coe_apply, hn]
    simp [hzero]

private lemma leeWeight_add_step_le {p : ℕ} [NeZero p] (x y d : ZMod p)
    (hxy : y = x + d ∨ x = y + d) :
    ZMod.leeWeight y ≤ ZMod.leeWeight x + ZMod.leeWeight d := by
  rcases hxy with rfl | rfl
  · exact ZMod.leeWeight_add_le x d
  · have hsub : y = (y + d) + (-d) := by ring
    conv_lhs => rw [hsub]
    exact (ZMod.leeWeight_add_le _ _).trans (by rw [ZMod.leeWeight_neg])

private lemma coord_eq_or_add_stdDiffVec_of_adj {n p : ℕ} {g h : EberhardSabatiniGroup n p}
    (hadj : (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).Adj g h) :
    (∀ i : Fin n, (Multiplicative.toAdd h.left).1 i = (Multiplicative.toAdd g.left).1 i) ∨
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
        (Multiplicative.toAdd h.left).1 i =
          (Multiplicative.toAdd g.left).1 i + (stdDiffVec n p : Fin n → ZMod p) (σ.symm i) ∨
        (Multiplicative.toAdd g.left).1 i =
          (Multiplicative.toAdd h.left).1 i + (stdDiffVec n p : Fin n → ZMod p) (σ.symm i) := by
  obtain ⟨_, hmem | hmem⟩ := (SimpleGraph.mulCayley_adj _ g h).mp hadj
  · rcases mem_largeDiamGenFinset_iff.mp (Finset.mem_coe.mp hmem) with hgen | ⟨τ, _, hgen⟩
    · refine Or.inr ⟨g.right, fun i ↦ Or.inl ?_⟩
      have hh : h = g * (g⁻¹ * h) := by simp
      rw [hh, hgen, SemidirectProduct.mul_left, toAdd_mul, Submodule.coe_add, Pi.add_apply,
        toAdd_deletedPermMulAction_coe_apply]; rfl
    · refine Or.inl fun i ↦ ?_
      have hh : h = g * (g⁻¹ * h) := by simp
      rw [hh, ← hgen, SemidirectProduct.mul_left]; simp
  · rcases mem_largeDiamGenFinset_iff.mp (Finset.mem_coe.mp hmem) with hgen | ⟨τ, _, hgen⟩
    · refine Or.inr ⟨h.right, fun i ↦ Or.inr ?_⟩
      have hg : g = h * (h⁻¹ * g) := by simp
      rw [hg, hgen, SemidirectProduct.mul_left, toAdd_mul, Submodule.coe_add, Pi.add_apply,
        toAdd_deletedPermMulAction_coe_apply]; rfl
    · refine Or.inl fun i ↦ ?_
      have hg : g = h * (h⁻¹ * g) := by simp
      rw [hg, ← hgen, SemidirectProduct.mul_left]; simp

/-- Each edge in `SimpleGraph.mulCayley (largeDiamGenFinset n p)` changes the Lee weight of
coordinate `0` by at most `1`. -/
theorem leeWeight_coord_zero_le_add_one_of_adj_largeDiamGenFinset {n p : ℕ} [NeZero n] [NeZero p]
    {g h : EberhardSabatiniGroup n p}
    (hadj : (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).Adj g h) :
    ZMod.leeWeight ((Multiplicative.toAdd h.left).1 0) ≤
      ZMod.leeWeight ((Multiplicative.toAdd g.left).1 0) + 1 := by
  rcases coord_eq_or_add_stdDiffVec_of_adj hadj with heq | ⟨σ, hstep⟩
  · rw [heq 0]; omega
  · exact (leeWeight_add_step_le _ _ _ (hstep 0)).trans
      (Nat.add_le_add_left (leeWeight_stdDiffVec_apply_le_one n p _) _)

/-- Each edge in `SimpleGraph.mulCayley (largeDiamGenFinset n p)` increases
`InformationTheory.Coding.leeNorm` of the translation component by at most `2`. -/
theorem leeNorm_left_le_add_two_of_adj_largeDiamGenFinset {n p : ℕ} [NeZero p]
    {g h : EberhardSabatiniGroup n p}
    (hadj : (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).Adj g h) :
    InformationTheory.Coding.leeNorm (Multiplicative.toAdd h.left).1 ≤
      InformationTheory.Coding.leeNorm (Multiplicative.toAdd g.left).1 + 2 := by
  rw [InformationTheory.Coding.leeNorm_def, InformationTheory.Coding.leeNorm_def]
  rcases coord_eq_or_add_stdDiffVec_of_adj hadj with heq | ⟨σ, hstep⟩
  · simp_rw [heq]; omega
  · have hsum :
        ∑ i : Fin n, ZMod.leeWeight ((Multiplicative.toAdd h.left).1 i) ≤
          (∑ i : Fin n, ZMod.leeWeight ((Multiplicative.toAdd g.left).1 i)) +
            ∑ i : Fin n, ZMod.leeWeight ((stdDiffVec n p : Fin n → ZMod p) (σ.symm i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ leeWeight_add_step_le _ _ _ (hstep i)
    exact hsum.trans (Nat.add_le_add_left (sum_leeWeight_stdDiffVec_perm_le n p σ) _)

/-! ### Sharp Lee-Metric Diameter Lower Bounds -/

private lemma leeWeight_coord_zero_le_walk_length {n p : ℕ} [NeZero n] [NeZero p]
    {g h : EberhardSabatiniGroup n p}
    (w : (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).Walk g h) :
    ZMod.leeWeight ((Multiplicative.toAdd h.left).1 0) ≤
      ZMod.leeWeight ((Multiplicative.toAdd g.left).1 0) + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep := leeWeight_coord_zero_le_add_one_of_adj_largeDiamGenFinset hadj
    rw [SimpleGraph.Walk.length_cons]; omega

private lemma leeNorm_left_le_two_mul_walk_length {n p : ℕ} [NeZero p]
    {g h : EberhardSabatiniGroup n p}
    (w : (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).Walk g h) :
    InformationTheory.Coding.leeNorm (Multiplicative.toAdd h.left).1 ≤
      InformationTheory.Coding.leeNorm (Multiplicative.toAdd g.left).1 + 2 * w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep := leeNorm_left_le_add_two_of_adj_largeDiamGenFinset hadj
    rw [SimpleGraph.Walk.length_cons]; omega

private lemma sum_range_const_of_forall {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) (c : M)
    (hf : ∀ x < k, f x = c) : ∑ x ∈ Finset.range k, f x = k • c := by
  have hc : ∑ x ∈ Finset.range k, f x = ∑ _x ∈ Finset.range k, c :=
    Finset.sum_congr rfl fun x hx ↦ hf x (Finset.mem_range.mp hx)
  rw [hc, Finset.sum_const, Finset.card_range]

private lemma sum_fin_split_half {M : Type*} [AddCommMonoid M] (n : ℕ) (a b c : M) :
    (∑ i : Fin n, if (i : ℕ) < n / 2 then a else if (i : ℕ) < 2 * (n / 2) then b else c) =
      (n / 2) • a + (n / 2) • b + (n - 2 * (n / 2)) • c := by
  let k : ℕ := n / 2; let r : ℕ := n - 2 * k
  change (∑ i : Fin n, if (i : ℕ) < k then a else if (i : ℕ) < 2 * k then b else c) =
    k • a + k • b + r • c
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ if x < k then a else if x < 2 * k then b else c) n]
  have hn : n = k + k + r := by omega
  conv_lhs => rw [hn, Finset.sum_range_add, Finset.sum_range_add]
  rw [sum_range_const_of_forall k _ a
      (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)),
    sum_range_const_of_forall k _ b (fun x hx ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (by omega))]),
    sum_range_const_of_forall r _ c (fun x _ ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))])]

private def altHalfVec (n p : ℕ) : deletedPermSubmodule n p :=
  ⟨fun i : Fin n ↦
    if (i : ℕ) < n / 2 then ((p / 2 : ℕ) : ZMod p)
    else if (i : ℕ) < 2 * (n / 2) then -((p / 2 : ℕ) : ZMod p)
    else 0,
    by
      rw [mem_deletedPermSubmodule_iff, sum_fin_split_half, ← smul_add, add_neg_cancel, smul_zero,
        zero_add, smul_zero]⟩

private lemma leeNorm_inl_altHalfVec (n p : ℕ) [NeZero p] :
    InformationTheory.Coding.leeNorm
      (Multiplicative.toAdd
        (SemidirectProduct.inl (Multiplicative.ofAdd (altHalfVec n p)) :
          EberhardSabatiniGroup n p).left).1 =
      2 * ((n / 2) * (p / 2)) := by
  rw [InformationTheory.Coding.leeNorm_def]
  change ∑ i : Fin n, ZMod.leeWeight ((altHalfVec n p).1 i) = 2 * ((n / 2) * (p / 2))
  simp_rw [altHalfVec, apply_ite ZMod.leeWeight, ZMod.leeWeight_neg, leeWeight_natCast_half,
    ZMod.leeWeight_zero]
  rw [sum_fin_split_half]; simp only [smul_eq_mul, mul_zero, add_zero]; ring

/-- Existence of a group element at distance at least `⌊p / 2⌋` from the identity in
`SimpleGraph.mulCayley (largeDiamGenFinset n p)`. -/
theorem half_prime_le_exists_dist_largeDiamGenFinset {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    ∃ g : EberhardSabatiniGroup n p,
      p / 2 ≤
        (SimpleGraph.mulCayley
          (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1 g := by
  have _ : NeZero n := ⟨by omega⟩
  let g : EberhardSabatiniGroup n p :=
    SemidirectProduct.inl (Multiplicative.ofAdd (altHalfVec n p))
  refine ⟨g, ?_⟩
  obtain ⟨w, hw⟩ :=
    (connected_mulCayley_largeDiamGenFinset (p := p) hn 1 g).exists_walk_length_eq_dist
  have hwalk := leeWeight_coord_zero_le_walk_length w
  have hzero :
      ZMod.leeWeight ((Multiplicative.toAdd (1 : EberhardSabatiniGroup n p).left).1 0) = 0 := by
    simp
  have htarget : ZMod.leeWeight ((Multiplicative.toAdd g.left).1 0) = p / 2 := by
    have hlt : (0 : ℕ) < n / 2 := by omega
    simp [g, altHalfVec, hlt, leeWeight_natCast_half]
  omega

/-- Existence of a group element at distance at least `⌊n / 2⌋ ⌊p / 2⌋` from the identity in
`SimpleGraph.mulCayley (largeDiamGenFinset n p)`. -/
theorem lee_prod_le_exists_dist_largeDiamGenFinset {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    ∃ g : EberhardSabatiniGroup n p,
      (n / 2) * (p / 2) ≤
        (SimpleGraph.mulCayley
          (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1 g := by
  let g : EberhardSabatiniGroup n p :=
    SemidirectProduct.inl (Multiplicative.ofAdd (altHalfVec n p))
  refine ⟨g, ?_⟩
  obtain ⟨w, hw⟩ :=
    (connected_mulCayley_largeDiamGenFinset (p := p) hn 1 g).exists_walk_length_eq_dist
  have hwalk := leeNorm_left_le_two_mul_walk_length w
  have hzero :
      InformationTheory.Coding.leeNorm
        (Multiplicative.toAdd (1 : EberhardSabatiniGroup n p).left).1 = 0 := by
    simp
  rw [hzero, leeNorm_inl_altHalfVec, hw] at hwalk
  omega

private lemma mulCayley_dist_one_le_diam {n p : ℕ} [NeZero p] (g : EberhardSabatiniGroup n p) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1 g ≤
      (cayleyMultigraph (EberhardSabatiniGroup n p)
        (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).diam := by
  let e : EberhardSabatiniGroup n p := 1
  exact (Group.cayleyMultigraph_dist_eq_mulCayley_dist _ _ e g).symm.trans_le
    (TauCeti.SerreGraph.dist_le_diam
      (Group.cayleyMultigraph (EberhardSabatiniGroup n p)
        (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))) e g)

/-- The Cayley multigraph `Cay(G_{n, p}, Y)` has diameter at least `⌊p / 2⌋` for `2 ≤ n`. -/
theorem half_prime_le_diam_largeDiamGenFinset {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    p / 2 ≤
      (cayleyMultigraph (EberhardSabatiniGroup n p)
        (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).diam := by
  obtain ⟨g, hg⟩ := half_prime_le_exists_dist_largeDiamGenFinset (p := p) hn
  exact hg.trans (mulCayley_dist_one_le_diam g)

/-- The Cayley multigraph `Cay(G_{n, p}, Y)` has sharp Lee-metric diameter at least
`⌊n / 2⌋ ⌊p / 2⌋` for `2 ≤ n`. -/
theorem lee_prod_le_diam_largeDiamGenFinset {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    (n / 2) * (p / 2) ≤
      (cayleyMultigraph (EberhardSabatiniGroup n p)
        (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).diam := by
  obtain ⟨g, hg⟩ := lee_prod_le_exists_dist_largeDiamGenFinset (p := p) hn
  exact hg.trans (mulCayley_dist_one_le_diam g)

end

end Papers.arxiv_2602_13582
