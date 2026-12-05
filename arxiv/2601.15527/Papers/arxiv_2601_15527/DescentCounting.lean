module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Palindromicity
   of multivariate Eulerian polynomials", arXiv:2601.15527, https://arxiv.org/abs/2601.15527.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_15527/README.md.
-/

public import Papers.arxiv_2601_15527.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# One-Line Cuts, Exact-Descent Counting, and Riordan's Excedance Bijection

This module formalizes Section 4's one-line cuts and set liftings, Section 5's subset and exact
descent-top counting formulas, and Section 8's Riordan bijection and excedance presentation in
Alejandro González Nevado, *Palindromicity of multivariate Eulerian polynomials*
(`arXiv:2601.15527v1`, `main.tex`).

## Main declarations

- `cutPrefix`, `cutSuffix`, `toWord_eq_cutPrefix_append_cutSuffix`, `liftPermConcat`,
  `liftPermSet`, `liftPermConcat_castAdd_lt_natAdd`, `liftFixLast`: one-line cuts and liftings.
- `insertZeroAtPos`, `insertZeroAtPosEquiv`, `descentTopSet_insertZeroAtPos_zero`,
  `descentTopSet_insertZeroAtPos_succ`: minimum-element insertion equivalence and top transitions.
- `card_subsetDescentSet`, `card_exactDescentSet_eq_sum`, `card_exactDescentSet_pred`,
  `card_exactDescentSet_eq_of_subset`: $|X(\mathfrak{S}_m)| = \alpha(X)\hat{!}$, exact descent-top
  alternating sum, and level-invariance.
- `riordanEquiv`, `descentTopSet_riordanEquiv`, `exactExcedanceEquivExactDescent`,
  `multivariateEulerianPoly_eq_sum_excedanceTopSet`: Riordan's bijection and excedance polynomial.

## Source correspondence

- `main.tex:267-275`: `cutPrefix`, `cutSuffix`, `toWord_eq_cutPrefix_append_cutSuffix`,
  `liftPermConcat`, `liftPermSet`, `liftPermConcat_castAdd_lt_natAdd`, `liftFixLast`.
- `main.tex:304-316`, `\label{coroR}`, `\label{coroR2}`, `main.tex:334`: `card_subsetDescentSet`,
  `card_exactDescentSet_eq_sum`, `card_exactDescentSet_pred`, `card_exactDescentSet_eq_of_subset`.
- `main.tex:382-390`, `\label{Riordanremark}`: `riordanEquiv`, `descentTopSet_riordanEquiv`,
  `exactExcedanceEquivExactDescent`, `multivariateEulerianPoly_eq_sum_excedanceTopSet`.
-/

public section

namespace Papers.arxiv_2601_15527

open Equiv MvPolynomial

/-! ### Section 4: Cuts, splitters, and set lifting in one-line notation -/

/-- Prefix $(\sigma_1 \cdots \sigma_{k-1})$ cut from `σ.toWord` before $\sigma^{-1}(v)$. -/
def cutPrefix {n : ℕ} (σ : Perm (Fin n)) (v : Fin n) : List (Fin n) :=
  σ.toWord.take (σ⁻¹ v).val

theorem cutPrefix_def {n : ℕ} (σ : Perm (Fin n)) (v : Fin n) :
    cutPrefix σ v = σ.toWord.take (σ⁻¹ v).val := by rfl

/-- Suffix $(\sigma_{k+1} \cdots \sigma_n)$ cut from `σ.toWord` after $\sigma^{-1}(v)$. -/
def cutSuffix {n : ℕ} (σ : Perm (Fin n)) (v : Fin n) : List (Fin n) :=
  σ.toWord.drop ((σ⁻¹ v).val + 1)

theorem cutSuffix_def {n : ℕ} (σ : Perm (Fin n)) (v : Fin n) :
    cutSuffix σ v = σ.toWord.drop ((σ⁻¹ v).val + 1) := by rfl

/-- Cutting `σ.toWord` through any element `v : Fin n` decomposes the one-line notation as
`cutPrefix σ v ++ [v] ++ cutSuffix σ v`. -/
theorem toWord_eq_cutPrefix_append_cutSuffix {n : ℕ} (σ : Perm (Fin n)) (v : Fin n) :
    σ.toWord = cutPrefix σ v ++ [v] ++ cutSuffix σ v := by
  have hk : (σ⁻¹ v).val < σ.toWord.length := by rw [σ.length_toWord]; exact (σ⁻¹ v).isLt
  have hval : σ.toWord[(σ⁻¹ v).val] = v := by rw [Perm.getElem_toWord]; simp
  calc σ.toWord
    _ = σ.toWord.take (σ⁻¹ v).val ++ σ.toWord.drop (σ⁻¹ v).val :=
      (List.take_append_drop (σ⁻¹ v).val σ.toWord).symm
    _ = cutPrefix σ v ++ (v :: cutSuffix σ v) := by
      rw [cutPrefix_def, cutSuffix_def, List.drop_eq_getElem_cons hk, hval]
    _ = cutPrefix σ v ++ [v] ++ cutSuffix σ v := by rw [List.append_assoc]; rfl

/-- Concatenation $(\sigma_1 \cdots \sigma_n \tau_1 \cdots \tau_m) \in \mathfrak{S}_{n+m}$ of
$\sigma \in \mathfrak{S}_n$ with a lifted word $\tau \in \mathfrak{S}_m$ on
$\{n, \dots, n + m - 1\}$. -/
def liftPermConcat {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) : Perm (Fin (n + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

theorem liftPermConcat_def {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) :
    liftPermConcat σ τ =
      finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv) := by rfl

@[simp] theorem liftPermConcat_castAdd {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) (i : Fin n) :
    liftPermConcat σ τ (Fin.castAdd m i) = Fin.castAdd m (σ i) := by simp [liftPermConcat_def]

@[simp] theorem liftPermConcat_natAdd {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) (j : Fin m) :
    liftPermConcat σ τ (Fin.natAdd n j) = Fin.natAdd n (τ j) := by simp [liftPermConcat_def]

theorem liftPermConcat_injective_left {n m : ℕ} (τ : Perm (Fin m)) :
    Function.Injective (fun σ : Perm (Fin n) ↦ liftPermConcat σ τ) := by
  intro σ₁ σ₂ h; refine Equiv.ext fun i ↦ ?_
  have hi := congr_arg (fun π : Perm (Fin (n + m)) ↦ π (Fin.castAdd m i)) h
  simpa only [liftPermConcat_castAdd, Fin.castAdd_inj] using hi

/-- The `<` splitter holds unconditionally when lifting $\sigma \in \mathfrak{S}_n$ before a
shifted word $\tau$ on $[n + 1, n + m]$. -/
theorem liftPermConcat_castAdd_lt_natAdd {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m))
    (i : Fin n) (j : Fin m) :
    liftPermConcat σ τ (Fin.castAdd m i) < liftPermConcat σ τ (Fin.natAdd n j) := by
  rw [liftPermConcat_castAdd, liftPermConcat_natAdd, Fin.lt_def]
  exact Nat.lt_of_lt_of_le (σ i).isLt (Nat.le_add_right n (τ j).val)

/-- Set lifting $(A < (\tau_1 \cdots \tau_m)) \subseteq \mathfrak{S}_{n+m}$ of
$A \subseteq \mathfrak{S}_n$ by a formal word $\tau \in \mathfrak{S}_m$ on $[n + 1, n + m]$. -/
def liftPermSet {n m : ℕ} (A : Finset (Perm (Fin n))) (τ : Perm (Fin m)) :
    Finset (Perm (Fin (n + m))) :=
  A.image fun σ ↦ liftPermConcat σ τ

theorem liftPermSet_def {n m : ℕ} (A : Finset (Perm (Fin n))) (τ : Perm (Fin m)) :
    liftPermSet A τ = A.image fun σ ↦ liftPermConcat σ τ := by rfl

@[simp] theorem mem_liftPermSet_iff {n m : ℕ} (A : Finset (Perm (Fin n))) (τ : Perm (Fin m))
    (π : Perm (Fin (n + m))) :
    π ∈ liftPermSet A τ ↔ ∃ σ ∈ A, liftPermConcat σ τ = π := Finset.mem_image

@[simp] theorem card_liftPermSet {n m : ℕ} (A : Finset (Perm (Fin n))) (τ : Perm (Fin m)) :
    (liftPermSet A τ).card = A.card :=
  Finset.card_image_of_injective A (liftPermConcat_injective_left τ)

/-- Canonical lifting $\sigma \mapsto (\sigma < n + 1)$ of $\sigma \in \mathfrak{S}_n$ into
$\mathfrak{S}_{n+1}$ fixing `Fin.last n`. -/
def liftFixLast {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  liftPermConcat σ 1

theorem liftFixLast_def {n : ℕ} (σ : Perm (Fin n)) : liftFixLast σ = liftPermConcat σ 1 := by rfl

@[simp] theorem liftFixLast_castSucc {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    liftFixLast σ i.castSucc = (σ i).castSucc := liftPermConcat_castAdd σ 1 i

@[simp] theorem liftFixLast_last {n : ℕ} (σ : Perm (Fin n)) :
    liftFixLast σ (Fin.last n) = Fin.last n := by
  have h : (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) := by ext; simp
  rw [h, liftFixLast_def, liftPermConcat_natAdd, Perm.one_apply]

private lemma mem_descentTopSet_succ_iff {m : ℕ} (τ : Perm (Fin (m + 1))) (v : Fin (m + 1)) :
    v ∈ τ.descentTopSet ↔ ∃ j : Fin m, τ j.succ < τ j.castSucc ∧ τ j.castSucc = v := by
  simp [Perm.descentTopSet_def, Perm.descentSet_succ_eq_map]

/-- Lifting $\sigma \in \mathfrak{S}_n$ by fixing `Fin.last n` preserves `descentTopSet` along
`Fin.castSuccEmb`. -/
@[simp] theorem descentTopSet_liftFixLast {n : ℕ} (σ : Perm (Fin n)) :
    (liftFixLast σ).descentTopSet = σ.descentTopSet.map Fin.castSuccEmb := by
  rcases n with _ | m
  · simp
  · ext v; rw [mem_descentTopSet_succ_iff]; constructor
    · rintro ⟨j, hlt, rfl⟩; revert hlt
      refine Fin.lastCases ?_ (fun k hlt ↦ ?_) j
      · rw [Fin.succ_last, liftFixLast_last]
        exact fun hlt ↦ absurd hlt (not_lt_of_ge (Fin.le_last _))
      · rw [← Fin.castSucc_succ, liftFixLast_castSucc, liftFixLast_castSucc,
          Fin.castSucc_lt_castSucc_iff] at hlt
        rw [liftFixLast_castSucc]
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        exact (mem_descentTopSet_succ_iff σ (σ k.castSucc)).mpr ⟨k, hlt, rfl⟩
    · simp only [Finset.mem_map, Fin.coe_castSuccEmb]; rintro ⟨u, hu, rfl⟩
      obtain ⟨k, hlt, rfl⟩ := (mem_descentTopSet_succ_iff σ u).mp hu
      refine ⟨k.castSucc, ?_, liftFixLast_castSucc σ k.castSucc⟩
      rwa [← Fin.castSucc_succ, liftFixLast_castSucc, liftFixLast_castSucc,
        Fin.castSucc_lt_castSucc_iff]

/-- Lifting $\sigma \in \mathfrak{S}_n$ by fixing `Fin.last n` leaves $\mathcal{DT}(\sigma)$
unchanged. -/
@[simp] theorem descentTopNatSet_liftFixLast {n : ℕ} (σ : Perm (Fin n)) :
    descentTopNatSet (liftFixLast σ) = descentTopNatSet σ := by
  ext x; simp [descentTopNatSet_def]

/-! ### Minimum-element insertion bijection and descent-top transitions -/

/-- Insert the minimum element `0 : Fin (n + 1)` at position `pos : Fin (n + 1)` into a
permutation `e : Perm (Fin n)` shifted up by `Fin.succ`. -/
noncomputable def insertZeroAtPos {n : ℕ} (pos : Fin (n + 1)) (e : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (pos.insertNth (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ e)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ ?_, rfl⟩
    induction i using Fin.succAboveCases pos with
    | x =>
      induction j using Fin.succAboveCases pos with
      | x => rfl
      | p j => simp at h; exact absurd h.symm (Fin.succ_ne_zero (e j))
    | p i =>
      induction j using Fin.succAboveCases pos with
      | x => simp at h
      | p j =>
        simp only [Fin.insertNth_apply_succAbove, Function.comp_apply, Fin.succ_inj,
          EmbeddingLike.apply_eq_iff_eq] at h
        exact congr_arg pos.succAbove h

theorem insertZeroAtPos_apply {n : ℕ} (pos : Fin (n + 1)) (e : Perm (Fin n)) (i : Fin (n + 1)) :
    insertZeroAtPos pos e i =
      pos.insertNth (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ e) i := by rfl

@[simp] theorem insertZeroAtPos_apply_same {n : ℕ} (pos : Fin (n + 1)) (e : Perm (Fin n)) :
    insertZeroAtPos pos e pos = 0 := by simp [insertZeroAtPos_apply]

@[simp] theorem insertZeroAtPos_apply_succAbove {n : ℕ} (pos : Fin (n + 1)) (e : Perm (Fin n))
    (j : Fin n) :
    insertZeroAtPos pos e (pos.succAbove j) = (e j).succ := by simp [insertZeroAtPos_apply]

/-- Minimum-element insertion equivalence `Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))`. -/
noncomputable def insertZeroAtPosEquiv (n : ℕ) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Function.uncurry insertZeroAtPos) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨p, e⟩ ⟨p', e'⟩ h ↦ ?_, ?_⟩
    · have hp : p = p' := by
        have h1 := congr($h p)
        simp only [Function.uncurry_apply_pair, insertZeroAtPos_apply_same] at h1
        by_contra hne
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        rw [← hj, insertZeroAtPos_apply_succAbove] at h1
        exact Fin.succ_ne_zero (e' j) h1.symm
      subst hp
      refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
      simpa only [Function.uncurry_apply_pair, insertZeroAtPos_apply_succAbove,
        Fin.succ_inj] using congr($h (p.succAbove j))
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ n]

@[simp] theorem insertZeroAtPosEquiv_apply {n : ℕ} (p : Fin (n + 1) × Perm (Fin n)) :
    insertZeroAtPosEquiv n p = insertZeroAtPos p.1 p.2 := by rfl

/-- Inserting `0` at the front (`pos = 0`) shifts all descent tops of `e` by `Fin.succEmb n`. -/
@[simp] theorem descentTopSet_insertZeroAtPos_zero {n : ℕ} (e : Perm (Fin n)) :
    (insertZeroAtPos 0 e).descentTopSet = e.descentTopSet.map (Fin.succEmb n) := by
  rcases n with _ | m
  · simp
  · ext v; rw [mem_descentTopSet_succ_iff]; constructor
    · rintro ⟨j, hlt, rfl⟩; revert hlt
      refine Fin.cases ?_ (fun i hlt ↦ ?_) j
      · intro hlt
        rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, insertZeroAtPos_apply_same] at hlt
        exact absurd hlt (Fin.not_lt_zero _)
      · have h1 : insertZeroAtPos 0 e i.succ.castSucc = (e i.castSucc).succ := by
          rw [← Fin.succ_castSucc]; exact insertZeroAtPos_apply_succAbove 0 e i.castSucc
        have h2 : insertZeroAtPos 0 e i.succ.succ = (e i.succ).succ :=
          insertZeroAtPos_apply_succAbove 0 e i.succ
        rw [h1, h2, Fin.succ_lt_succ_iff] at hlt
        rw [h1]; simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_inj, exists_eq_right]
        exact (mem_descentTopSet_succ_iff e (e i.castSucc)).mpr ⟨i, hlt, rfl⟩
    · simp only [Finset.mem_map, Fin.coe_succEmb]; rintro ⟨u, hu, rfl⟩
      obtain ⟨i, hlt, rfl⟩ := (mem_descentTopSet_succ_iff e u).mp hu
      have h1 : insertZeroAtPos 0 e i.succ.castSucc = (e i.castSucc).succ := by
        rw [← Fin.succ_castSucc]; exact insertZeroAtPos_apply_succAbove 0 e i.castSucc
      have h2 : insertZeroAtPos 0 e i.succ.succ = (e i.succ).succ :=
        insertZeroAtPos_apply_succAbove 0 e i.succ
      exact ⟨i.succ, by rw [h1, h2, Fin.succ_lt_succ_iff]; exact hlt, h1⟩

private lemma insertZeroAtPos_succ_castSucc_of_le {n : ℕ} (k j : Fin n) (e : Perm (Fin n))
    (h : j ≤ k) : insertZeroAtPos k.succ e j.castSucc = (e j).succ := by
  rw [← Fin.succAbove_of_castSucc_lt k.succ j (Nat.lt_succ_of_le h),
    insertZeroAtPos_apply_succAbove]

private lemma insertZeroAtPos_succ_succ_of_lt {n : ℕ} (k j : Fin n) (e : Perm (Fin n))
    (h : k < j) : insertZeroAtPos k.succ e j.succ = (e j).succ := by
  rw [← Fin.succAbove_of_le_castSucc k.succ j (Nat.succ_le_of_lt h),
    insertZeroAtPos_apply_succAbove]

/-- Inserting `0` at position `k.succ` unconditionally adds `(e k).succ` to the shifted
descent-top set of `e`. -/
@[simp] theorem descentTopSet_insertZeroAtPos_succ {n : ℕ} (k : Fin n) (e : Perm (Fin n)) :
    (insertZeroAtPos k.succ e).descentTopSet =
      insert (e k).succ (e.descentTopSet.map (Fin.succEmb n)) := by
  ext v; rw [mem_descentTopSet_succ_iff]; constructor
  · rintro ⟨j, hlt, rfl⟩
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hj1 : j.val + 1 < n := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjk) k.isLt
      have h1 := insertZeroAtPos_succ_castSucc_of_le k j e (le_of_lt hjk)
      have h2 : insertZeroAtPos k.succ e j.succ = (e ⟨j.val + 1, hj1⟩).succ :=
        insertZeroAtPos_succ_castSucc_of_le k ⟨j.val + 1, hj1⟩ e (Nat.succ_le_of_lt hjk)
      rw [h1, h2, Fin.succ_lt_succ_iff] at hlt
      rw [h1, Finset.mem_insert]; refine Or.inr ?_
      simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_inj, exists_eq_right]
      exact Perm.mem_descentTopSet_iff e (e j) |>.mpr ⟨j, hj1, rfl, hlt⟩
    · rw [insertZeroAtPos_succ_castSucc_of_le j j e le_rfl]; exact Finset.mem_insert_self _ _
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with heq | hgt
      · rw [show j.castSucc = k.succ from Fin.ext heq.symm, insertZeroAtPos_apply_same] at hlt
        exact absurd hlt (Fin.not_lt_zero _)
      · let jPrev : Fin n := ⟨j.val - 1, by omega⟩
        have hprevLt : k < jPrev := by rw [Fin.lt_def]; dsimp [jPrev]; omega
        have hprevSucc : jPrev.succ = j.castSucc := by ext; dsimp [jPrev]; omega
        have h1 : insertZeroAtPos k.succ e j.castSucc = (e jPrev).succ := by
          rw [← hprevSucc]; exact insertZeroAtPos_succ_succ_of_lt k jPrev e hprevLt
        have h2 := insertZeroAtPos_succ_succ_of_lt k j e hkj
        rw [h1, h2, Fin.succ_lt_succ_iff] at hlt
        rw [h1, Finset.mem_insert]; refine Or.inr ?_
        simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_inj, exists_eq_right]
        have hjPrev1 : jPrev.val + 1 < n := by dsimp [jPrev]; omega
        have hjEq : (⟨jPrev.val + 1, hjPrev1⟩ : Fin n) = j := by ext; dsimp [jPrev]; omega
        exact Perm.mem_descentTopSet_iff e (e jPrev) |>.mpr ⟨jPrev, hjPrev1, rfl, hjEq ▸ hlt⟩
  · simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb]; rintro (rfl | ⟨u, hu, rfl⟩)
    · have h1 := insertZeroAtPos_succ_castSucc_of_le k k e le_rfl
      exact ⟨k, by rw [insertZeroAtPos_apply_same, h1]; exact Fin.succ_pos (e k), h1⟩
    · obtain ⟨i, hi, rfl, hlt⟩ := (Perm.mem_descentTopSet_iff e u).mp hu
      rcases lt_trichotomy i k with hik | rfl | hki
      · have h1 := insertZeroAtPos_succ_castSucc_of_le k i e (le_of_lt hik)
        have h2 : insertZeroAtPos k.succ e i.succ = (e ⟨i.val + 1, hi⟩).succ :=
          insertZeroAtPos_succ_castSucc_of_le k ⟨i.val + 1, hi⟩ e (Nat.succ_le_of_lt hik)
        exact ⟨i, by rw [h2, h1, Fin.succ_lt_succ_iff]; exact hlt, h1⟩
      · have h1 := insertZeroAtPos_succ_castSucc_of_le i i e le_rfl
        exact ⟨i, by rw [insertZeroAtPos_apply_same, h1]; exact Fin.succ_pos (e i), h1⟩
      · let j : Fin n := ⟨i.val + 1, hi⟩
        have hkj : k < j := Nat.lt_trans hki (Nat.lt_succ_self i.val)
        have h1 : insertZeroAtPos k.succ e j.castSucc = (e i).succ :=
          insertZeroAtPos_succ_succ_of_lt k i e hki
        exact ⟨j, by
          rw [insertZeroAtPos_succ_succ_of_lt k j e hkj, h1, Fin.succ_lt_succ_iff]; exact hlt, h1⟩

/-! ### Section 5: Subset descent counting ($|X(\mathfrak{S}_n)| = \alpha(X)\hat{!}$) -/

private def predShiftSet (X : Finset ℕ) : Finset ℕ := (X.erase 1).image fun x ↦ x - 1

private lemma predShiftSet_subset_Icc {m : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 (m + 1)) :
    predShiftSet X ⊆ Finset.Icc 1 m := fun y hy ↦ by
  simp only [predShiftSet, Finset.mem_image, Finset.mem_erase] at hy
  obtain ⟨x, ⟨hne, hx⟩, rfl⟩ := hy
  have hxIcc := Finset.mem_Icc.mp (hX hx)
  rw [Finset.mem_Icc]; omega

private lemma mem_predShiftSet_iff {m : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 (m + 1)) {y : ℕ}
    (hy : 1 ≤ y) : y ∈ predShiftSet X ↔ y + 1 ∈ X := by
  simp only [predShiftSet, Finset.mem_image, Finset.mem_erase]
  refine ⟨fun ⟨x, ⟨_, hx⟩, hxy⟩ ↦ ?_, fun hy1 ↦ ⟨y + 1, ⟨by omega, hy1⟩, by omega⟩⟩
  have hxIcc := Finset.mem_Icc.mp (hX hx)
  rwa [show y + 1 = x by omega]

private lemma card_predShiftSet {m : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 (m + 1)) :
    (predShiftSet X).card = (X.erase 1).card :=
  Finset.card_image_of_injOn fun a ha b hb hab ↦ by
    have ha1 := (Finset.mem_Icc.mp (hX (Finset.mem_of_mem_erase ha))).1
    have hb1 := (Finset.mem_Icc.mp (hX (Finset.mem_of_mem_erase hb))).1
    omega

private lemma descentTopNatSet_insertZeroAtPos_zero {m : ℕ} (e : Perm (Fin m)) :
    descentTopNatSet (insertZeroAtPos 0 e) = (descentTopNatSet e).image (· + 1) := by
  ext x; simp only [descentTopNatSet_def, descentTopSet_insertZeroAtPos_zero, Finset.mem_map,
    Fin.coe_succEmb, shiftOneEmb_apply, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j.val + 1, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j.succ, ⟨j, hj, rfl⟩, rfl⟩

private lemma descentTopNatSet_insertZeroAtPos_succ {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    descentTopNatSet (insertZeroAtPos k.succ e) =
      insert ((e k).val + 2) ((descentTopNatSet e).image (· + 1)) := by
  ext x; simp only [descentTopNatSet_def, descentTopSet_insertZeroAtPos_succ, Finset.mem_map,
    Finset.mem_insert, Fin.coe_succEmb, shiftOneEmb_apply, Finset.mem_image]
  constructor
  · rintro ⟨_, rfl | ⟨j, hj, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j.val + 1, ⟨j, hj, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨(e k).succ, Or.inl rfl, rfl⟩
    · exact ⟨j.succ, Or.inr ⟨j, hj, rfl⟩, rfl⟩

private lemma mem_subsetDescentSet_insertZeroAtPos_zero_iff {m : ℕ} {X : Finset ℕ}
    (hX : X ⊆ Finset.Icc 1 (m + 1)) (e : Perm (Fin m)) :
    insertZeroAtPos 0 e ∈ subsetDescentSet (m + 1) X ↔
      e ∈ subsetDescentSet m (predShiftSet X) := by
  simp only [mem_subsetDescentSet_iff, descentTopNatSet_insertZeroAtPos_zero]
  refine ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · have hy2 := Finset.mem_Icc.mp (descentTopNatSet_subset_Icc e hy)
    exact (mem_predShiftSet_iff hX (by omega)).mpr (h (Finset.mem_image_of_mem _ hy))
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hy2 := Finset.mem_Icc.mp (descentTopNatSet_subset_Icc e hy)
    exact (mem_predShiftSet_iff hX (by omega)).mp (h hy)

private lemma mem_subsetDescentSet_insertZeroAtPos_succ_iff {m : ℕ} {X : Finset ℕ}
    (hX : X ⊆ Finset.Icc 1 (m + 1)) (k : Fin m) (e : Perm (Fin m)) :
    insertZeroAtPos k.succ e ∈ subsetDescentSet (m + 1) X ↔
      (e k).val + 1 ∈ predShiftSet X ∧ e ∈ subsetDescentSet m (predShiftSet X) := by
  rw [mem_subsetDescentSet_iff, descentTopNatSet_insertZeroAtPos_succ, Finset.insert_subset_iff,
    ← mem_predShiftSet_iff hX (Nat.succ_pos (e k).val), ← descentTopNatSet_insertZeroAtPos_zero,
    ← mem_subsetDescentSet_iff, mem_subsetDescentSet_insertZeroAtPos_zero_iff hX]

private lemma card_filter_shiftOneEmb_mem {m : ℕ} {Y : Finset ℕ} (hY : Y ⊆ Finset.Icc 1 m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val + 1 ∈ Y).card = Y.card := by
  rw [← Finset.card_map (shiftOneEmb m)]; congr 1; ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, shiftOneEmb_apply]
  constructor
  · rintro ⟨_, hi, rfl⟩; exact hi
  · intro hy
    have hyIcc := Finset.mem_Icc.mp (hY hy)
    have hy1 : y - 1 + 1 = y := by omega
    exact ⟨⟨y - 1, by omega⟩, by simpa [hy1] using hy, hy1⟩

private lemma length_alphaAux : ∀ (xs : List ℕ) (prev : ℕ), (alphaAux prev xs).length = xs.length
  | [], prev => by rw [alphaAux_nil]
  | x :: xs, prev => by rw [alphaAux_cons, List.length_cons, List.length_cons, length_alphaAux xs]

private lemma alphaAux_map_sub_one :
    ∀ (xs : List ℕ) (prev : ℕ), 1 ≤ prev → (∀ x ∈ xs, 1 ≤ x) →
      alphaAux (prev - 1) (xs.map fun x ↦ x - 1) = alphaAux prev xs
  | [], _, _, _ => by simp [alphaAux_nil]
  | x :: xs, prev, hprev, hxs => by
    rw [List.map_cons, alphaAux_cons, alphaAux_cons]
    exact congr_arg₂ List.cons (by have := hxs x List.mem_cons_self; omega)
      (alphaAux_map_sub_one xs x (hxs x List.mem_cons_self) fun y hy ↦
        hxs y (List.mem_cons_of_mem _ hy))

private lemma sort_predShiftSet {m : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 (m + 1)) :
    (predShiftSet X).sort (· ≤ ·) = ((X.erase 1).sort (· ≤ ·)).map fun x ↦ x - 1 := by
  set L := (X.erase 1).sort (· ≤ ·)
  have hmemL : ∀ x ∈ L, 2 ≤ x := fun x hx ↦ by
    have hxE : x ∈ X.erase 1 := (Finset.mem_sort (· ≤ ·)).mp hx
    have hxIcc := Finset.mem_Icc.mp (hX (Finset.mem_of_mem_erase hxE))
    have hne := Finset.ne_of_mem_erase hxE; omega
  have hnodup : (L.map fun x ↦ x - 1).Nodup :=
    (Finset.sort_nodup (X.erase 1) (· ≤ ·)).map_on fun a ha b hb hab ↦ by
      have := hmemL a ha; have := hmemL b hb; omega
  have hpair : (L.map fun x ↦ x - 1).Pairwise (· ≤ ·) :=
    ((X.erase 1).pairwise_sort (· ≤ ·)).map _ fun _ _ hab ↦ Nat.sub_le_sub_right hab 1
  have htoFinset : (L.map fun x ↦ x - 1).toFinset = predShiftSet X := by
    ext y; simp [L, predShiftSet]
  rw [← htoFinset]; exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

private lemma hatFactorial_alphaOp_predShiftSet {m : ℕ} {X : Finset ℕ}
    (hX : X ⊆ Finset.Icc 1 (m + 1)) :
    ((predShiftSet X).card + 1) * hatFactorial (alphaOp (predShiftSet X)) =
      hatFactorial (alphaOp X) := by
  rw [card_predShiftSet hX, alphaOp_def (predShiftSet X), sort_predShiftSet hX]
  have hsortX : hatFactorial (alphaOp X) = hatFactorial (alphaOp (X.erase 1)) := by
    by_cases h1 : 1 ∈ X
    · have hle : ∀ b ∈ X.erase 1, 1 ≤ b := fun b hb ↦
        (Finset.mem_Icc.mp (hX (Finset.mem_of_mem_erase hb))).1
      rw [← Finset.insert_erase h1, alphaOp_def,
        Finset.sort_insert (· ≤ ·) hle (Finset.notMem_erase 1 X)]
      simp [alphaAux_cons, alphaOp_def]
    · rw [Finset.erase_eq_of_notMem h1]
  rw [hsortX, alphaOp_def (X.erase 1), ← Finset.length_sort (s := X.erase 1) (· ≤ ·)]
  have hmemL : ∀ x ∈ (X.erase 1).sort (· ≤ ·), 2 ≤ x := fun x hx ↦ by
    have hxE : x ∈ X.erase 1 := (Finset.mem_sort (· ≤ ·)).mp hx
    have hxIcc := Finset.mem_Icc.mp (hX (Finset.mem_of_mem_erase hxE))
    have hne := Finset.ne_of_mem_erase hxE; omega
  rcases hL : (X.erase 1).sort (· ≤ ·) with _ | ⟨x₁, xs⟩
  · simp [alphaAux_nil]
  · rw [hL] at hmemL
    have hx₁ : 2 ≤ x₁ := hmemL x₁ List.mem_cons_self
    have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy ↦
      le_trans (by decide : 1 ≤ 2) (hmemL y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.map_cons, alphaAux_cons,
      alphaAux_map_sub_one xs x₁ (le_trans (by decide : 1 ≤ 2) hx₁) hxs,
      hatFactorial_cons, length_alphaAux]
    rw [← mul_assoc, ← pow_succ', show x₁ - 1 - 1 + 1 = x₁ - 1 by omega]

/-- For every subset $X \subseteq [1, m]$, the number of permutations in $\mathfrak{S}_m$ whose
descent-top set is contained in $X$ equals $\alpha(X)\hat{!}$. -/
theorem card_subsetDescentSet (m : ℕ) {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 m) :
    (subsetDescentSet m X).card = hatFactorial (alphaOp X) := by
  induction m generalizing X with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc, Finset.subset_empty] at hX; subst hX
    have huniv : subsetDescentSet 0 ∅ = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun σ ↦ by simp [descentTopNatSet_def]
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; simp
  | succ m ih =>
    have hstep : (subsetDescentSet (m + 1) X).card =
        ((predShiftSet X).card + 1) * (subsetDescentSet m (predShiftSet X)).card := by
      rw [subsetDescentSet_def (m + 1) X, Finset.card_filter]
      simp only [← mem_subsetDescentSet_iff]
      rw [← (insertZeroAtPosEquiv m).sum_comp
        (fun σ : Perm (Fin (m + 1)) ↦ if σ ∈ subsetDescentSet (m + 1) X then 1 else 0),
        Fintype.sum_prod_type_right]
      have hinner : ∀ e : Perm (Fin m),
          (∑ pos : Fin (m + 1),
            if insertZeroAtPosEquiv m (pos, e) ∈ subsetDescentSet (m + 1) X then 1 else 0) =
          if e ∈ subsetDescentSet m (predShiftSet X) then (predShiftSet X).card + 1 else 0 := by
        intro e
        rw [Fin.sum_univ_succ]
        simp only [insertZeroAtPosEquiv_apply, mem_subsetDescentSet_insertZeroAtPos_zero_iff hX,
          mem_subsetDescentSet_insertZeroAtPos_succ_iff hX]
        by_cases he : e ∈ subsetDescentSet m (predShiftSet X)
        · simp only [he, ↓reduceIte, and_true]
          have hsum : (∑ k : Fin m, if (e k).val + 1 ∈ predShiftSet X then 1 else 0) =
              (predShiftSet X).card := by
            rw [Equiv.sum_comp (e : Fin m ≃ Fin m)
              (fun i : Fin m ↦ if i.val + 1 ∈ predShiftSet X then 1 else 0), ← Finset.card_filter]
            exact card_filter_shiftOneEmb_mem (predShiftSet_subset_Icc hX)
          rw [hsum, Nat.add_comm]
        · simp [he]
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hstep, ih (predShiftSet_subset_Icc hX), hatFactorial_alphaOp_predShiftSet hX]

/-! ### Section 5: Exact descent counting ($|R(n - 1, X)|$) and level-invariance -/

private lemma sum_powerset_ite_subset_neg_one_pow (D X : Finset ℕ) :
    (∑ J ∈ X.powerset, if D ⊆ J then (-1 : ℤ) ^ (X \ J).card else 0) =
      if D = X then 1 else 0 := by
  by_cases hDX : D ⊆ X
  · rw [← Finset.sum_filter]
    have hbij : (∑ J ∈ X.powerset.filter (fun J ↦ D ⊆ J), (-1 : ℤ) ^ (X \ J).card) =
        ∑ T ∈ (X \ D).powerset, (-1 : ℤ) ^ T.card := by
      refine Finset.sum_nbij' (fun J ↦ X \ J) (fun T ↦ X \ T) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl X) hJ.2
      · intro T hT
        simp only [Finset.mem_powerset, Finset.mem_filter] at hT ⊢
        exact ⟨Finset.sdiff_subset, fun d hd ↦ Finset.mem_sdiff.mpr
          ⟨hDX hd, fun hdT ↦ (Finset.mem_sdiff.mp (hT hdT)).2 hd⟩⟩
      · intro J hJ
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)
    rw [hbij, Finset.sum_powerset_neg_one_pow_card]
    have hempty : X \ D = ∅ ↔ D = X := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hXD ↦ Finset.Subset.antisymm hDX hXD, fun h ↦ h ▸ Finset.Subset.refl D⟩
    simp [hempty]
  · have hne : D ≠ X := fun h ↦ hDX (h ▸ Finset.Subset.refl D)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    have hDJ : ¬ D ⊆ J := fun h ↦ hDX (h.trans (Finset.mem_powerset.mp hJ))
    simp [hDJ]

/-- Inclusion-exclusion relation expressing $|R(n, X)|$ in terms of subset-descent counts
$|J(\mathfrak{S}_{n+1})|$ for $J \subseteq X$. -/
theorem card_exactDescentSet_eq_sum_subsetDescentSet (n : ℕ) (X : Finset ℕ) :
    ((exactDescentSet n X).card : ℤ) =
      ∑ J ∈ X.powerset,
        (-1 : ℤ) ^ (X \ J).card * ((subsetDescentSet (n + 1) J).card : ℤ) := by
  have hsub : ∀ J : Finset ℕ, ((subsetDescentSet (n + 1) J).card : ℤ) =
      ∑ σ : Perm (Fin (n + 1)), if descentTopNatSet σ ⊆ J then (1 : ℤ) else 0 := fun J ↦ by
    rw [subsetDescentSet_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; split_ifs <;> simp
  simp_rw [hsub, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Perm (Fin (n + 1)),
      (∑ J ∈ X.powerset,
        (-1 : ℤ) ^ (X \ J).card * (if descentTopNatSet σ ⊆ J then (1 : ℤ) else 0)) =
      if descentTopNatSet σ = X then 1 else 0 := fun σ ↦ by
    have hmul : ∀ J : Finset ℕ,
        (-1 : ℤ) ^ (X \ J).card * (if descentTopNatSet σ ⊆ J then (1 : ℤ) else 0) =
          if descentTopNatSet σ ⊆ J then (-1 : ℤ) ^ (X \ J).card else 0 := fun J ↦ by
      split_ifs <;> simp
    simp_rw [hmul]
    exact sum_powerset_ite_subset_neg_one_pow (descentTopNatSet σ) X
  simp_rw [hinner]
  rw [exactDescentSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; split_ifs <;> simp

/-- Alternating-sum formula for exact descent-top counts $|R(n, X)|$ for $X \subseteq [1, n + 1]$:
$|R(n, X)| = \sum_{J \subseteq X} (-1)^{|X \setminus J|} \alpha(J)\hat{!}$. -/
theorem card_exactDescentSet_eq_sum (n : ℕ) {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 (n + 1)) :
    ((exactDescentSet n X).card : ℤ) =
      ∑ J ∈ X.powerset, (-1 : ℤ) ^ (X \ J).card * (hatFactorial (alphaOp J) : ℤ) := by
  rw [card_exactDescentSet_eq_sum_subsetDescentSet]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [card_subsetDescentSet (n + 1) ((Finset.mem_powerset.mp hJ).trans hX)]

/-- Shifted-index presentation $|R(n - 1, X)| = \sum_{J \subseteq X} (-1)^{|X \setminus J|}
\alpha(J)\hat{!}$ for $n \ge 1$ and $X \subseteq [1, n]$. -/
theorem card_exactDescentSet_pred {n : ℕ} (hn : 1 ≤ n) {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 n) :
    ((exactDescentSet (n - 1) X).card : ℤ) =
      ∑ J ∈ X.powerset, (-1 : ℤ) ^ (X \ J).card * (hatFactorial (alphaOp J) : ℤ) :=
  card_exactDescentSet_eq_sum (n - 1) ((Nat.sub_add_cancel hn).symm ▸ hX)

/-- Level-invariance of $|R(k, X)|$: whenever $X \subseteq [1, k_1 + 1]$ and
$X \subseteq [1, k_2 + 1]$, $|R(k_1, X)| = |R(k_2, X)|$. -/
theorem card_exactDescentSet_eq_of_subset {k₁ k₂ : ℕ} {X : Finset ℕ}
    (h₁ : X ⊆ Finset.Icc 1 (k₁ + 1)) (h₂ : X ⊆ Finset.Icc 1 (k₂ + 1)) :
    (exactDescentSet k₁ X).card = (exactDescentSet k₂ X).card := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_exactDescentSet_eq_sum k₁ h₁, card_exactDescentSet_eq_sum k₂ h₂]

/-- Immediate step invariance $|R(n, X)| = |R(n + 1, X)|$ for $X \subseteq [1, n + 1]$. -/
theorem card_exactDescentSet_succ (n : ℕ) {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 (n + 1)) :
    (exactDescentSet n X).card = (exactDescentSet (n + 1) X).card :=
  card_exactDescentSet_eq_of_subset hX (hX.trans (Finset.Icc_subset_Icc_right (Nat.le_succ _)))

/-! ### Section 8: Riordan's excedance-to-descent-top bijection -/

/-- The minimum element `0 : Fin (n + 1)` ($1$ in $1$-based notation) is never an excedance top. -/
theorem zero_notMem_excedanceTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (0 : Fin (n + 1)) ∉ excedanceTopSet σ := by
  rw [mem_excedanceTopSet_iff]; rintro ⟨_, hlt, h0⟩; exact Fin.not_lt_zero _ (h0 ▸ hlt)

/-- Active excedance-top indices in `Fin n`, recording which non-minimum values `j.succ` belong to
`excedanceTopSet σ`. -/
def activeExcedanceTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.succ ∈ excedanceTopSet σ

theorem activeExcedanceTopSet_def {n : ℕ} (σ : Perm (Fin (n + 1))) :
    activeExcedanceTopSet σ = Finset.univ.filter fun j : Fin n ↦ j.succ ∈ excedanceTopSet σ := by
  rfl

@[simp] theorem mem_activeExcedanceTopSet_iff {n : ℕ} (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j ∈ activeExcedanceTopSet σ ↔ j.succ ∈ excedanceTopSet σ := by
  simp [activeExcedanceTopSet_def]

@[simp] theorem map_succEmb_activeExcedanceTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (activeExcedanceTopSet σ).map (Fin.succEmb n) = excedanceTopSet σ := by
  ext i
  refine Fin.cases ?_ (fun _ ↦ by simp) i
  simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero, and_false, exists_false,
    zero_notMem_excedanceTopSet]

/-- Under `Equiv.Perm.decomposeFin.symm`, fixing `0` shifts `excedanceTopSet e` along
`Fin.succEmb n`. -/
@[simp] theorem excedanceTopSet_decomposeFin_symm_zero {n : ℕ} (e : Perm (Fin n)) :
    excedanceTopSet (Perm.decomposeFin.symm (0, e)) =
      (excedanceTopSet e).map (Fin.succEmb n) := by
  ext v
  simp only [excedanceTopSet_def, Perm.excedanceSet_decomposeFin_symm_zero, Finset.mem_image,
    Finset.mem_map, Fin.coe_succEmb]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x.succ, ⟨x, hx, rfl⟩, by
      rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]⟩

/-- Under `Equiv.Perm.decomposeFin.symm`, sending `0` to `v.succ` inserts `v.succ` into
`(excedanceTopSet e).map (Fin.succEmb n)`. -/
@[simp] theorem excedanceTopSet_decomposeFin_symm_succ {n : ℕ} (e : Perm (Fin n)) (v : Fin n) :
    excedanceTopSet (Perm.decomposeFin.symm (v.succ, e)) =
      insert v.succ ((excedanceTopSet e).map (Fin.succEmb n)) := by
  let x₀ : Fin n := e.symm v
  rw [← e.apply_symm_apply v]
  ext w
  simp only [excedanceTopSet_def, Perm.excedanceSet_decomposeFin_symm_succ, Finset.image_insert,
    Perm.decomposeFin_symm_apply_zero, Finset.mem_insert, Finset.mem_image, Finset.mem_map,
    Finset.mem_erase, Fin.coe_succEmb]
  by_cases hw : w = (e x₀).succ
  · subst hw; simp [x₀]
  · simp only [show w ≠ (e (e.symm v)).succ from hw, false_or]
    constructor
    · rintro ⟨_, ⟨x, ⟨hne, hx⟩, rfl⟩, rfl⟩
      have hne1 : (e x).succ ≠ (e (e.symm v)).succ := fun h ↦ hne (e.injective (Fin.succ_inj.mp h))
      rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1]
      exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hne : x ≠ e.symm v := fun h ↦ hw (by simp [x₀, ← h])
      have hne1 : (e x).succ ≠ (e (e.symm v)).succ := fun h ↦ hne (e.injective (Fin.succ_inj.mp h))
      refine ⟨x.succ, ⟨x, ⟨hne, hx⟩, rfl⟩, ?_⟩
      rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1]

private def riordanPosEquiv (n : ℕ) :
    Fin (n + 1) × Perm (Fin n) ≃ Fin (n + 1) × Perm (Fin n) where
  toFun p := (Fin.cases 0 (fun v ↦ (p.2.symm v).succ) p.1, p.2)
  invFun q := (Fin.cases 0 (fun k ↦ (q.2 k).succ) q.1, q.2)
  left_inv := fun ⟨p, _⟩ ↦ Prod.ext (Fin.cases rfl (fun _ ↦ by simp) p) rfl
  right_inv := fun ⟨pos, _⟩ ↦ Prod.ext (Fin.cases rfl (fun _ ↦ by simp) pos) rfl

/-- Riordan's recursively constructed bijection $\mathfrak{S}_n \simeq \mathfrak{S}_n$ sending
every permutation's excedance-top set to its image's descent-top set. -/
noncomputable def riordanEquiv : ∀ n : ℕ, Perm (Fin n) ≃ Perm (Fin n)
  | 0 => Equiv.refl (Perm (Fin 0))
  | n + 1 =>
    Perm.decomposeFin.trans <|
      (Equiv.prodCongr (Equiv.refl (Fin (n + 1))) (riordanEquiv n)).trans <|
        (riordanPosEquiv n).trans (insertZeroAtPosEquiv n)

@[simp] theorem riordanEquiv_decomposeFin_symm_zero {n : ℕ} (e : Perm (Fin n)) :
    riordanEquiv (n + 1) (Perm.decomposeFin.symm (0, e)) =
      insertZeroAtPos 0 (riordanEquiv n e) := by simp [riordanEquiv, riordanPosEquiv]

@[simp] theorem riordanEquiv_decomposeFin_symm_succ {n : ℕ} (e : Perm (Fin n)) (v : Fin n) :
    riordanEquiv (n + 1) (Perm.decomposeFin.symm (v.succ, e)) =
      insertZeroAtPos ((riordanEquiv n e).symm v).succ (riordanEquiv n e) := by
  simp [riordanEquiv, riordanPosEquiv]

/-- Riordan's bijection maps `excedanceTopSet σ` to `(riordanEquiv n σ).descentTopSet` for all
$n \in \mathbb{N}$ and $\sigma \in \mathfrak{S}_n$. -/
@[simp] theorem descentTopSet_riordanEquiv :
    ∀ {n : ℕ} (σ : Perm (Fin n)), (riordanEquiv n σ).descentTopSet = excedanceTopSet σ
  | 0, _ => by ext i; exact i.elim0
  | n + 1, σ => by
    rw [← Perm.decomposeFin.symm_apply_apply σ]
    rcases Perm.decomposeFin σ with ⟨p, e⟩
    refine Fin.cases ?_ (fun v ↦ ?_) p
    · rw [riordanEquiv_decomposeFin_symm_zero, descentTopSet_insertZeroAtPos_zero,
        descentTopSet_riordanEquiv e, excedanceTopSet_decomposeFin_symm_zero]
    · rw [riordanEquiv_decomposeFin_symm_succ, descentTopSet_insertZeroAtPos_succ,
        Equiv.apply_symm_apply, descentTopSet_riordanEquiv e,
        excedanceTopSet_decomposeFin_symm_succ]

@[simp] theorem activeDescentTopSet_riordanEquiv {n : ℕ} (σ : Perm (Fin (n + 1))) :
    activeDescentTopSet (riordanEquiv (n + 1) σ) = activeExcedanceTopSet σ := by
  ext j; simp [descentTopSet_riordanEquiv]

/-- Riordan's bijection preserves $1$-indexed top sets:
$\mathcal{DT}(\mathrm{riordanEquiv}_n(\sigma)) = \mathrm{exc}(\sigma)$. -/
@[simp] theorem descentTopNatSet_riordanEquiv {n : ℕ} (σ : Perm (Fin n)) :
    descentTopNatSet (riordanEquiv n σ) = excedanceTopNatSet σ := by
  simp [descentTopNatSet_def, excedanceTopNatSet_def, descentTopSet_riordanEquiv]

/-- Restriction of Riordan's bijection to $r(n, X) \simeq R(n, X)$. -/
noncomputable def exactExcedanceEquivExactDescent (n : ℕ) (X : Finset ℕ) :
    {σ // σ ∈ exactExcedanceSet n X} ≃ {σ // σ ∈ exactDescentSet n X} :=
  Equiv.subtypeEquiv (riordanEquiv (n + 1)) fun _ ↦ by simp [descentTopNatSet_riordanEquiv]

@[simp] theorem exactExcedanceEquivExactDescent_apply {n : ℕ} {X : Finset ℕ}
    (σ : {σ // σ ∈ exactExcedanceSet n X}) :
    (exactExcedanceEquivExactDescent n X σ : Perm (Fin (n + 1))) = riordanEquiv (n + 1) σ.1 := by
  rfl

/-- Twin counting identity $|r(n, X)| = |R(n, X)|$ between exact excedance-top sets and exact
descent-top sets. -/
theorem card_exactExcedanceSet_eq_card_exactDescentSet (n : ℕ) (X : Finset ℕ) :
    (exactExcedanceSet n X).card = (exactDescentSet n X).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (exactExcedanceEquivExactDescent n X)

/-- Alternating-sum formula for exact excedance-top counts $|r(n, X)|$ for
$X \subseteq [1, n + 1]$. -/
theorem card_exactExcedanceSet_eq_sum (n : ℕ) {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 (n + 1)) :
    ((exactExcedanceSet n X).card : ℤ) =
      ∑ J ∈ X.powerset, (-1 : ℤ) ^ (X \ J).card * (hatFactorial (alphaOp J) : ℤ) := by
  rw [card_exactExcedanceSet_eq_card_exactDescentSet, card_exactDescentSet_eq_sum n hX]

/-- Excedance generating-polynomial presentation of $A_n(x_1, \dots, x_{n+1})$. -/
theorem multivariateEulerianPoly_eq_sum_excedanceTopSet (R : Type*) [CommSemiring R] (n : ℕ) :
    multivariateEulerianPoly R n =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R (excedanceTopSet σ) := by
  rw [multivariateEulerianPoly_def,
    ← (riordanEquiv (n + 1)).sum_comp (fun τ ↦ setMonomial R τ.descentTopSet)]
  simp [descentTopSet_riordanEquiv]

/-- Active-variable excedance generating-polynomial presentation of $A_n(x_2, \dots, x_{n+1})$. -/
theorem activeEulerianPoly_eq_sum_activeExcedanceTopSet (R : Type*) [CommSemiring R] (n : ℕ) :
    activeEulerianPoly R n =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R (activeExcedanceTopSet σ) := by
  rw [activeEulerianPoly_def,
    ← (riordanEquiv (n + 1)).sum_comp (fun τ ↦ setMonomial R (activeDescentTopSet τ))]
  simp [activeDescentTopSet_riordanEquiv]

end Papers.arxiv_2601_15527
