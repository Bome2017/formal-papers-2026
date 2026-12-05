module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26762.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Even Subset-Sum Classification Lemmas

Formalization of the combinatorial subset-sum classification results from Sections 3 and 4 of
Manjul Bhargava's paper *The existence and uniqueness of magic-faced hypercubes, and applications
to Khajuraho most-perfect magic squares, cubes, and hypercubes* (`arXiv:2609.26762v2`), proved
under standard Lean axioms.

Covers `allSubsetSums`, `evenSubsets`, `evenSubsetSums`, `oddTranslateSums`, `evenSubsetsEquiv`,
the auxiliary binary subset-sum lemma (`subsetSums_eq_range_iff`, `subsetSums_eq_range_iff_perm`),
and the even-subset classification (`evenSubsetSums_eq_range_*`, `not_lemma1_zero`).
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators

/-! ### Core subset-sum definitions and basic API -/

/-- The map sending a subset `S : Finset (Fin n)` to its subset sum `∑ i ∈ S, b i`. -/
def allSubsetSums {n : ℕ} {R : Type*} [AddCommMonoid R] (b : Fin n → R) : Finset (Fin n) → R :=
  fun S ↦ ∑ i ∈ S, b i

@[simp]
theorem allSubsetSums_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (b : Fin n → R)
    (S : Finset (Fin n)) : allSubsetSums b S = ∑ i ∈ S, b i := by rfl

/-- The finset of all even-sized subsets of `Fin n`. -/
def evenSubsets (n : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ Even S.card

theorem evenSubsets_def (n : ℕ) :
    evenSubsets n = Finset.univ.filter fun S ↦ Even S.card := by rfl

@[simp]
theorem mem_evenSubsets {n : ℕ} {S : Finset (Fin n)} : S ∈ evenSubsets n ↔ Even S.card := by
  simp [evenSubsets]

/-- The map sending an even-sized subset `S` of `Fin n` to its subset sum `∑ i ∈ S.1, b i`. -/
def evenSubsetSums {n : ℕ} {R : Type*} [AddCommMonoid R] (b : Fin n → R) :
    {S : Finset (Fin n) // Even S.card} → R := fun S ↦ ∑ i ∈ S.1, b i

@[simp]
theorem evenSubsetSums_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (b : Fin n → R)
    (S : {S : Finset (Fin n) // Even S.card}) : evenSubsetSums b S = ∑ i ∈ S.1, b i := by rfl

/-- The map sending `(flag, S)` to `(if flag then b₀ else 0) + ∑ i ∈ S.1, b i`, enumerating
`C ∪ (b₀ + C)` where `C` is the set of even-sized subset sums of `b`. -/
def oddTranslateSums {n : ℕ} {R : Type*} [AddCommMonoid R] (b₀ : R) (b : Fin n → R) :
    Bool × {S : Finset (Fin n) // Even S.card} → R :=
  fun p ↦ (if p.1 then b₀ else 0) + ∑ i ∈ p.2.1, b i

@[simp]
theorem oddTranslateSums_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (b₀ : R) (b : Fin n → R)
    (p : Bool × {S : Finset (Fin n) // Even S.card}) :
    oddTranslateSums b₀ b p = (if p.1 then b₀ else 0) + ∑ i ∈ p.2.1, b i := by rfl

/-- Canonical bijection `Finset (Fin n) ≃ {S : Finset (Fin (n + 1)) // Even S.card}` obtained by
shifting indices via `Fin.succ` and inserting `0` whenever the cardinality is odd. -/
def evenSubsetsEquiv (n : ℕ) : Finset (Fin n) ≃ {S : Finset (Fin (n + 1)) // Even S.card} where
  toFun T :=
    if h : Even T.card then ⟨T.map (Fin.succEmb n), by simpa using h⟩
    else ⟨insert 0 (T.map (Fin.succEmb n)), by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
      exact (Nat.not_even_iff_odd.mp h).add_one⟩
  invFun S := Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S.1
  left_inv T := by ext i; dsimp only; split_ifs <;> simp
  right_inv S := by
    ext j
    have hpre :
        (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S.1).map (Fin.succEmb n) = S.1.erase 0 := by
      ext k; refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
    have hcard :
        Even (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S.1).card ↔
          (0 : Fin (n + 1)) ∉ S.1 := by
      rw [← Finset.card_map (Fin.succEmb n), hpre]
      by_cases h0 : (0 : Fin (n + 1)) ∈ S.1
      · simp only [h0, not_true_eq_false, iff_false]
        have hpos : 0 < S.1.card := Finset.card_pos.mpr ⟨0, h0⟩
        rw [Finset.card_erase_of_mem h0]; rcases S.2 with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
      · simp [h0, S.2]
    dsimp only; split_ifs with h
    · simp [hpre, Finset.erase_eq_of_notMem (hcard.mp h)]
    · have h0 : (0 : Fin (n + 1)) ∈ S.1 := by by_contra hc; exact h (hcard.mpr hc)
      simp [hpre, Finset.insert_erase h0]

theorem mem_zero_evenSubsetsEquiv {n : ℕ} (T : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∈ (evenSubsetsEquiv n T).1 ↔ ¬ Even T.card := by
  simp only [evenSubsetsEquiv, Equiv.coe_fn_mk]; split_ifs with h <;> simp [h]

theorem evenSubsetsEquiv_sum_of_zero {n : ℕ} {R : Type*} [AddCommMonoid R]
    (b : Fin (n + 1) → R) (hb0 : b 0 = 0) (T : Finset (Fin n)) :
    evenSubsetSums b (evenSubsetsEquiv n T) = allSubsetSums (fun i ↦ b i.succ) T := by
  simp only [evenSubsetSums_apply, allSubsetSums_apply, evenSubsetsEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · simp
  · rw [Finset.sum_insert (by simp), hb0, zero_add, Finset.sum_map]; rfl

theorem card_evenSubsetType (n : ℕ) :
    Fintype.card {S : Finset (Fin (n + 1)) // Even S.card} = 2 ^ n := by
  rw [← Fintype.card_congr (evenSubsetsEquiv n), Fintype.card_finset, Fintype.card_fin]

theorem card_evenSubsets (n : ℕ) : (evenSubsets (n + 1)).card = 2 ^ n := by
  rw [← Fintype.card_coe, ← card_evenSubsetType]
  exact Fintype.card_congr ⟨fun S ↦ ⟨S.1, mem_evenSubsets.mp S.2⟩,
    fun S ↦ ⟨S.1, mem_evenSubsets.mpr S.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem coe_image_range_natCast {R : Type*} [NatCast R] [DecidableEq R] (m : ℕ) :
    ((Finset.range m).image (Nat.cast : ℕ → R) : Set R) =
      (Nat.cast : ℕ → R) '' (Finset.range m : Set ℕ) := Finset.coe_image

/-- Equivalence between `Set.BijOn f Set.univ (Nat.cast '' range m)` and equality of multisets. -/
theorem bijOn_natRange_iff_multiset_map {α R : Type*} [Fintype α] [AddMonoidWithOne R] [CharZero R]
    (f : α → R) (m : ℕ) :
    Set.BijOn f Set.univ ((Nat.cast : ℕ → R) '' (Finset.range m : Set ℕ)) ↔
      Finset.univ.val.map f = (Finset.range m).val.map (Nat.cast : ℕ → R) := by
  have hnd2 : ((Finset.range m).val.map (Nat.cast : ℕ → R)).Nodup :=
    (Finset.range m).nodup.map Nat.cast_injective
  constructor
  · intro h
    have hinj : Function.Injective f := fun a b hab ↦ h.injOn (Set.mem_univ a) (Set.mem_univ b) hab
    refine (Multiset.Nodup.ext (Finset.univ.nodup.map hinj) hnd2).mpr fun x ↦ ?_
    have himg : x ∈ f '' Set.univ ↔ x ∈ (Nat.cast : ℕ → R) '' (Finset.range m : Set ℕ) := by
      rw [h.image_eq]
    simpa [Multiset.mem_map, Set.mem_image, Finset.mem_coe, Finset.mem_range] using himg
  · intro hm
    have hnd1 : (Finset.univ.val.map f).Nodup := hm ▸ hnd2
    have hinj : Function.Injective f := fun a b hab ↦ by
      by_contra hne; classical
      have hnd_p : (({a, b} : Finset α).val.map f).Nodup :=
        Multiset.nodup_of_le (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ _)))
          hnd1
      rw [Finset.insert_val_of_notMem (by simp [hne])] at hnd_p; simp [hab] at hnd_p
    refine ⟨fun a _ ↦ ?_, hinj.injOn, fun x hx ↦ ?_⟩
    · rcases Multiset.mem_map.mp (hm ▸ Multiset.mem_map_of_mem f (Finset.mem_univ a)) with
        ⟨k, hk, hkf⟩
      exact ⟨k, hk, hkf⟩
    · rcases hx with ⟨k, hk, rfl⟩
      rcases Multiset.mem_map.mp (hm.symm ▸ Multiset.mem_map_of_mem _ hk) with ⟨a, _, ha⟩
      exact ⟨a, Set.mem_univ a, ha⟩

private theorem range_val_eq_map_fin_val (n : ℕ) :
    (Finset.range n).val = (Finset.univ : Finset (Fin n)).val.map Fin.val := by
  have h : Finset.range n = (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ := by
    ext k; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  exact congrArg Finset.val h

private theorem range_powTwo_eq_univ_map {R : Type*} [Semiring R] (n : ℕ) :
    (Finset.range n).val.map (fun k ↦ (2 : R) ^ k) =
      (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n ↦ (2 : R) ^ i.1) := by
  rw [range_val_eq_map_fin_val n, Multiset.map_map]; rfl

private theorem fin_succ_univ_map {m : ℕ} {α : Type*} (f : Fin (m + 1) → α) :
    Finset.univ.val.map f = f 0 ::ₘ Finset.univ.val.map (fun i : Fin m ↦ f i.succ) := by
  have hu : (Finset.univ : Finset (Fin (m + 1))) =
      insert 0 ((Finset.univ : Finset (Fin m)).map (Fin.succEmb m)) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  rw [hu, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
    Multiset.map_map]; rfl

private theorem zero_cons_powTwo_eq_univ_map {R : Type*} [Semiring R] (n : ℕ) :
    (0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : R) ^ k)) =
      (Finset.univ : Finset (Fin (n + 1))).val.map
        (Fin.cons (α := fun _ ↦ R) 0 (fun i : Fin n ↦ (2 : R) ^ i.1)) := by
  rw [fin_succ_univ_map, range_powTwo_eq_univ_map n]; rfl

private theorem exists_perm_of_list_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Equiv.Perm (Fin l₂.length), ∀ i : Fin l₂.length,
      l₁[(σ i).1]'(by rw [h.length_eq]; exact (σ i).isLt) = l₂[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ h ih =>
    rcases ih with ⟨σ, hσ⟩
    let τ : Equiv.Perm (Fin (l₂.length + 1)) :=
      ⟨Fin.cases 0 (fun j ↦ (σ j).succ), Fin.cases 0 (fun j ↦ (σ.symm j).succ),
       fun i ↦ Fin.cases rfl (fun j ↦ by simp) i, fun i ↦ Fin.cases rfl (fun j ↦ by simp) i⟩
    exact ⟨τ, fun i ↦ Fin.cases rfl (fun j ↦ by simpa [τ] using hσ j) i⟩
  | @swap x y l =>
    refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    match k with
    | 0 => simp [Equiv.swap_apply_left]
    | 1 => simp [Equiv.swap_apply_right]
    | k + 2 =>
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))]
      rfl
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁₂ ih₂₃ =>
    rcases ih₁₂ with ⟨σ₁, hσ₁⟩; rcases ih₂₃ with ⟨σ₂, hσ₂⟩
    let e : Fin l₂.length ≃ Fin l₃.length := (Fin.castOrderIso h₂₃.length_eq).toEquiv
    exact ⟨σ₂.trans (e.symm.trans (σ₁.trans e)), fun i ↦ (hσ₁ (e.symm (σ₂ i))).trans (hσ₂ i)⟩

/-- Two `Fin n`-indexed tuples have the same underlying multiset iff they differ by a
permutation of `Fin n`. -/
theorem multiset_map_eq_iff_perm {n : ℕ} {α : Type*} (b c : Fin n → α) :
    Finset.univ.val.map b = Finset.univ.val.map c ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, b (σ i) = c i := by
  constructor
  · intro h
    have hof : ∀ f : Fin n → α, ((List.ofFn f : List α) : Multiset α) = Finset.univ.val.map f :=
      fun f ↦ by
        rw [List.ofFn_eq_map, ← Multiset.map_coe, show ((List.finRange n : List (Fin n)) :
          Multiset (Fin n)) = Finset.univ.val by simp [Fin.univ_def]]
    have hperm : (List.ofFn b).Perm (List.ofFn c) := by
      rw [← Multiset.coe_eq_coe, hof b, hof c]; exact h
    rcases exists_perm_of_list_perm hperm with ⟨σ₀, hσ₀⟩
    let e : Fin n ≃ Fin (List.ofFn c).length :=
      (Fin.castOrderIso (List.length_ofFn (f := c)).symm).toEquiv
    exact ⟨(e.trans σ₀).trans e.symm, fun i ↦ by
      simpa [e, List.getElem_ofFn, Fin.cast] using hσ₀ (e i)⟩
  · rintro ⟨σ, hσ⟩
    rw [show c = b ∘ σ from funext fun i ↦ (hσ i).symm, ← Multiset.map_map]; congr 1
    exact (congrArg Finset.val (show Finset.univ.map σ.toEmbedding = Finset.univ by
      ext j; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨σ.symm j, by simp⟩)).symm

private theorem bijOn_comp_equiv {α β γ : Type*} (e : α ≃ β) (f : β → γ) (S : Set γ) :
    Set.BijOn (f ∘ e) Set.univ S ↔ Set.BijOn f Set.univ S :=
  ⟨fun h ↦ ⟨fun b _ ↦ by simpa using h.mapsTo (Set.mem_univ (e.symm b)),
      fun _ _ _ _ hEq ↦ e.symm.injective
        (h.injOn (Set.mem_univ _) (Set.mem_univ _) (by simpa using hEq)),
      fun _ hy ↦ by rcases h.surjOn hy with ⟨a, _, rfl⟩; exact ⟨e a, Set.mem_univ _, rfl⟩⟩,
   fun h ↦ ⟨fun a _ ↦ h.mapsTo (Set.mem_univ (e a)),
      fun _ _ _ _ hEq ↦ e.injective (h.injOn (Set.mem_univ _) (Set.mem_univ _) hEq),
      fun _ hy ↦ by rcases h.surjOn hy with ⟨b, _, rfl⟩; exact ⟨e.symm b, Set.mem_univ _, by simp⟩⟩⟩

private theorem allSubsetSums_comp_perm_bijOn {n : ℕ} {R : Type*} [AddCommMonoid R]
    (b : Fin n → R) (σ : Equiv.Perm (Fin n)) (S : Set R) :
    Set.BijOn (allSubsetSums (b ∘ σ)) Set.univ S ↔ Set.BijOn (allSubsetSums b) Set.univ S := by
  rw [show allSubsetSums (b ∘ σ) = allSubsetSums b ∘ Equiv.finsetCongr σ from
    funext fun T ↦ by simp [allSubsetSums_apply, Equiv.finsetCongr_apply], bijOn_comp_equiv]

/-- Permutation action on even-sized subsets of `Fin n`. -/
def evenSubsetPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    {T : Finset (Fin n) // Even T.card} ≃ {T : Finset (Fin n) // Even T.card} where
  toFun T := ⟨T.1.map σ.toEmbedding, by simpa using T.2⟩
  invFun T := ⟨T.1.map σ.symm.toEmbedding, by simpa using T.2⟩
  left_inv T := by ext i; simp
  right_inv T := by ext i; simp

@[simp]
theorem evenSubsetPermEquiv_val {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : {T : Finset (Fin n) // Even T.card}) :
    (evenSubsetPermEquiv σ T).1 = T.1.map σ.toEmbedding := by rfl

@[simp]
theorem evenSubsetPermEquiv_symm_val {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : {T : Finset (Fin n) // Even T.card}) :
    ((evenSubsetPermEquiv σ).symm T).1 = T.1.map σ.symm.toEmbedding := by rfl

private theorem evenSubsetSums_comp_perm_bijOn {n : ℕ} {R : Type*} [AddCommMonoid R]
    (b : Fin n → R) (σ : Equiv.Perm (Fin n)) (S : Set R) :
    Set.BijOn (evenSubsetSums (b ∘ σ)) Set.univ S ↔ Set.BijOn (evenSubsetSums b) Set.univ S := by
  rw [show evenSubsetSums (b ∘ σ) = evenSubsetSums b ∘ evenSubsetPermEquiv σ from
    funext fun T ↦ by simp [evenSubsetSums_apply, evenSubsetPermEquiv], bijOn_comp_equiv]

/-- Permuting the tuple `b` preserves bijectivity of `oddTranslateSums b₀ b`. -/
theorem oddTranslateSums_comp_perm_bijOn {n : ℕ} {R : Type*} [AddCommMonoid R]
    (b₀ : R) (b : Fin n → R) (σ : Equiv.Perm (Fin n)) (S : Set R) :
    Set.BijOn (oddTranslateSums b₀ (b ∘ σ)) Set.univ S ↔
      Set.BijOn (oddTranslateSums b₀ b) Set.univ S := by
  rw [show oddTranslateSums b₀ (b ∘ σ) =
      oddTranslateSums b₀ b ∘ Equiv.prodCongr (Equiv.refl Bool) (evenSubsetPermEquiv σ) from
    funext fun p ↦ by simp [oddTranslateSums_apply, evenSubsetPermEquiv], bijOn_comp_equiv]

/-! ### Binary expansion and Lemma `lem:auxiliary` -/

private theorem sum_pow_two_split {n : ℕ} (S : Finset (Fin (n + 1))) :
    ∑ i ∈ S, 2 ^ i.1 =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ S), 2 ^ i.1) +
        if Fin.last n ∈ S then 2 ^ n else 0 := by
  rw [show ∑ i ∈ S, 2 ^ i.1 = ∑ i : Fin (n + 1), if i ∈ S then 2 ^ i.1 else 0 by simp,
    Fin.sum_univ_castSucc]; congr 1; simp [Finset.sum_filter]

private theorem sum_pow_two_lt {n : ℕ} (S : Finset (Fin n)) : ∑ i ∈ S, 2 ^ i.1 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_pow_two_split]; have := ih (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ S)
    split_ifs <;> omega

private theorem binary_bijOn_nat (n : ℕ) :
    Set.BijOn (fun S : Finset (Fin n) ↦ ∑ i ∈ S, 2 ^ i.1)
      Set.univ (Finset.range (2 ^ n) : Set ℕ) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ ↦ by simp, fun S₁ _ S₂ _ _ ↦ Subsingleton.elim S₁ S₂, fun y hy ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_range, pow_zero, Nat.lt_one_iff] at hy
    exact ⟨∅, Set.mem_univ _, by simp [hy]⟩
  | succ n ih =>
    refine ⟨fun S _ ↦ Finset.mem_range.mpr (sum_pow_two_lt S), ?_, ?_⟩
    · intro S₁ _ S₂ _ hEq
      have hs1 := sum_pow_two_split S₁; have hs2 := sum_pow_two_split S₂
      set T₁ := Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ S₁)
      set T₂ := Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ S₂)
      have hlt1 := sum_pow_two_lt T₁; have hlt2 := sum_pow_two_lt T₂
      have hlast : (Fin.last n ∈ S₁) ↔ (Fin.last n ∈ S₂) :=
        ⟨fun h1 ↦ by_contra fun h2 ↦ by dsimp only at hEq; simp [h1, h2] at hs1 hs2; omega,
         fun h2 ↦ by_contra fun h1 ↦ by dsimp only at hEq; simp [h1, h2] at hs1 hs2; omega⟩
      have hT : ∑ i ∈ T₁, 2 ^ i.1 = ∑ i ∈ T₂, 2 ^ i.1 := by
        by_cases h1 : Fin.last n ∈ S₁
        · have h2 := hlast.mp h1; simp_all
        · have h2 : Fin.last n ∉ S₂ := fun hc ↦ h1 (hlast.mpr hc); simp_all
      have hTeq : T₁ = T₂ := ih.injOn (Set.mem_univ T₁) (Set.mem_univ T₂) hT
      ext k; refine Fin.lastCases hlast (fun i ↦ ?_) k
      simpa [T₁, T₂] using Finset.ext_iff.mp hTeq i
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_range] at hy
      by_cases h : y < 2 ^ n
      · rcases ih.surjOn (Finset.mem_range.mpr h) with ⟨T, _, rfl⟩
        exact ⟨T.map Fin.castSuccEmb, Set.mem_univ _, by simp⟩
      · rcases ih.surjOn (Finset.mem_range.mpr (show y - 2 ^ n < 2 ^ n by omega)) with ⟨T, _, hT⟩
        refine ⟨insert (Fin.last n) (T.map Fin.castSuccEmb), Set.mem_univ _, ?_⟩
        have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          exact fun i _ hi ↦ (Fin.castSucc_lt_last i).ne hi
        dsimp only; rw [Finset.sum_insert hnot, Finset.sum_map]
        simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last]
        have hT' : ∑ i ∈ T, 2 ^ i.1 = y - 2 ^ n := hT; omega

private theorem binary_bijOn {n : ℕ} {R : Type*} [Semiring R] [CharZero R] :
    Set.BijOn (allSubsetSums (fun i : Fin n ↦ (2 : R) ^ i.1))
      Set.univ ((Nat.cast : ℕ → R) '' (Finset.range (2 ^ n) : Set ℕ)) := by
  rw [show allSubsetSums (fun i : Fin n ↦ (2 : R) ^ i.1) =
      (Nat.cast : ℕ → R) ∘ (fun S : Finset (Fin n) ↦ ∑ i ∈ S, 2 ^ i.1) from
    funext fun S ↦ by simp [allSubsetSums_apply]]
  have hnat := binary_bijOn_nat n
  exact ⟨fun S _ ↦ ⟨_, hnat.mapsTo (Set.mem_univ S), rfl⟩,
    fun S₁ _ S₂ _ hEq ↦ hnat.injOn (Set.mem_univ S₁) (Set.mem_univ S₂) (Nat.cast_injective hEq),
    fun _ ⟨_, hk, hEq⟩ ↦ by rcases hnat.surjOn hk with ⟨S, _, rfl⟩; exact ⟨S, Set.mem_univ S, hEq⟩⟩

/-- Auxiliary classification lemma: the `2 ^ n` subset sums of `b : Fin n → ℝ` are equal to
`0, 1, ..., 2 ^ n - 1` in some order if and only if the multiset of entries of `b` consists of
`1, 2, 4, ..., 2 ^ (n - 1)`. -/
theorem subsetSums_eq_range_iff {n : ℕ} (b : Fin n → ℝ) :
    Set.BijOn (allSubsetSums b) Set.univ ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) ↔
      Finset.univ.val.map b = (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) := by
  rw [range_powTwo_eq_univ_map n, multiset_map_eq_iff_perm]
  constructor
  · intro hbij
    let σ := Tuple.sort b; have hmono : Monotone (b ∘ σ) := Tuple.monotone_sort b
    have hbij' : Set.BijOn (allSubsetSums (b ∘ σ)) Set.univ
        ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) :=
      (allSubsetSums_comp_perm_bijOn b σ _).mpr hbij
    set c := b ∘ σ
    have hc_nonneg : ∀ i : Fin n, 0 ≤ c i := fun i ↦ by
      rcases hbij'.mapsTo (Set.mem_univ ({i} : Finset (Fin n))) with ⟨k, _, hk⟩
      simp only [allSubsetSums_apply, Finset.sum_singleton] at hk
      rw [← hk]; exact Nat.cast_nonneg k
    have hc_eq : ∀ m : ℕ, (hm : m < n) → c ⟨m, hm⟩ = (2 : ℝ) ^ m := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hlt_pow : ∀ S : Finset (Fin n), (∀ j ∈ S, j.1 < m) →
            ∃ k : ℕ, k < 2 ^ m ∧ allSubsetSums c S = (k : ℝ) := fun S hS ↦ by
          let T : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
            (⟨j.1, lt_trans j.isLt hm⟩ : Fin n) ∈ S
          refine ⟨∑ j ∈ T, 2 ^ j.1, sum_pow_two_lt T, ?_⟩
          simp only [allSubsetSums_apply, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]; symm
          exact Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_trans j.isLt hm⟩)
            (fun j hj ↦ by simpa [T] using hj)
            (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))
            (fun j hj ↦ ⟨⟨j.1, hS j hj⟩, by simpa [T] using hj, rfl⟩)
            (fun j _ ↦ (ih j.1 j.isLt (lt_trans j.isLt hm)).symm)
        have hattain : ∀ k : ℕ, k < 2 ^ m → ∃ S : Finset (Fin n),
            (∀ j ∈ S, j.1 < m) ∧ allSubsetSums c S = (k : ℝ) := fun k hk ↦ by
          rcases (binary_bijOn_nat m).surjOn (Finset.mem_range.mpr hk) with ⟨T, _, rfl⟩
          let e : Fin m ↪ Fin n := ⟨fun j ↦ ⟨j.1, lt_trans j.isLt hm⟩,
            fun _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq)⟩
          refine ⟨T.map e,
            fun j hj ↦ by rcases Finset.mem_map.mp hj with ⟨j', _, rfl⟩; exact j'.isLt, ?_⟩
          simp only [allSubsetSums_apply, Finset.sum_map, Nat.cast_sum, Nat.cast_pow,
            Nat.cast_ofNat]
          exact Finset.sum_congr rfl fun j _ ↦ ih j.1 j.isLt (lt_trans j.isLt hm)
        have hle : c ⟨m, hm⟩ ≤ (2 : ℝ) ^ m := by
          rcases hbij'.surjOn ⟨2 ^ m, Finset.mem_range.mpr (Nat.pow_lt_pow_right (by norm_num) hm),
            rfl⟩ with ⟨T, _, hT⟩
          have hex : ∃ j ∈ T, m ≤ j.1 := by
            by_contra hall; push Not at hall
            rcases hlt_pow T hall with ⟨k, hk, hTk⟩
            have : k = 2 ^ m := Nat.cast_injective (hTk.symm.trans hT); omega
          rcases hex with ⟨j, hjT, hjm⟩
          have h1 : c ⟨m, hm⟩ ≤ c j := hmono (show (⟨m, hm⟩ : Fin n) ≤ j from hjm)
          have h2 : c j ≤ ∑ t ∈ T, c t := Finset.single_le_sum (fun t _ ↦ hc_nonneg t) hjT
          have h3 : ∑ t ∈ T, c t = (2 : ℝ) ^ m := by simpa [allSubsetSums_apply] using hT
          linarith
        have hge : (2 : ℝ) ^ m ≤ c ⟨m, hm⟩ := by
          rcases hbij'.mapsTo (Set.mem_univ ({⟨m, hm⟩} : Finset (Fin n))) with ⟨k, _, hk⟩
          simp only [allSubsetSums_apply, Finset.sum_singleton] at hk
          have hk_ge : 2 ^ m ≤ k := by
            by_contra hlt; push Not at hlt
            rcases hattain k hlt with ⟨S, hS, hSc⟩
            have hEq : S = {⟨m, hm⟩} := hbij'.injOn (Set.mem_univ S) (Set.mem_univ _)
              (by simpa [allSubsetSums_apply, hk] using hSc)
            exact Nat.lt_irrefl m (hS ⟨m, hm⟩ (by simp [hEq]))
          rw [← hk]; exact_mod_cast hk_ge
        linarith
    exact ⟨σ, fun i ↦ hc_eq i.1 i.isLt⟩
  · rintro ⟨σ, hσ⟩
    rw [← allSubsetSums_comp_perm_bijOn b σ, show b ∘ σ = fun i : Fin n ↦ (2 : ℝ) ^ i.1 from
      funext hσ]
    exact binary_bijOn

/-- Permutation formulation of `subsetSums_eq_range_iff`. -/
theorem subsetSums_eq_range_iff_perm {n : ℕ} (b : Fin n → ℝ) :
    Set.BijOn (allSubsetSums b) Set.univ ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, b (σ i) = (2 : ℝ) ^ i.1 := by
  rw [subsetSums_eq_range_iff, range_powTwo_eq_univ_map n, multiset_map_eq_iff_perm]

/-! ### Shared Case 2 structural core (`b 0 ≠ 0`) -/

private theorem split_even_card_ge_four {m : ℕ} {T : Finset (Fin m)} (he : Even T.card)
    (h4 : 4 ≤ T.card) :
    ∃ (T₁ T₂ : Finset (Fin m)), Even T₁.card ∧ Even T₂.card ∧ T₁.Nonempty ∧ T₂.Nonempty ∧
      Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = T := by
  rcases Finset.card_pos.mp (show 0 < T.card by omega) with ⟨x, hx⟩
  rcases Finset.card_pos.mp (show 0 < (T.erase x).card by rw [Finset.card_erase_of_mem hx]; omega)
    with ⟨y, hy⟩
  have hsub : ({x, y} : Finset (Fin m)) ⊆ T := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (· ▸ hx) (· ▸ Finset.mem_of_mem_erase hy)
  have hc1 : ({x, y} : Finset (Fin m)).card = 2 :=
    Finset.card_pair (Finset.ne_of_mem_erase hy).symm
  have hc2 : (T \ {x, y}).card = T.card - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc1]
  refine ⟨{x, y}, T \ {x, y}, by rw [hc1]; exact ⟨1, rfl⟩,
    by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩, ⟨x, by simp⟩,
    Finset.card_pos.mp (by omega), Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub⟩

/-- Core rigidity lemma for monotone tuples with `b 0 ≠ 0` and injective `evenSubsetSums`. -/
theorem case2_core {m : ℕ} (hm : 3 ≤ m) (b : Fin m → ℝ) (hmono : Monotone b)
    (hb0 : b ⟨0, by omega⟩ ≠ 0) (hinj : Function.Injective (evenSubsetSums b))
    {c₁ c₂ : ℝ} (hc1 : 0 < c₁) (hc12 : c₁ < c₂)
    (h1_mem : ∃ S, evenSubsetSums b S = c₁) (h2_mem : ∃ S, evenSubsetSums b S = c₂)
    (h3_mem : ∃ S, evenSubsetSums b S = c₁ + c₂)
    (hmin1 : ∀ S, evenSubsetSums b S ≠ 0 → c₁ ≤ evenSubsetSums b S)
    (hmin2 : ∀ S, evenSubsetSums b S ≠ 0 → evenSubsetSums b S ≠ c₁ → c₂ ≤ evenSubsetSums b S)
    (hmin3 : ∀ S, evenSubsetSums b S ≠ 0 → evenSubsetSums b S ≠ c₁ → evenSubsetSums b S ≠ c₂ →
      c₁ + c₂ ≤ evenSubsetSums b S) :
    ∃ (hm4 : m = 4), b ⟨0, by omega⟩ + b ⟨1, by omega⟩ = c₁ ∧
      b ⟨0, by omega⟩ + b ⟨2, by omega⟩ = c₂ ∧ b ⟨0, by omega⟩ + b ⟨3, by omega⟩ = c₁ + c₂ := by
  have fne : ∀ {a d : ℕ} (ha : a < m) (hd : d < m), a ≠ d → (⟨a, ha⟩ : Fin m) ≠ ⟨d, hd⟩ :=
    fun _ _ h h' ↦ h (congrArg Fin.val h')
  let mkP : ∀ {a d : Fin m}, a ≠ d → {S : Finset (Fin m) // Even S.card} :=
    fun h ↦ ⟨{_, _}, by rw [Finset.card_pair h]; exact ⟨1, rfl⟩⟩
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩; let i2 : Fin m := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fne _ _ (by omega); have h02 : i0 ≠ i2 := fne _ _ (by omega)
  have h12 : i1 ≠ i2 := fne _ _ (by omega)
  have hne_zero : ∀ S : {S : Finset (Fin m) // Even S.card}, S.1.Nonempty →
      evenSubsetSums b S ≠ 0 := fun S hne hEq ↦
    hne.ne_empty (congrArg Subtype.val (hinj (by simpa using hEq : S.1.sum b =
      evenSubsetSums b ⟨∅, ⟨0, rfl⟩⟩)))
  have hge4_sum : ∀ S : {S : Finset (Fin m) // Even S.card}, 4 ≤ S.1.card →
      c₁ + c₂ ≤ evenSubsetSums b S := fun S h4 ↦ by
    rcases split_even_card_ge_four S.2 h4 with ⟨T₁, T₂, he1, he2, hne1, hne2, hdisj, hunion⟩
    let S₁ : {T : Finset (Fin m) // Even T.card} := ⟨T₁, he1⟩
    let S₂ : {T : Finset (Fin m) // Even T.card} := ⟨T₂, he2⟩
    have hsplit : evenSubsetSums b S = evenSubsetSums b S₁ + evenSubsetSums b S₂ := by
      simp only [evenSubsetSums_apply, S₁, S₂, ← hunion, Finset.sum_union hdisj]
    have hvne : evenSubsetSums b S₁ ≠ evenSubsetSums b S₂ := fun hEq ↦ by
      rcases hne1 with ⟨x, hx⟩; have hT : T₁ = T₂ := congrArg Subtype.val (hinj hEq)
      exact Finset.disjoint_left.mp hdisj hx (hT ▸ hx)
    have hv1 := hmin1 S₁ (hne_zero S₁ hne1); have hv2 := hmin1 S₂ (hne_zero S₂ hne2)
    rw [hsplit]; by_cases h1 : evenSubsetSums b S₁ = c₁
    · linarith [hmin2 S₂ (hne_zero S₂ hne2) (h1 ▸ hvne.symm)]
    · linarith [hmin2 S₁ (hne_zero S₁ hne1) h1]
  have hcard_two : ∀ S : {S : Finset (Fin m) // Even S.card}, S.1.Nonempty → S.1.card < 4 →
      ∃ i j : Fin m, i < j ∧ S.1 = {i, j} := fun S hne hlt4 ↦ by
    rcases S.2 with ⟨k, hk⟩; have hpos : 0 < S.1.card := Finset.card_pos.mpr hne
    rcases Finset.card_eq_two.mp (show S.1.card = 2 by omega) with ⟨a, c, hac, hEq⟩
    exact (lt_or_gt_of_ne hac).elim (fun h ↦ ⟨a, c, h, hEq⟩)
      (fun h ↦ ⟨c, a, h, by rw [hEq, Finset.pair_comm]⟩)
  have hne_of_pos : ∀ S : {S : Finset (Fin m) // Even S.card}, 0 < evenSubsetSums b S →
      S.1.Nonempty := fun S hpos ↦ by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    linarith [show evenSubsetSums b S = 0 by simp [evenSubsetSums_apply, he]]
  have latt_pair : ∀ S : {S : Finset (Fin m) // Even S.card},
      0 < evenSubsetSums b S → evenSubsetSums b S < c₁ + c₂ →
      ∃ i j : Fin m, i < j ∧ S.1 = {i, j} := fun S hpos hlt ↦ hcard_two S (hne_of_pos S hpos)
    (by by_contra hge; push Not at hge; linarith [hge4_sum S hge])
  have mkP_ne : ∀ {x y : Fin m} (hx : i0 ≠ x) (hy : i0 ≠ y), x ≠ y → mkP hx ≠ mkP hy :=
    fun {x y} hx hy hxy h ↦ by
      have : x ∈ (mkP hy).1 := by rw [← congrArg Subtype.val h]; simp [mkP]
      rcases (by simpa [mkP] using this : x = i0 ∨ x = y) with rfl | rfl
      · exact hx rfl
      · exact hxy rfl
  let P01 := mkP h01; let P02 := mkP h02
  have hb01 : b i0 + b i1 = c₁ := by
    rcases h1_mem with ⟨S, hS⟩; rcases latt_pair S (by linarith) (by linarith) with ⟨i, j, hij, hEq⟩
    have hsumS : evenSubsetSums b S = b i + b j := by
      simp [evenSubsetSums_apply, hEq, Finset.sum_pair hij.ne]
    have hge1 := hmin1 P01 (hne_zero P01 ⟨i0, by simp [P01, mkP]⟩)
    simp only [P01, mkP, evenSubsetSums_apply, Finset.sum_pair h01] at hge1
    linarith [hmono (show i0 ≤ i from Nat.zero_le _),
      hmono (show i1 ≤ j by change 1 ≤ j.1; have : i.1 < j.1 := hij; omega)]
  have hP01 : evenSubsetSums b P01 = c₁ := by
    simpa [P01, mkP, evenSubsetSums_apply, Finset.sum_pair h01] using hb01
  have hb02 : b i0 + b i2 = c₂ := by
    rcases h2_mem with ⟨S, hS⟩; rcases latt_pair S (by linarith) (by linarith) with ⟨i, j, hij, hEq⟩
    have hneP01 : S ≠ P01 := fun h ↦ by linarith [congrArg (evenSubsetSums b) h]
    have hj2 : i2 ≤ j := by
      change 2 ≤ j.1; by_contra hlt2; have hij' : i.1 < j.1 := hij
      have hi0 : i = i0 := Fin.ext (show i.1 = 0 by omega)
      have hj1 : j = i1 := Fin.ext (show j.1 = 1 by omega)
      exact hneP01 (Subtype.ext (by simp only [P01, mkP]; rw [hEq, hi0, hj1]))
    have hsumS : evenSubsetSums b S = b i + b j := by
      simp [evenSubsetSums_apply, hEq, Finset.sum_pair hij.ne]
    have hge2 := hmin2 P02 (hne_zero P02 ⟨i0, by simp [P02, mkP]⟩)
      (fun hEq ↦ mkP_ne h02 h01 h12.symm (hinj (hEq.trans hP01.symm)))
    simp only [P02, mkP, evenSubsetSums_apply, Finset.sum_pair h02] at hge2
    linarith [hmono (show i0 ≤ i from Nat.zero_le _), hmono hj2]
  have hP02 : evenSubsetSums b P02 = c₂ := by
    simpa [P02, mkP, evenSubsetSums_apply, Finset.sum_pair h02] using hb02
  rcases h3_mem with ⟨S3, hS3⟩
  have hS3_lt4 : S3.1.card < 4 := by
    by_contra hge; push Not at hge
    rcases split_even_card_ge_four S3.2 hge with ⟨T₁, T₂, he1, he2, hne1, hne2, hdisj, hunion⟩
    let S₁ : {T : Finset (Fin m) // Even T.card} := ⟨T₁, he1⟩
    let S₂ : {T : Finset (Fin m) // Even T.card} := ⟨T₂, he2⟩
    have hsplit : evenSubsetSums b S3 = evenSubsetSums b S₁ + evenSubsetSums b S₂ := by
      simp only [evenSubsetSums_apply, S₁, S₂, ← hunion, Finset.sum_union hdisj]
    have hv1 := hmin1 S₁ (hne_zero S₁ hne1); have hv2 := hmin1 S₂ (hne_zero S₂ hne2)
    have hcases : (S₁ = P01 ∧ S₂ = P02) ∨ (S₁ = P02 ∧ S₂ = P01) := by
      by_cases h1 : evenSubsetSums b S₁ = c₁
      · exact Or.inl ⟨hinj (h1.trans hP01.symm),
          hinj ((by linarith : evenSubsetSums b S₂ = c₂).trans hP02.symm)⟩
      · have := hmin2 S₁ (hne_zero S₁ hne1) h1
        exact Or.inr ⟨hinj ((by linarith : evenSubsetSums b S₁ = c₂).trans hP02.symm),
          hinj ((by linarith : evenSubsetSums b S₂ = c₁).trans hP01.symm)⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Finset.disjoint_left.mp hdisj
      (show i0 ∈ T₁ by rw [show T₁ = _ from congrArg Subtype.val h1]; simp [P01, P02, mkP])
      (show i0 ∈ T₂ by rw [show T₂ = _ from congrArg Subtype.val h2]; simp [P01, P02, mkP])
  rcases hcard_two S3 (hne_of_pos S3 (by linarith)) hS3_lt4 with ⟨i, j, hij, hS3eq⟩
  have hS3_sum : b i + b j = c₁ + c₂ := by
    simpa [evenSubsetSums_apply, hS3eq, Finset.sum_pair hij.ne] using hS3
  have hj3 : 3 ≤ j.1 := by
    by_contra hlt3; have hij' : i.1 < j.1 := hij
    rcases (show i.1 = 0 ∧ j.1 = 1 ∨ i.1 = 0 ∧ j.1 = 2 ∨ i.1 = 1 ∧ j.1 = 2 by omega) with
      ⟨hi0, hj1⟩ | ⟨hi0, hj2⟩ | ⟨hi1, hj2⟩
    · linarith [congrArg (evenSubsetSums b) (show S3 = P01 from Subtype.ext (by
        simp [hS3eq, P01, mkP, show i = i0 from Fin.ext hi0, show j = i1 from Fin.ext hj1]))]
    · linarith [congrArg (evenSubsetSums b) (show S3 = P02 from Subtype.ext (by
        simp [hS3eq, P02, mkP, show i = i0 from Fin.ext hi0, show j = i2 from Fin.ext hj2]))]
    · rw [show i = i1 from Fin.ext hi1, show j = i2 from Fin.ext hj2] at hS3_sum
      exact hb0 (by linarith)
  have hm4 : 4 ≤ m := by have := j.isLt; omega
  let i3 : Fin m := ⟨3, hm4⟩
  have h03 : i0 ≠ i3 := fne _ _ (by omega); have h13 : i1 ≠ i3 := fne _ _ (by omega)
  have h23 : i2 ≠ i3 := fne _ _ (by omega); let P03 := mkP h03
  have hb03 : b i0 + b i3 = c₁ + c₂ := by
    have hge3 := hmin3 P03 (hne_zero P03 ⟨i0, by simp [P03, mkP]⟩)
      (fun hEq ↦ mkP_ne h03 h01 h13.symm (hinj (hEq.trans hP01.symm)))
      (fun hEq ↦ mkP_ne h03 h02 h23.symm (hinj (hEq.trans hP02.symm)))
    simp only [P03, mkP, evenSubsetSums_apply, Finset.sum_pair h03] at hge3
    linarith [hmono (show i0 ≤ i from Nat.zero_le _), hmono (show i3 ≤ j from hj3)]
  have hm_eq : m = 4 := by
    by_contra hne4; have hm5 : 5 ≤ m := by omega
    let i4 : Fin m := ⟨4, hm5⟩
    have h34 : i3 ≠ i4 := fne _ _ (by omega); have h04 : i0 ≠ i4 := fne _ _ (by omega)
    have h14 : i1 ≠ i4 := fne _ _ (by omega); have h24 : i2 ≠ i4 := fne _ _ (by omega)
    let A := mkP h34
    have hc4 : ({i0, i1, i2, i4} : Finset (Fin m)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h04]),
        Finset.card_insert_of_notMem (by simp [h12, h14]), Finset.card_pair h24]
    let B : {S : Finset (Fin m) // Even S.card} := ⟨{i0, i1, i2, i4}, by rw [hc4]; exact ⟨2, rfl⟩⟩
    have hAB : A = B := hinj (by
      have hA : evenSubsetSums b A = b i3 + b i4 := by
        simp [A, mkP, evenSubsetSums_apply, Finset.sum_pair h34]
      have hB : evenSubsetSums b B = b i0 + b i1 + b i2 + b i4 := by
        simp only [B, evenSubsetSums_apply]
        rw [Finset.sum_insert (by simp [h01, h02, h04]),
          Finset.sum_insert (by simp [h12, h14]), Finset.sum_pair h24]; ring
      linarith)
    have hcA : A.1.card = 2 := Finset.card_pair h34
    have hcard_eq : A.1.card = B.1.card := congrArg (fun S ↦ S.1.card) hAB
    dsimp [B] at hcard_eq; omega
  exact ⟨hm_eq, hb01, hb02, hb03⟩

/-! ### Explicit evaluation of even-sized subset sums on `Fin 4` -/

/-- Explicit list of the `8` even-sized subset sums of a `4`-tuple `b : Fin 4 → ℝ`. -/
theorem evenSubsetSums_fin4_map (b : Fin 4 → ℝ) :
    (Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map (evenSubsetSums b) =
      Multiset.ofList [0, b 0 + b 1, b 0 + b 2, b 0 + b 3, b 1 + b 2, b 1 + b 3, b 2 + b 3,
        b 0 + b 1 + b 2 + b 3] := by
  have hval : (Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map Subtype.val =
      Multiset.ofList
        [(∅ : Finset (Fin 4)), {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, Finset.univ] := by
    decide
  rw [show (Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map (evenSubsetSums b) =
      ((Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map Subtype.val).map
        (fun S : Finset (Fin 4) ↦ ∑ i ∈ S, b i) by rw [Multiset.map_map]; rfl, hval]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Finset.sum_empty,
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Fin.sum_univ_four]

/-! ### Proposition `lem:even` and Lemma `lemma1` -/

/-- Case `n = 0` of Proposition `lem:even`: the single even-sized subset of `{b 0}` is `∅`,
whose sum is `0`, for every `b : Fin 1 → ℝ`. -/
theorem evenSubsetSums_eq_range_zero (b : Fin 1 → ℝ) :
    Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 0) : Set ℕ)) := by
  rw [bijOn_natRange_iff_multiset_map]
  have hu : (Finset.univ : Finset {S : Finset (Fin 1) // Even S.card}).val.map Subtype.val =
      Multiset.ofList [(∅ : Finset (Fin 1))] := by decide
  rw [show (Finset.univ : Finset {S : Finset (Fin 1) // Even S.card}).val.map (evenSubsetSums b) =
      ((Finset.univ : Finset {S : Finset (Fin 1) // Even S.card}).val.map Subtype.val).map
        (fun S ↦ ∑ i ∈ S, b i) by rw [Multiset.map_map]; rfl, hu,
    show (Finset.range (2 ^ 0)).val = Multiset.ofList [0] by decide]; simp

/-- Boundary counterexample at `n = 0` for the literal `n ≥ 0` statement of Lemma `lemma1`:
for `b 0 = 1`, the even-sized subset sums equal `{0}`, yet the entry multiset is `{1} ≠ {0}`. -/
theorem not_lemma1_zero :
    ∃ b : Fin 1 → ℝ,
      Set.BijOn (evenSubsetSums b) Set.univ
        ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 0) : Set ℕ)) ∧
      Finset.univ.val.map b ≠ (0 ::ₘ (Finset.range 0).val.map (fun k ↦ (2 : ℝ) ^ k)) := by
  refine ⟨fun _ ↦ (1 : ℝ), evenSubsetSums_eq_range_zero _, fun h ↦ ?_⟩
  have hmem : (1 : ℝ) ∈ (0 ::ₘ (Finset.range 0).val.map (fun k ↦ (2 : ℝ) ^ k)) :=
    h ▸ Multiset.mem_map.mpr ⟨(0 : Fin 1), Finset.mem_univ (0 : Fin 1), rfl⟩
  simp at hmem

/-- Case `n = 1` of Proposition `lem:even`: the even-sized subset sums of `{b 0, b 1}` equal
`{0, 1}` if and only if `b 0 + b 1 = 1`. -/
theorem evenSubsetSums_eq_range_one (b : Fin 2 → ℝ) :
    Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 1) : Set ℕ)) ↔ b 0 + b 1 = 1 := by
  rw [bijOn_natRange_iff_multiset_map]
  have hu : (Finset.univ : Finset {S : Finset (Fin 2) // Even S.card}).val.map Subtype.val =
      Multiset.ofList [(∅ : Finset (Fin 2)), Finset.univ] := by decide
  rw [show (Finset.univ : Finset {S : Finset (Fin 2) // Even S.card}).val.map (evenSubsetSums b) =
      ((Finset.univ : Finset {S : Finset (Fin 2) // Even S.card}).val.map Subtype.val).map
        (fun S ↦ ∑ i ∈ S, b i) by rw [Multiset.map_map]; rfl, hu,
    show (Finset.range (2 ^ 1)).val = Multiset.ofList [0, 1] by decide]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Finset.sum_empty, Fin.sum_univ_two,
    Nat.cast_zero, Nat.cast_one]
  exact ⟨fun h ↦ by
      linarith [show (0 : ℝ) + (b 0 + b 1) = 0 + 1 by simpa using congrArg Multiset.sum h],
    fun h ↦ by rw [h]⟩

private theorem evenSubsetSums_standard_bijOn (n : ℕ) :
    Set.BijOn (evenSubsetSums (Fin.cons (α := fun _ ↦ ℝ) 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1)))
      Set.univ ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) := by
  let b : Fin (n + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1)
  rw [← bijOn_comp_equiv (evenSubsetsEquiv n), show evenSubsetSums b ∘ evenSubsetsEquiv n =
    allSubsetSums (fun i : Fin n ↦ (2 : ℝ) ^ i.1) from
      funext fun T ↦ by simpa [b] using evenSubsetsEquiv_sum_of_zero b rfl T]
  exact binary_bijOn

private theorem evenSubsetSums_exceptional_three :
    Set.BijOn (evenSubsetSums ![-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2]) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 3) : Set ℕ)) := by
  rw [bijOn_natRange_iff_multiset_map, evenSubsetSums_fin4_map,
    show (Finset.range (2 ^ 3)).val = Multiset.ofList [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Multiset.map_coe, List.map_cons, List.map_nil]; norm_num

private theorem evenSubsetSums_ge_two_classification {n : ℕ} (hn : 2 ≤ n) (b : Fin (n + 1) → ℝ)
    (hbij : Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ))) :
    Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) ∨
      (n = 3 ∧ Finset.univ.val.map b = Multiset.ofList [-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2]) := by
  let σ := Tuple.sort b; have hmono : Monotone (b ∘ σ) := Tuple.monotone_sort b
  have hbij' : Set.BijOn (evenSubsetSums (b ∘ σ)) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) :=
    (evenSubsetSums_comp_perm_bijOn b σ _).mpr hbij
  set c := b ∘ σ
  have hmap_eq : Finset.univ.val.map b = Finset.univ.val.map c :=
    (multiset_map_eq_iff_perm b c).mpr ⟨σ, fun _ ↦ rfl⟩
  by_cases hc0 : c 0 = 0
  · left
    have hall : Set.BijOn (allSubsetSums (fun i : Fin n ↦ c i.succ)) Set.univ
        ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) := by
      rw [show allSubsetSums (fun i : Fin n ↦ c i.succ) = evenSubsetSums c ∘ evenSubsetsEquiv n
        from funext fun T ↦ (evenSubsetsEquiv_sum_of_zero c hc0 T).symm, bijOn_comp_equiv]
      exact hbij'
    rw [hmap_eq, fin_succ_univ_map, hc0]
    exact congrArg (0 ::ₘ ·) ((subsetSums_eq_range_iff (fun i : Fin n ↦ c i.succ)).mp hall)
  · right
    have hinj : Function.Injective (evenSubsetSums c) :=
      fun S₁ S₂ hEq ↦ hbij'.injOn (Set.mem_univ S₁) (Set.mem_univ S₂) hEq
    have h2n : 4 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    have hmem_nat : ∀ k : ℕ, k < 2 ^ n → ∃ S, evenSubsetSums c S = (k : ℝ) := fun k hk ↦ by
      rcases hbij'.surjOn ⟨k, Finset.mem_range.mpr hk, rfl⟩ with ⟨S, _, hS⟩; exact ⟨S, hS⟩
    have hval_nat : ∀ S, ∃ k : ℕ, k < 2 ^ n ∧ evenSubsetSums c S = (k : ℝ) := fun S ↦ by
      rcases hbij'.mapsTo (Set.mem_univ S) with ⟨k, hk, hS⟩
      exact ⟨k, Finset.mem_range.mp hk, hS.symm⟩
    have hcore := case2_core (m := n + 1) (by omega) c hmono hc0 hinj
      (c₁ := 1) (c₂ := 2) (by norm_num) (by norm_num)
      (by simpa using hmem_nat 1 (by omega)) (by simpa using hmem_nat 2 (by omega))
      (by rcases hmem_nat 3 (by omega) with ⟨S, hS⟩; exact ⟨S, by rw [hS]; norm_num⟩)
      (fun S h0 ↦ by
        rcases hval_nat S with ⟨k, _, hSk⟩; rw [hSk] at h0 ⊢
        exact_mod_cast (show 1 ≤ k by by_contra h; exact h0 (by simp [show k = 0 by omega])))
      (fun S h0 h1 ↦ by
        rcases hval_nat S with ⟨k, _, hSk⟩; rw [hSk] at h0 h1 ⊢
        exact_mod_cast (show 2 ≤ k by
          by_contra h; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp_all))
      (fun S h0 h1 h2 ↦ by
        rcases hval_nat S with ⟨k, _, hSk⟩; rw [hSk] at h0 h1 h2 ⊢
        exact_mod_cast (show 3 ≤ k by
          by_contra h
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp_all))
    rcases hcore with ⟨hn1, hb01, hb02, hb03⟩
    have hn3 : n = 3 := by omega
    subst hn3; refine ⟨rfl, ?_⟩
    have hc01 : c 0 + c 1 = 1 := hb01; have hc02 : c 0 + c 2 = 2 := hb02
    have hc03 : c 0 + c 3 = 3 := by linarith [show c 0 + c 3 = 1 + 2 from hb03]
    let P12 : {S : Finset (Fin 4) // Even S.card} :=
      ⟨{1, 2}, by rw [Finset.card_pair (by decide)]; exact ⟨1, rfl⟩⟩
    let PAll : {S : Finset (Fin 4) // Even S.card} := ⟨Finset.univ, ⟨2, rfl⟩⟩
    have hP12_val : evenSubsetSums c P12 = 3 - 2 * c 0 := by
      have : evenSubsetSums c P12 = c 1 + c 2 := by
        simp [P12, evenSubsetSums_apply, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      linarith
    have hAll_val : evenSubsetSums c PAll = 6 - 2 * c 0 := by
      have : evenSubsetSums c PAll = c 0 + c 1 + c 2 + c 3 := by
        change ∑ i : Fin 4, c i = _; rw [Fin.sum_univ_four]
      linarith
    have hP12_ge4 : 4 ≤ evenSubsetSums c P12 := by
      rcases hval_nat P12 with ⟨k, _, hk⟩; rw [hk]
      have hne0 : ∀ (j : Fin 4) (hj : (0 : Fin 4) ≠ j), evenSubsetSums c P12 ≠ c 0 + c j :=
        fun j hj hEq ↦ by
          let S : {S : Finset (Fin 4) // Even S.card} :=
            ⟨{0, j}, by rw [Finset.card_pair hj]; exact ⟨1, rfl⟩⟩
          have hEqS : evenSubsetSums c P12 = evenSubsetSums c S := by
            simpa [S, evenSubsetSums_apply, Finset.sum_pair hj] using hEq
          have : (0 : Fin 4) ∈ P12.1 := (congrArg Subtype.val (hinj hEqS)).symm ▸ (by simp [S])
          simp [P12] at this
      exact_mod_cast (show 4 ≤ k by
        by_contra hlt
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · exact absurd (congrArg (fun S ↦ (1 : Fin 4) ∈ S.1) (hinj (by rw [hk]; simp :
            evenSubsetSums c P12 = evenSubsetSums c ⟨∅, ⟨0, rfl⟩⟩))) (by simp [P12])
        · exact hne0 1 (by decide) (by rw [hk, hc01]; norm_num)
        · exact hne0 2 (by decide) (by rw [hk, hc02]; norm_num)
        · exact hne0 3 (by decide) (by rw [hk, hc03]; norm_num))
    have hAll_le7 : evenSubsetSums c PAll ≤ 7 := by
      rcases hval_nat PAll with ⟨k, hklt, hk⟩; rw [hk]; exact_mod_cast (show k ≤ 7 by omega)
    rw [hmap_eq, show (Finset.univ : Finset (Fin 4)).val = Multiset.ofList [0, 1, 2, 3] by decide]
    simp [show c 0 = -(1 / 2 : ℝ) by linarith, show c 1 = 3 / 2 by linarith,
      show c 2 = 5 / 2 by linarith, show c 3 = 7 / 2 by linarith]

/-- Case `n = 3` of Proposition `lem:even`: the `8` even-sized subset sums of `b : Fin 4 → ℝ`
equal `0, ..., 7` if and only if the multiset of entries of `b` is `{0, 1, 2, 4}` or
`{-1/2, 3/2, 5/2, 7/2}`. -/
theorem evenSubsetSums_eq_range_three (b : Fin 4 → ℝ) :
    Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 3) : Set ℕ)) ↔
      Finset.univ.val.map b = Multiset.ofList [(0 : ℝ), 1, 2, 4] ∨
        Finset.univ.val.map b = Multiset.ofList [-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2] := by
  have hstd : (0 ::ₘ (Finset.range 3).val.map (fun k ↦ (2 : ℝ) ^ k)) =
      Multiset.ofList [(0 : ℝ), 1, 2, 4] := by
    rw [show (Finset.range 3).val = Multiset.ofList [0, 1, 2] by decide]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil]; norm_num
  refine ⟨fun hbij ↦ (evenSubsetSums_ge_two_classification (by omega) b hbij).imp
    (hstd ▸ ·) And.right, ?_⟩
  rintro (h | h)
  · rcases (multiset_map_eq_iff_perm b _).mp
        (by rw [← zero_cons_powTwo_eq_univ_map 3, hstd]; exact h) with ⟨σ, hσ⟩
    rw [← evenSubsetSums_comp_perm_bijOn b σ, show b ∘ σ = _ from funext hσ]
    exact evenSubsetSums_standard_bijOn 3
  · rcases (multiset_map_eq_iff_perm b ![-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2]).mp
        (by rw [h, show (Finset.univ : Finset (Fin 4)).val = Multiset.ofList [0, 1, 2, 3] by decide]
            simp) with ⟨σ, hσ⟩
    rw [← evenSubsetSums_comp_perm_bijOn b σ, show b ∘ σ = _ from funext hσ]
    exact evenSubsetSums_exceptional_three

/-- Case `n = 2 ∨ 4 ≤ n` of Proposition `lem:even`: the `2 ^ n` even-sized subset sums of
`b : Fin (n + 1) → ℝ` equal `0, ..., 2 ^ n - 1` if and only if the entry multiset is
`{0, 1, 2, 4, ..., 2 ^ (n - 1)}`. -/
theorem evenSubsetSums_eq_range_two_or_ge_four {n : ℕ} (hn : n = 2 ∨ 4 ≤ n) (b : Fin (n + 1) → ℝ) :
    Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) ↔
      Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) :=
  ⟨fun hbij ↦ (evenSubsetSums_ge_two_classification (by omega) b hbij).resolve_right (by omega),
   fun hmap ↦ by
    rcases (multiset_map_eq_iff_perm b
        (Fin.cons (α := fun _ ↦ ℝ) 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1))).mp
        (by rw [hmap, zero_cons_powTwo_eq_univ_map n]) with ⟨σ, hσ⟩
    rw [← evenSubsetSums_comp_perm_bijOn b σ, show b ∘ σ = _ from funext hσ]
    exact evenSubsetSums_standard_bijOn n⟩

/-- Permutation formulation of `evenSubsetSums_eq_range_two_or_ge_four`. -/
theorem evenSubsetSums_eq_range_two_or_ge_four_iff_perm {n : ℕ} (hn : n = 2 ∨ 4 ≤ n)
    (b : Fin (n + 1) → ℝ) :
    Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) ↔
      ∃ σ : Equiv.Perm (Fin (n + 1)),
        b (σ 0) = 0 ∧ ∀ i : Fin n, b (σ i.succ) = (2 : ℝ) ^ i.1 := by
  rw [evenSubsetSums_eq_range_two_or_ge_four hn, zero_cons_powTwo_eq_univ_map n,
    multiset_map_eq_iff_perm]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, by simpa using hσ 0, fun i ↦ by simpa using hσ i.succ⟩,
    fun ⟨σ, h0, hs⟩ ↦ ⟨σ, fun k ↦ Fin.cases h0 hs k⟩⟩

/-- Lemma `lemma1` (for all even `n ≥ 2`): if the `2 ^ n` even-sized subset sums of
`b : Fin (n + 1) → ℝ` equal `0, ..., 2 ^ n - 1`, then the entry multiset is
`{0, 1, 2, 4, ..., 2 ^ (n - 1)}`. -/
theorem evenSubsetSums_eq_range_of_even_ge_two {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (b : Fin (n + 1) → ℝ)
    (hbij : Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ))) :
    Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) :=
  (evenSubsetSums_eq_range_two_or_ge_four (by rcases heven with ⟨k, rfl⟩; omega) b).mp hbij


end Papers.arxiv_2609_26762
