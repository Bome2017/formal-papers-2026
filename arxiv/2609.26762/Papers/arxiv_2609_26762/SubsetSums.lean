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

public import Papers.arxiv_2609_26762.EvenSubsetSums

/-!
# Odd-Translate Subset-Sum Classification and Characteristic Lifts

Formalization of Proposition `lem:odd`, Lemma `lemma2`, the literal display counterexample for
`lem:odd`(c), and Remark `rem:char0` (characteristic-zero field lifts, finite half-integer
candidate sets, positive-characteristic transfer for sufficiently large characteristic, and the
characteristic-`17` exception at `n = 4`) from Sections 3 and 4 of Manjul Bhargava's paper *The
existence and uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect
magic squares, cubes, and hypercubes* (`arXiv:2609.26762v2`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators

private theorem fin_succ_univ_map {n : ℕ} {α : Type*} (f : Fin (n + 1) → α) :
    (Finset.univ : Finset (Fin (n + 1))).val.map f =
      f 0 ::ₘ (Finset.univ : Finset (Fin n)).val.map (fun i ↦ f i.succ) := by
  rw [show (Finset.univ : Finset (Fin (n + 1))).val =
    0 ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ by
      simpa using congrArg Finset.val (Fin.univ_succ (n := n)),
    Multiset.map_cons, Multiset.map_map]; rfl

private theorem bijOn_comp_equiv {α β γ : Type*} (e : α ≃ β) (f : β → γ) (S : Set γ) :
    Set.BijOn (f ∘ e) Set.univ S ↔ Set.BijOn f Set.univ S :=
  ⟨fun h ↦ ⟨fun b _ ↦ by simpa using h.mapsTo (Set.mem_univ (e.symm b)),
      fun _ _ _ _ hEq ↦ e.symm.injective
        (h.injOn (Set.mem_univ _) (Set.mem_univ _) (by simpa using hEq)),
      fun _ hy ↦ by rcases h.surjOn hy with ⟨a, _, rfl⟩; exact ⟨e a, Set.mem_univ _, rfl⟩⟩,
   fun h ↦ ⟨fun a _ ↦ h.mapsTo (Set.mem_univ (e a)),
      fun _ _ _ _ hEq ↦ e.injective (h.injOn (Set.mem_univ _) (Set.mem_univ _) hEq),
      fun _ hy ↦ by rcases h.surjOn hy with ⟨b, _, rfl⟩; exact ⟨e.symm b, Set.mem_univ _, by simp⟩⟩⟩

/-! ### Block partitioning, sum identity, and Proposition `lem:odd` -/

private theorem odd_block_partition {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (A : Finset ℕ)
    (hdisj : Disjoint A (A.image (· + m)))
    (hunion : A ∪ A.image (· + m) = Finset.range (2 ^ n)) :
    (∀ k < 2 ^ n, k ∈ A ↔ Even (k / m)) ∧ m ∣ 2 ^ (n - 1) := by
  have hmem : ∀ k : ℕ, k < 2 ^ n → (k ∈ A ↔ Even (k / m)) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; have hku : k ∈ A ∪ A.image (· + m) := hunion ▸ Finset.mem_range.mpr hk
      by_cases hlt : k < m
      · have hnot : k ∉ A.image (· + m) := by
          simp only [Finset.mem_image, not_exists, not_and]; intro a _ ha; omega
        simp [(Finset.mem_union.mp hku).resolve_right hnot, Nat.div_eq_of_lt hlt]
      · have himg : k ∈ A.image (· + m) ↔ k - m ∈ A :=
          ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨a, ha, hEq⟩; exact (show a = k - m by
              omega) ▸ ha, fun h ↦ Finset.mem_image.mpr ⟨k - m, h, by omega⟩⟩
        have hnot_iff : k ∈ A ↔ k - m ∉ A := by
          rw [← himg]; exact ⟨fun hA hI ↦ Finset.disjoint_left.mp hdisj hA hI,
            fun hI ↦ (Finset.mem_union.mp hku).resolve_right hI⟩
        have hdiv : k / m = (k - m) / m + 1 := by
          rw [← Nat.add_div_right (k - m) (by omega : 0 < m), Nat.sub_add_cancel (by omega)]
        rw [hnot_iff, ih (k - m) (by omega) (by omega), hdiv]
        exact ⟨fun ho ↦ (Nat.not_even_iff_odd.mp ho).add_one, fun ⟨t, ht⟩ ⟨s, hs⟩ ↦ by omega⟩
  refine ⟨hmem, ?_⟩
  set q := 2 ^ n / m; set r := 2 ^ n % m
  have hqr : q * m + r = 2 ^ n := by rw [mul_comm]; exact Nat.div_add_mod (2 ^ n) m
  have hrlt : r < m := Nat.mod_lt (2 ^ n) (by omega)
  have hsub_img : ∀ k ∈ A, k + m < 2 ^ n := fun k hk ↦
    Finset.mem_range.mp (hunion ▸ Finset.mem_union_right A (Finset.mem_image_of_mem _ hk))
  by_cases hq : Even q
  · have hr0 : r = 0 := by
      by_contra hrpos
      have := hsub_img (q * m) ((hmem (q * m) (by omega)).mpr (by
        rw [Nat.mul_div_cancel q (by omega)]; exact hq)); omega
    rcases hq with ⟨t, ht⟩
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
    exact ⟨t, by have : q * m = 2 * (m * t) := (by rw [ht]; ring); omega⟩
  · rcases Nat.not_even_iff_odd.mp hq with ⟨t, ht⟩
    have hqr' : 2 * t * m + m + r = 2 ^ n := by rw [← hqr, ht]; ring
    have hk_div : (2 * t * m + r) / m = 2 * t := by
      rw [show 2 * t * m + r = m * (2 * t) + r by ring,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrlt, add_zero]
    have := hsub_img (2 * t * m + r) ((hmem _ (by omega)).mpr (by rw [hk_div]; exact ⟨t, by omega⟩))
    omega

private theorem sum_evenSubsetSums {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℝ) :
    ∑ S : {S : Finset (Fin n) // Even S.card}, evenSubsetSums b S =
      (2 : ℝ) ^ (n - 2) * ∑ i : Fin n, b i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hcount0 : (Finset.univ.filter fun S : {S : Finset (Fin (m + 2)) // Even S.card} ↦
      (0 : Fin (m + 2)) ∈ S.1).card = 2 ^ m := by
    let e := evenSubsetsEquiv (m + 1)
    have hiff : ∀ T : Finset (Fin (m + 1)), (0 : Fin (m + 2)) ∈ (e T).1 ↔ ¬ Even T.card :=
      fun T ↦ mem_zero_evenSubsetsEquiv T
    rw [Finset.card_bij (t := Finset.univ.filter fun T : Finset (Fin (m + 1)) ↦ ¬ Even T.card)
      (fun S _ ↦ e.symm S)
      (fun S hS ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
                     exact (hiff (e.symm S)).mp (by simpa using hS))
      (fun _ _ _ _ hEq ↦ e.symm.injective hEq)
      (fun T hT ↦ ⟨e T, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
                           exact (hiff T).mpr hT, by simp⟩)]
    have hpart : (Finset.univ.filter fun T : Finset (Fin (m + 1)) ↦ Even T.card).card +
        (Finset.univ.filter fun T : Finset (Fin (m + 1)) ↦ ¬ Even T.card).card = 2 ^ (m + 1) := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h h' ↦ h' h),
        show (Finset.univ.filter fun T : Finset (Fin (m + 1)) ↦ Even T.card) ∪
          (Finset.univ.filter fun T : Finset (Fin (m + 1)) ↦ ¬ Even T.card) = Finset.univ by
            ext T; simp [Nat.even_or_odd]]; simp
    have hev : (Finset.univ.filter fun T : Finset (Fin (m + 1)) ↦ Even T.card).card = 2 ^ m := by
      rw [← evenSubsets_def]; exact card_evenSubsets m
    rw [pow_succ] at hpart; omega
  have hcount : ∀ i : Fin (m + 2), (Finset.univ.filter fun S :
      {S : Finset (Fin (m + 2)) // Even S.card} ↦ i ∈ S.1).card = 2 ^ m := fun i ↦ by
    rw [← hcount0]; let e := evenSubsetPermEquiv (Equiv.swap (0 : Fin (m + 2)) i)
    refine Finset.card_bij (fun S _ ↦ e S)
      (fun S hS ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, e,
          evenSubsetPermEquiv_val, Finset.mem_map, Equiv.coe_toEmbedding] at hS ⊢
                     exact ⟨i, hS, Equiv.swap_apply_right 0 i⟩)
      (fun _ _ _ _ hEq ↦ e.injective hEq)
      (fun S hS ↦ ⟨e.symm S, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, e,
          evenSubsetPermEquiv_symm_val, Finset.mem_map, Equiv.coe_toEmbedding,
          Equiv.symm_swap] at hS ⊢; exact ⟨0, hS, Equiv.swap_apply_left 0 i⟩, by simp⟩)
  calc ∑ S : {S : Finset (Fin (m + 2)) // Even S.card}, evenSubsetSums b S
      = ∑ S : {S : Finset (Fin (m + 2)) // Even S.card},
          ∑ i : Fin (m + 2), if i ∈ S.1 then b i else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by simp [evenSubsetSums_apply]
    _ = ∑ i : Fin (m + 2), ∑ S : {S : Finset (Fin (m + 2)) // Even S.card},
          if i ∈ S.1 then b i else 0 := Finset.sum_comm
    _ = ∑ i : Fin (m + 2), (2 : ℝ) ^ m * b i := Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount i]; norm_cast
    _ = (2 : ℝ) ^ (m + 2 - 2) * ∑ i : Fin (m + 2), b i := by rw [← Finset.mul_sum]; simp

private theorem oddTranslateSums_sum_eq {n : ℕ} (hn : 2 ≤ n) (b₀ : ℝ) (b : Fin n → ℝ)
    (hbij : Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ))) :
    ∑ i : Fin n, b i = (2 : ℝ) ^ n - 1 - b₀ := by
  have hsum_range : ∑ k ∈ Finset.range (2 ^ n), (k : ℝ) =
      (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n - 1) := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ)
      (Finset.sum_range_id_mul_two (2 ^ n) |>.symm ▸ (by rw [mul_comm] :
        2 * ∑ k ∈ Finset.range (2 ^ n), k = (∑ k ∈ Finset.range (2 ^ n), k) * 2))
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num)), Nat.cast_one] at hcast
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ, mul_comm]
    linarith [show (2 : ℝ) * ((2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n - 1)) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) by rw [hpow]; ring]
  have hbij_sum : ∑ p : Bool × {S : Finset (Fin n) // Even S.card}, oddTranslateSums b₀ b p =
      ∑ k ∈ Finset.range (2 ^ n), (k : ℝ) :=
    congrArg Multiset.sum
      ((bijOn_natRange_iff_multiset_map (oddTranslateSums b₀ b) (2 ^ n)).mp hbij)
  have hlhs : ∑ p : Bool × {S : Finset (Fin n) // Even S.card}, oddTranslateSums b₀ b p =
      (2 : ℝ) ^ (n - 1) * (b₀ + ∑ i : Fin n, b i) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [oddTranslateSums_apply, ↓reduceIte, Bool.false_eq_true, zero_add,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card {S : Finset (Fin n) // Even S.card} = 2 ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; simpa using card_evenSubsetType k
    have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
    rw [hcard, show ∑ S : {S : Finset (Fin n) // Even S.card}, ∑ i ∈ S.1, b i =
      (2 : ℝ) ^ (n - 2) * ∑ i : Fin n, b i from by
        simpa only [evenSubsetSums_apply] using sum_evenSubsetSums hn b]
    push_cast; rw [hpow]; ring
  linarith [mul_left_cancel₀ (pow_ne_zero (n - 1) (by norm_num : (2 : ℝ) ≠ 0))
    (show (2 : ℝ) ^ (n - 1) * (b₀ + ∑ i : Fin n, b i) =
      (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n - 1) by linarith)]

/-- Case `n = 1` of Proposition `lem:odd`: `C ∪ (b₀ + C) = {0, 1}` if and only if `b₀ = 1`
(with `b 0` arbitrary). -/
theorem oddTranslateSums_eq_range_one (b₀ : ℝ) (b : Fin 1 → ℝ) :
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 1) : Set ℕ)) ↔ b₀ = 1 := by
  rw [bijOn_natRange_iff_multiset_map]
  have hu : (Finset.univ : Finset (Bool × {S : Finset (Fin 1) // Even S.card})).val.map
      (fun p ↦ (p.1, p.2.1)) = Multiset.ofList [(false, ∅), (true, ∅)] := by decide
  rw [show (Finset.univ : Finset (Bool × {S : Finset (Fin 1) // Even S.card})).val.map
        (oddTranslateSums b₀ b) = ((Finset.univ : Finset (Bool ×
        {S : Finset (Fin 1) // Even S.card})).val.map (fun p ↦ (p.1, p.2.1))).map
        (fun q : Bool × Finset (Fin 1) ↦ (if q.1 then b₀ else 0) + ∑ i ∈ q.2, b i) by
      rw [Multiset.map_map]; congr 1; funext p; exact oddTranslateSums_apply b₀ b p, hu,
    show (Finset.range (2 ^ 1)).val = Multiset.ofList [0, 1] by decide]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_empty, add_zero, Nat.cast_zero, Nat.cast_one]
  exact ⟨fun h ↦ by linarith [show (0 : ℝ) + b₀ = 0 + 1 by simpa using congrArg Multiset.sum h],
    fun h ↦ by rw [h]⟩

/-- Case `n = 2` of Proposition `lem:odd`: `C ∪ (b₀ + C) = {0, 1, 2, 3}` if and only if
`b₀ ∈ {1, 2}` and `b 0 + b 1 = 3 - b₀`. -/
theorem oddTranslateSums_eq_range_two (b₀ : ℝ) (b : Fin 2 → ℝ) :
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 2) : Set ℕ)) ↔
      (b₀ = 1 ∨ b₀ = 2) ∧ b 0 + b 1 = 3 - b₀ := by
  rw [bijOn_natRange_iff_multiset_map]
  have hu : (Finset.univ : Finset (Bool × {S : Finset (Fin 2) // Even S.card})).val.map
      (fun p ↦ (p.1, p.2.1)) =
      Multiset.ofList [(false, ∅), (false, Finset.univ), (true, ∅), (true, Finset.univ)] := by
    decide
  rw [show (Finset.univ : Finset (Bool × {S : Finset (Fin 2) // Even S.card})).val.map
        (oddTranslateSums b₀ b) = ((Finset.univ : Finset (Bool ×
        {S : Finset (Fin 2) // Even S.card})).val.map (fun p ↦ (p.1, p.2.1))).map
        (fun q : Bool × Finset (Fin 2) ↦ (if q.1 then b₀ else 0) + ∑ i ∈ q.2, b i) by
      rw [Multiset.map_map]; congr 1; funext p; exact oddTranslateSums_apply b₀ b p, hu,
    show (Finset.range (2 ^ 2)).val = Multiset.ofList [0, 1, 2, 3] by decide]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_empty, add_zero, zero_add, Fin.sum_univ_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  set s := b 0 + b 1; constructor
  · intro hm
    have hm' : Multiset.ofList [s, b₀, b₀ + s] = Multiset.ofList [(1 : ℝ), 2, 3] :=
      (Multiset.cons_inj_right (0 : ℝ)).mp (by simpa only [← Multiset.cons_coe] using hm)
    have hsum : s + b₀ + (b₀ + s) = 1 + 2 + 3 := by
      have := congrArg Multiset.sum hm'; simp at this; linarith
    have hb0_mem : b₀ ∈ Multiset.ofList [(1 : ℝ), 2, 3] := by rw [← hm']; simp
    have hs_mem : s ∈ Multiset.ofList [(1 : ℝ), 2, 3] := by rw [← hm']; simp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hb0_mem hs_mem
    rcases hb0_mem with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by linarith⟩
    · exact ⟨Or.inr rfl, by linarith⟩
    · rcases hs_mem with h | h | h <;> linarith
  · rintro ⟨rfl | rfl, hs⟩
    · rw [show s = 2 by linarith]; norm_num; exact List.Perm.swap 1 2 [3]
    · rw [show s = 1 by linarith]; norm_num

private def oddZeroEquiv (m : ℕ) :
    Bool × {S : Finset (Fin (m + 1)) // Even S.card} ≃ Finset (Fin (m + 1)) where
  toFun p := if p.1 then insert 0 (((evenSubsetsEquiv m).symm p.2).map (Fin.succEmb m))
    else ((evenSubsetsEquiv m).symm p.2).map (Fin.succEmb m)
  invFun T := (decide ((0 : Fin (m + 1)) ∈ T),
    evenSubsetsEquiv m (Finset.univ.filter fun i : Fin m ↦ i.succ ∈ T))
  left_inv := fun ⟨flag, S⟩ ↦ by
    have hfilt : (Finset.univ.filter fun i : Fin m ↦
        i.succ ∈ (if flag then insert 0 (((evenSubsetsEquiv m).symm S).map (Fin.succEmb m))
          else ((evenSubsetsEquiv m).symm S).map (Fin.succEmb m))) =
        (evenSubsetsEquiv m).symm S := by ext i; cases flag <;> simp
    ext; · cases flag <;> simp
    · dsimp only; rw [hfilt, Equiv.apply_symm_apply]
  right_inv T := by
    dsimp only
    have hpre : (Finset.univ.filter fun i : Fin m ↦ i.succ ∈ T).map (Fin.succEmb m) =
        T.erase 0 := by ext k; refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
    rw [Equiv.symm_apply_apply, hpre]
    by_cases h0 : (0 : Fin (m + 1)) ∈ T <;> simp [h0, Finset.erase_eq_of_notMem]

private theorem oddTranslateSums_comp_zeroEquiv {m : ℕ} (b₀ : ℝ) (c : Fin (m + 1) → ℝ)
    (hc0 : c 0 = 0) :
    oddTranslateSums b₀ c =
      allSubsetSums (Fin.cons (α := fun _ ↦ ℝ) b₀ (fun i : Fin m ↦ c i.succ)) ∘
        oddZeroEquiv m := by
  funext ⟨flag, S⟩
  have hev : ∑ i ∈ S.1, c i = ∑ i ∈ (evenSubsetsEquiv m).symm S, c i.succ := by
    simpa [evenSubsetSums_apply, allSubsetSums_apply] using
      evenSubsetsEquiv_sum_of_zero c hc0 ((evenSubsetsEquiv m).symm S)
  simp only [oddTranslateSums_apply, Function.comp_apply, allSubsetSums_apply, oddZeroEquiv,
    Equiv.coe_fn_mk, hev]
  cases flag
  · simp
  · simp only [↓reduceIte]; rw [Finset.sum_insert (by simp), Finset.sum_map]; simp

private theorem oddTranslateSums_standard_bijOn {n : ℕ} (hn : 1 ≤ n) (b₀ : ℝ) (b : Fin n → ℝ)
    (hb0 : b₀ ≠ 0)
    (hmap : b₀ ::ₘ Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k)) :
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Multiset.mem_map.mp
      ((Multiset.mem_cons.mp (by rw [hmap]; simp)).resolve_left hb0.symm) with ⟨i₀, _, hi₀⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  rw [← oddTranslateSums_comp_perm_bijOn b₀ b σ]; set c := b ∘ σ
  have hc0 : c 0 = 0 := by simp [c, σ, hi₀]
  rw [oddTranslateSums_comp_zeroEquiv b₀ c hc0, bijOn_comp_equiv, subsetSums_eq_range_iff,
    fin_succ_univ_map]
  have hcmap : Finset.univ.val.map c = Finset.univ.val.map b :=
    ((multiset_map_eq_iff_perm b c).mpr ⟨σ, fun _ ↦ rfl⟩).symm
  have hcons_c : Finset.univ.val.map c = 0 ::ₘ Finset.univ.val.map (fun i : Fin m ↦ c i.succ) := by
    rw [fin_succ_univ_map, hc0]
  exact (Multiset.cons_inj_right (0 : ℝ)).mp (by
    simpa [Fin.cons_zero, Fin.cons_succ] using
      (by rw [Multiset.cons_swap, ← hcons_c, hcmap, hmap] :
        0 ::ₘ b₀ ::ₘ Finset.univ.val.map (fun i : Fin m ↦ c i.succ) =
          0 ::ₘ (Finset.range (m + 1)).val.map (fun k ↦ (2 : ℝ) ^ k)))

private theorem real_perm_of_nat {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    Multiset.ofList (l₁.map (Nat.cast : ℕ → ℝ)) = Multiset.ofList (l₂.map (Nat.cast : ℕ → ℝ)) :=
  Multiset.coe_eq_coe.mpr (h.map _)

private theorem oddTranslateSums_fin4_map (b₀ : ℝ) (b : Fin 4 → ℝ) :
    (Finset.univ : Finset (Bool × {S : Finset (Fin 4) // Even S.card})).val.map
      (oddTranslateSums b₀ b) =
      (Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map (evenSubsetSums b) +
      ((Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map
        (evenSubsetSums b)).map (b₀ + ·) := by
  let ef : {S : Finset (Fin 4) // Even S.card} ↪ Bool × {S : Finset (Fin 4) // Even S.card} :=
    ⟨Prod.mk false, fun _ _ h ↦ congrArg Prod.snd h⟩
  let et : {S : Finset (Fin 4) // Even S.card} ↪ Bool × {S : Finset (Fin 4) // Even S.card} :=
    ⟨Prod.mk true, fun _ _ h ↦ congrArg Prod.snd h⟩
  have hdisj : Disjoint (Finset.univ.map ef) (Finset.univ.map et) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ hf ht ↦ by
      rcases Finset.mem_map.mp hf with ⟨_, _, hf⟩; rcases Finset.mem_map.mp ht with ⟨_, _, ht⟩
      exact Bool.false_ne_true ((congrArg Prod.fst hf).trans (congrArg Prod.fst ht).symm)
  have hu : (Finset.univ : Finset (Bool × {S : Finset (Fin 4) // Even S.card})) =
      (Finset.univ.map ef).disjUnion (Finset.univ.map et) hdisj := by
    ext ⟨flag, S⟩
    simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_map, true_and, true_iff]
    cases flag
    · exact Or.inl ⟨S, rfl⟩
    · exact Or.inr ⟨S, rfl⟩
  rw [show (Finset.univ : Finset (Bool × {S : Finset (Fin 4) // Even S.card})).val =
      (Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map (Prod.mk false) +
      (Finset.univ : Finset {S : Finset (Fin 4) // Even S.card}).val.map (Prod.mk true) by
    rw [hu]; change (Finset.univ.map ef).val + (Finset.univ.map et).val = _
    rw [Finset.map_val, Finset.map_val]; rfl,
    Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  refine congrArg₂ (· + ·) (congrArg (fun f ↦ Multiset.map f _) (funext fun S ↦ by simp))
    (congrArg (fun f ↦ Multiset.map f _) (funext fun S ↦ by simp))

private theorem oddTranslateSums_exceptional_four_bijOn (b₀ : ℝ) (b : Fin 4 → ℝ)
    (h : (b₀ = 1 ∧ b = ![-1, 3, 5, 7]) ∨ (b₀ = 2 ∧ b = ![-(3 / 2), 5 / 2, 11 / 2, 13 / 2]) ∨
      (b₀ = 4 ∧ b = ![-(5 / 2), 7 / 2, 9 / 2, 11 / 2]) ∨
      (b₀ = 8 ∧ b = ![-(1 / 2), 3 / 2, 5 / 2, 7 / 2])) :
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 4) : Set ℕ)) := by
  rw [bijOn_natRange_iff_multiset_map, oddTranslateSums_fin4_map, evenSubsetSums_fin4_map,
    show (Finset.range (2 ^ 4)).val =
      Multiset.ofList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide]
  have hp16 : ∀ l : List ℕ, l.Perm [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] →
      Multiset.ofList (l.map (Nat.cast : ℕ → ℝ)) =
        Multiset.ofList [(0 : ℝ), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] :=
    fun l hl ↦ by simpa using real_perm_of_nat hl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Multiset.map_coe, List.map_cons, List.map_nil, Multiset.coe_add, List.cons_append,
      List.nil_append]; norm_num)
  · simpa using hp16 [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15] (by decide)
  · simpa using hp16 [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15] (by decide)
  · simpa using hp16 [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15] (by decide)

private theorem oddTranslateSums_ge_three_classification {n : ℕ} (hn : 3 ≤ n) (b₀ : ℝ)
    (b : Fin n → ℝ)
    (hbij : Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ))) :
    (b₀ ≠ 0 ∧ b₀ ::ₘ Finset.univ.val.map b =
        0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k)) ∨
      (n = 4 ∧
        ((b₀ = 1 ∧ Finset.univ.val.map b = Multiset.ofList [(-1 : ℝ), 3, 5, 7]) ∨
         (b₀ = 2 ∧ Finset.univ.val.map b =
            Multiset.ofList [-(3 / 2 : ℝ), 5 / 2, 11 / 2, 13 / 2]) ∨
         (b₀ = 4 ∧ Finset.univ.val.map b =
            Multiset.ofList [-(5 / 2 : ℝ), 7 / 2, 9 / 2, 11 / 2]) ∨
         (b₀ = 8 ∧ Finset.univ.val.map b =
            Multiset.ofList [-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2]))) := by
  let σ := Tuple.sort b; have hmono : Monotone (b ∘ σ) := Tuple.monotone_sort b
  have hbij' : Set.BijOn (oddTranslateSums b₀ (b ∘ σ)) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) :=
    (oddTranslateSums_comp_perm_bijOn b₀ b σ _).mpr hbij
  set c := b ∘ σ
  have hmap_eq : Finset.univ.val.map b = Finset.univ.val.map c :=
    (multiset_map_eq_iff_perm b c).mpr ⟨σ, fun _ ↦ rfl⟩
  have hb0_ne : b₀ ≠ 0 := fun h0 ↦ Bool.false_ne_true (congrArg Prod.fst
    (hbij'.injOn (Set.mem_univ (false, ⟨∅, ⟨0, rfl⟩⟩)) (Set.mem_univ (true, ⟨∅, ⟨0, rfl⟩⟩))
      (by simp [h0])))
  by_cases hc0 : c ⟨0, by omega⟩ = 0
  · left; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hc0' : c 0 = 0 := hc0
    rw [oddTranslateSums_comp_zeroEquiv b₀ c hc0', bijOn_comp_equiv,
      subsetSums_eq_range_iff, fin_succ_univ_map] at hbij'
    simp only [Fin.cons_zero, Fin.cons_succ] at hbij'
    exact ⟨hb0_ne, by rw [hmap_eq, fin_succ_univ_map, hc0', Multiset.cons_swap, hbij']⟩
  · right; classical
    have hnat_ev : ∀ S : {S : Finset (Fin n) // Even S.card},
        ∃ k : ℕ, k < 2 ^ n ∧ evenSubsetSums c S = (k : ℝ) := fun S ↦ by
      rcases hbij'.mapsTo (Set.mem_univ (false, S)) with ⟨k, hk, hSk⟩
      exact ⟨k, Finset.mem_range.mp hk, by simpa using hSk.symm⟩
    let natOf : {S : Finset (Fin n) // Even S.card} → ℕ := fun S ↦ Classical.choose (hnat_ev S)
    have hnatOf_spec : ∀ S, natOf S < 2 ^ n ∧ evenSubsetSums c S = (natOf S : ℝ) :=
      fun S ↦ Classical.choose_spec (hnat_ev S)
    rcases hbij'.mapsTo (Set.mem_univ (true, ⟨∅, ⟨0, rfl⟩⟩)) with ⟨m, _, hm_eq⟩
    have hb0_m : b₀ = (m : ℝ) := by simpa using hm_eq.symm
    have hm1 : 1 ≤ m := by by_contra h0; exact hb0_ne (by rw [hb0_m, show m = 0 by omega]; simp)
    let A : Finset ℕ := Finset.univ.image natOf
    have hA_iff : ∀ k : ℕ, k ∈ A ↔ ∃ S, evenSubsetSums c S = (k : ℝ) := fun k ↦ by
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨S, hS⟩ ↦ ⟨S, by rw [(hnatOf_spec S).2, hS]⟩,
        fun ⟨S, hS⟩ ↦ ⟨S, Nat.cast_injective ((hnatOf_spec S).2.symm.trans hS)⟩⟩
    have hdisj : Disjoint A (A.image (· + m)) := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rcases (hA_iff k).mp hk1 with ⟨S₁, hS1⟩
      rcases Finset.mem_image.mp hk2 with ⟨a, ha, rfl⟩
      rcases (hA_iff a).mp ha with ⟨S₂, hS2⟩
      have hEq : oddTranslateSums b₀ c (false, S₁) = oddTranslateSums b₀ c (true, S₂) := by
        simp only [oddTranslateSums_apply, Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [← evenSubsetSums_apply, hS1, ← evenSubsetSums_apply, hS2, hb0_m]; push_cast; ring
      exact Bool.false_ne_true
        (congrArg Prod.fst (hbij'.injOn (Set.mem_univ _) (Set.mem_univ _) hEq))
    have hunion : A ∪ A.image (· + m) = Finset.range (2 ^ n) := by
      ext k; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]; constructor
      · rintro (hk | ⟨a, ha, rfl⟩)
        · rcases Finset.mem_image.mp hk with ⟨S, _, rfl⟩; exact (hnatOf_spec S).1
        · rcases (hA_iff a).mp ha with ⟨S, hS⟩
          rcases hbij'.mapsTo (Set.mem_univ (true, S)) with ⟨k', hk', hk'eq⟩
          have : k' = a + m := Nat.cast_injective (R := ℝ) (by
            have : (k' : ℝ) = b₀ + evenSubsetSums c S := by simpa using hk'eq
            rw [this, hb0_m, hS]; push_cast; ring)
          exact this ▸ Finset.mem_range.mp hk'
      · intro hk
        rcases hbij'.surjOn ⟨k, Finset.mem_range.mpr hk, rfl⟩ with ⟨⟨flag, S⟩, _, hEq⟩
        cases flag
        · exact Or.inl ((hA_iff k).mpr ⟨S, by simpa using hEq⟩)
        · refine Or.inr ⟨natOf S, (hA_iff (natOf S)).mpr ⟨S, (hnatOf_spec S).2⟩, ?_⟩
          exact Nat.cast_injective (R := ℝ) (by
            have h1 : b₀ + evenSubsetSums c S = (k : ℝ) := by simpa using hEq
            rw [hb0_m, (hnatOf_spec S).2] at h1; push_cast; linarith)
    rcases odd_block_partition (by omega) hm1 A hdisj hunion with ⟨hA_even, hdvd⟩
    have hm_ne3 : m ≠ 3 := by
      rintro rfl; have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd; omega
    have h2n : 8 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    have hinj_ev : Function.Injective (evenSubsetSums c) := fun S₁ S₂ hEq ↦ congrArg Prod.snd
      (hbij'.injOn (Set.mem_univ (false, S₁)) (Set.mem_univ (false, S₂)) (by simpa using hEq))
    have hex_c12 : ∃ (k₁ k₂ : ℕ),
        ((m = 1 ∧ k₁ = 2 ∧ k₂ = 4) ∨ (m = 2 ∧ k₁ = 1 ∧ k₂ = 4) ∨ (4 ≤ m ∧ k₁ = 1 ∧ k₂ = 2)) ∧
        0 < k₁ ∧ k₁ < k₂ ∧ k₁ ∈ A ∧ k₂ ∈ A ∧ k₁ + k₂ ∈ A ∧
        (∀ k ∈ A, k ≠ 0 → k₁ ≤ k) ∧ (∀ k ∈ A, k ≠ 0 → k ≠ k₁ → k₂ ≤ k) ∧
        (∀ k ∈ A, k ≠ 0 → k ≠ k₁ → k ≠ k₂ → k₁ + k₂ ≤ k) := by
      have hA_lt : ∀ k ∈ A, k < 2 ^ n := fun k hk ↦
        Finset.mem_range.mp (hunion ▸ Finset.mem_union_left _ hk)
      rcases (show m = 1 ∨ m = 2 ∨ 4 ≤ m by omega) with rfl | rfl | hm4
      · have hEv : ∀ k ∈ A, Even k := fun k hk ↦ by simpa using (hA_even k (hA_lt k hk)).mp hk
        exact ⟨2, 4, Or.inl ⟨rfl, rfl, rfl⟩, by omega, by omega,
          (hA_even 2 (by omega)).mpr (by decide), (hA_even 4 (by omega)).mpr (by decide),
          (hA_even 6 (by omega)).mpr (by decide),
          fun k hk _ ↦ by rcases hEv k hk with ⟨t, ht⟩; omega,
          fun k hk _ _ ↦ by rcases hEv k hk with ⟨t, ht⟩; omega,
          fun k hk _ _ _ ↦ by rcases hEv k hk with ⟨t, ht⟩; omega⟩
      · have hno : ∀ k ∈ A, k ≠ 2 ∧ k ≠ 3 := fun k hk ↦ by
          have he := (hA_even k (hA_lt k hk)).mp hk
          exact ⟨fun h ↦ absurd (h ▸ he) (by decide), fun h ↦ absurd (h ▸ he) (by decide)⟩
        exact ⟨1, 4, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by omega, by omega,
          (hA_even 1 (by omega)).mpr (by decide), (hA_even 4 (by omega)).mpr (by decide),
          (hA_even 5 (by omega)).mpr (by decide), fun _ _ _ ↦ by omega,
          fun k hk _ _ ↦ by have := hno k hk; omega, fun k hk _ _ _ ↦ by have := hno k hk; omega⟩
      · exact ⟨1, 2, Or.inr (Or.inr ⟨hm4, rfl, rfl⟩), by omega, by omega,
          (hA_even 1 (by omega)).mpr (by rw [Nat.div_eq_of_lt (by omega)]; exact ⟨0, rfl⟩),
          (hA_even 2 (by omega)).mpr (by rw [Nat.div_eq_of_lt (by omega)]; exact ⟨0, rfl⟩),
          (hA_even 3 (by omega)).mpr (by rw [Nat.div_eq_of_lt (by omega)]; exact ⟨0, rfl⟩),
          fun _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega, fun _ _ _ _ _ ↦ by omega⟩
    rcases hex_c12 with ⟨k₁, k₂, hm_case, hk1, hk12, h1A, h2A, h3A, hmin1, hmin2, hmin3⟩
    have hcore := case2_core hn c hmono hc0 hinj_ev (c₁ := (k₁ : ℝ)) (c₂ := (k₂ : ℝ))
      (by exact_mod_cast hk1) (by exact_mod_cast hk12) ((hA_iff k₁).mp h1A) ((hA_iff k₂).mp h2A)
      (by rcases (hA_iff (k₁ + k₂)).mp h3A with ⟨S, hS⟩; exact ⟨S, by rw [hS]; push_cast; rfl⟩)
      (fun S h0 ↦ by
        rw [(hnatOf_spec S).2] at h0 ⊢
        exact_mod_cast hmin1 _ ((hA_iff _).mpr ⟨S, (hnatOf_spec S).2⟩) (fun h ↦ h0 (by simp [h])))
      (fun S h0 h1 ↦ by
        rw [(hnatOf_spec S).2] at h0 h1 ⊢
        exact_mod_cast hmin2 _ ((hA_iff _).mpr ⟨S, (hnatOf_spec S).2⟩)
          (fun h ↦ h0 (by simp [h])) (fun h ↦ h1 (by simp [h])))
      (fun S h0 h1 h2 ↦ by
        rw [(hnatOf_spec S).2] at h0 h1 h2 ⊢
        exact_mod_cast hmin3 _ ((hA_iff _).mpr ⟨S, (hnatOf_spec S).2⟩)
          (fun h ↦ h0 (by simp [h])) (fun h ↦ h1 (by simp [h])) (fun h ↦ h2 (by simp [h])))
    rcases hcore with ⟨hn4, hc01, hc02, hc03⟩; subst hn4
    have hsum4 : c 0 + c 1 + c 2 + c 3 = 15 - b₀ := by
      have h := oddTranslateSums_sum_eq (by omega) b₀ c hbij'; rw [Fin.sum_univ_four] at h; linarith
    have hc01' : c 0 + c 1 = (k₁ : ℝ) := hc01; have hc02' : c 0 + c 2 = (k₂ : ℝ) := hc02
    have hc03' : c 0 + c 3 = (k₁ : ℝ) + (k₂ : ℝ) := hc03
    refine ⟨rfl, ?_⟩
    rw [hmap_eq, show (Finset.univ : Finset (Fin 4)).val = Multiset.ofList [0, 1, 2, 3] by decide]
    rcases hm_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hm4, rfl, rfl⟩
    · left; have hb1 : b₀ = 1 := by simpa using hb0_m
      norm_num at hc01' hc02' hc03'
      exact ⟨hb1, by simp [show c 0 = -1 by linarith, show c 1 = 3 by linarith,
        show c 2 = 5 by linarith, show c 3 = 7 by linarith]⟩
    · right; left; have hb2 : b₀ = 2 := by simpa using hb0_m
      norm_num at hc01' hc02' hc03'
      exact ⟨hb2, by simp [show c 0 = -(3 / 2 : ℝ) by linarith, show c 1 = 5 / 2 by linarith,
        show c 2 = 11 / 2 by linarith, show c 3 = 13 / 2 by linarith]⟩
    · have hd8 : m ∣ 8 := by simpa using hdvd
      have hle8 : m ≤ 8 := Nat.le_of_dvd (by omega) hd8
      rcases (show m = 4 ∨ m = 8 by
        rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with
          rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr rfl |
          norm_num at hd8)) with rfl | rfl
      · right; right; left; have hb4 : b₀ = 4 := by simpa using hb0_m
        norm_num at hc01' hc02' hc03'
        exact ⟨hb4, by simp [show c 0 = -(5 / 2 : ℝ) by linarith, show c 1 = 7 / 2 by linarith,
          show c 2 = 9 / 2 by linarith, show c 3 = 11 / 2 by linarith]⟩
      · right; right; right; have hb8 : b₀ = 8 := by simpa using hb0_m
        norm_num at hc01' hc02' hc03'
        exact ⟨hb8, by simp [show c 0 = -(1 / 2 : ℝ) by linarith, show c 1 = 3 / 2 by linarith,
          show c 2 = 5 / 2 by linarith, show c 3 = 7 / 2 by linarith]⟩

/-- Case `n = 4` of Proposition `lem:odd` (explicit Table 1 form): `C ∪ (b₀ + C) = {0, ..., 15}`
iff either `(b₀, b)` is a standard solution with `b₀ ∈ {1, 2, 4, 8}`, or `(b₀, b)` is one of the
four exceptional rows in Table 1. -/
theorem oddTranslateSums_eq_range_four_table (b₀ : ℝ) (b : Fin 4 → ℝ) :
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 4) : Set ℕ)) ↔
      (b₀ ≠ 0 ∧ b₀ ::ₘ Finset.univ.val.map b = Multiset.ofList [(0 : ℝ), 1, 2, 4, 8]) ∨
      (b₀ = 1 ∧ Finset.univ.val.map b = Multiset.ofList [(-1 : ℝ), 3, 5, 7]) ∨
      (b₀ = 2 ∧ Finset.univ.val.map b = Multiset.ofList [-(3 / 2 : ℝ), 5 / 2, 11 / 2, 13 / 2]) ∨
      (b₀ = 4 ∧ Finset.univ.val.map b = Multiset.ofList [-(5 / 2 : ℝ), 7 / 2, 9 / 2, 11 / 2]) ∨
      (b₀ = 8 ∧ Finset.univ.val.map b = Multiset.ofList [-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2]) := by
  have hstd4 : (0 ::ₘ (Finset.range 4).val.map (fun k ↦ (2 : ℝ) ^ k)) =
      Multiset.ofList [(0 : ℝ), 1, 2, 4, 8] := by
    rw [show (Finset.range 4).val = Multiset.ofList [0, 1, 2, 3] by decide]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil]; norm_num
  have hfin4 : (Finset.univ : Finset (Fin 4)).val = Multiset.ofList [0, 1, 2, 3] := by decide
  have hperm_row : ∀ (a₀ : ℝ) (v : Fin 4 → ℝ), Finset.univ.val.map b = Finset.univ.val.map v →
      Set.BijOn (oddTranslateSums a₀ v) Set.univ
        ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 4) : Set ℕ)) →
      Set.BijOn (oddTranslateSums a₀ b) Set.univ
        ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 4) : Set ℕ)) := fun a₀ v hmv hv ↦ by
    rcases (multiset_map_eq_iff_perm b v).mp hmv with ⟨σ, hσ⟩
    rw [← oddTranslateSums_comp_perm_bijOn a₀ b σ, show b ∘ σ = v from funext hσ]; exact hv
  refine ⟨fun hbij ↦ (oddTranslateSums_ge_three_classification (by omega) b₀ b hbij).imp
    (fun ⟨hb0, hm⟩ ↦ ⟨hb0, hstd4 ▸ hm⟩) And.right, ?_⟩
  rintro (⟨hb0, hmap⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact oddTranslateSums_standard_bijOn (by omega) b₀ b hb0 (hstd4.symm ▸ hmap)
  · exact hperm_row 1 ![-1, 3, 5, 7] (by rw [h, hfin4]; simp)
      (oddTranslateSums_exceptional_four_bijOn 1 _ (Or.inl ⟨rfl, rfl⟩))
  · exact hperm_row 2 ![-(3 / 2), 5 / 2, 11 / 2, 13 / 2] (by rw [h, hfin4]; simp)
      (oddTranslateSums_exceptional_four_bijOn 2 _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact hperm_row 4 ![-(5 / 2), 7 / 2, 9 / 2, 11 / 2] (by rw [h, hfin4]; simp)
      (oddTranslateSums_exceptional_four_bijOn 4 _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact hperm_row 8 ![-(1 / 2), 3 / 2, 5 / 2, 7 / 2] (by rw [h, hfin4]; simp)
      (oddTranslateSums_exceptional_four_bijOn 8 _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-- Case `n = 4` of Proposition `lem:odd` (corrected reflection formulation):
`C ∪ (b₀ + C) = {0, ..., 15}` iff `b₀ ∈ {1, 2, 4, 8}` and either `b` is the standard set
`{0} ∪ ({1, 2, 4, 8} \ {b₀})` or its reflection under `c ↦ (15 - b₀) / 2 - c`. -/
theorem oddTranslateSums_eq_range_four (b₀ : ℝ) (b : Fin 4 → ℝ) :
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 4) : Set ℕ)) ↔
      b₀ ∈ ({1, 2, 4, 8} : Set ℝ) ∧
        (b₀ ::ₘ Finset.univ.val.map b = Multiset.ofList [(0 : ℝ), 1, 2, 4, 8] ∨
         b₀ ::ₘ (Finset.univ.val.map b).map (fun x ↦ (15 - b₀) / 2 - x) =
           Multiset.ofList [(0 : ℝ), 1, 2, 4, 8]) := by
  rw [oddTranslateSums_eq_range_four_table]
  have hrefl_solve : ∀ (a : ℝ) (l : List ℝ),
      a ::ₘ (Finset.univ.val.map b).map (fun x ↦ (15 - a) / 2 - x) =
        Multiset.ofList [(0 : ℝ), 1, 2, 4, 8] →
      a ::ₘ Multiset.ofList l = Multiset.ofList [(0 : ℝ), 1, 2, 4, 8] →
      Finset.univ.val.map b = (Multiset.ofList l).map (fun x ↦ (15 - a) / 2 - x) :=
    fun a l hrefl hal ↦ by
      have h1 := congrArg (Multiset.map (fun x : ℝ ↦ (15 - a) / 2 - x))
        ((Multiset.cons_inj_right a).mp (hrefl.trans hal.symm))
      rw [Multiset.map_map, show ((fun x : ℝ ↦ (15 - a) / 2 - x) ∘ fun x ↦ (15 - a) / 2 - x) = id
        by funext x; dsimp; ring] at h1
      simpa using h1
  have hp5 : ∀ l : List ℕ, l.Perm [0, 1, 2, 4, 8] →
      Multiset.ofList (l.map (Nat.cast : ℕ → ℝ)) = Multiset.ofList [(0 : ℝ), 1, 2, 4, 8] :=
    fun l hl ↦ by simpa using real_perm_of_nat hl
  constructor
  · rintro (⟨hb0, hmap⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · have hm : b₀ ∈ Multiset.ofList [(0 : ℝ), 1, 2, 4, 8] := by rw [← hmap]; simp
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · exact absurd h hb0
      all_goals exact ⟨by simp [h], Or.inl hmap⟩
    all_goals
      refine ⟨by simp, Or.inr ?_⟩; rw [h]
      simp only [Multiset.map_coe, List.map_cons, List.map_nil]; norm_num
    · simpa using hp5 [1, 8, 4, 2, 0] (by decide)
    · simpa using hp5 [2, 8, 4, 1, 0] (by decide)
    · simpa using hp5 [4, 8, 2, 1, 0] (by decide)
    · simpa using hp5 [8, 4, 2, 1, 0] (by decide)
  · rintro ⟨hb0_mem, hstd | hrefl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb0_mem
      exact Or.inl ⟨by rcases hb0_mem with rfl | rfl | rfl | rfl <;> norm_num, hstd⟩
    · right; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb0_mem
      rcases hb0_mem with rfl | rfl | rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        rw [hrefl_solve 1 [0, 2, 4, 8] hrefl (by simpa using hp5 [1, 0, 2, 4, 8] (by decide))]
        simp only [Multiset.map_coe, List.map_cons, List.map_nil]; norm_num
        exact List.reverse_perm [(-1 : ℝ), 3, 5, 7]
      · right; left; refine ⟨rfl, ?_⟩
        rw [hrefl_solve 2 [0, 1, 4, 8] hrefl (by simpa using hp5 [2, 0, 1, 4, 8] (by decide))]
        simp only [Multiset.map_coe, List.map_cons, List.map_nil]; norm_num
        exact List.reverse_perm [-(3 / 2 : ℝ), 5 / 2, 11 / 2, 13 / 2]
      · right; right; left; refine ⟨rfl, ?_⟩
        rw [hrefl_solve 4 [0, 1, 2, 8] hrefl (by simpa using hp5 [4, 0, 1, 2, 8] (by decide))]
        simp only [Multiset.map_coe, List.map_cons, List.map_nil]; norm_num
        exact List.reverse_perm [-(5 / 2 : ℝ), 7 / 2, 9 / 2, 11 / 2]
      · right; right; right; refine ⟨rfl, ?_⟩
        rw [hrefl_solve 8 [0, 1, 2, 4] hrefl (by simpa using hp5 [8, 0, 1, 2, 4] (by decide))]
        simp only [Multiset.map_coe, List.map_cons, List.map_nil]; norm_num
        exact List.reverse_perm [-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2]

/-- Counterexample to the literal self-referential display in Proposition `lem:odd`(c):
for `b₀ = 8` and `b = ![-1/2, 3/2, 5/2, 7/2]`, `oddTranslateSums b₀ b` is a bijection onto
`{0, ..., 15}`, yet `{(15 - b₀)/2, (15 - b₀)/2 - b 0, (15 - b₀)/2 - b 1, (15 - b₀)/2 - b 2}`
equals `{7/2, 4, 2, 1} ≠ {-1/2, 3/2, 5/2, 7/2}`. -/
theorem erratum_lem_odd_c_literal :
    let b₀ : ℝ := 8
    let b : Fin 4 → ℝ := ![-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2]
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ 4) : Set ℕ)) ∧
    ({(15 - b₀) / 2, (15 - b₀) / 2 - b 0, (15 - b₀) / 2 - b 1, (15 - b₀) / 2 - b 2} : Set ℝ) ≠
      ({b 0, b 1, b 2, b 3} : Set ℝ) := by
  dsimp only
  refine ⟨oddTranslateSums_exceptional_four_bijOn 8 _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), ?_⟩
  intro hEq
  have hmem : (4 : ℝ) ∈ ({(15 - (8 : ℝ)) / 2, (15 - 8) / 2 - -(1 / 2),
      (15 - 8) / 2 - 3 / 2, (15 - 8) / 2 - 5 / 2} : Set ℝ) := by right; left; norm_num
  have hmem' : (4 : ℝ) ∈ ({-(1 / 2 : ℝ), 3 / 2, 5 / 2, 7 / 2} : Set ℝ) := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      using hEq ▸ hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'; norm_num at hmem'

/-- Case `n = 3 ∨ 5 ≤ n` of Proposition `lem:odd`: `C ∪ (b₀ + C) = {0, ..., 2 ^ n - 1}` iff
`b₀ ≠ 0` and `{b₀, b 0, ..., b (n - 1)} = {0, 1, 2, 4, ..., 2 ^ (n - 1)}`. -/
theorem oddTranslateSums_eq_range_three_or_ge_five {n : ℕ} (hn : n = 3 ∨ 5 ≤ n)
    (b₀ : ℝ) (b : Fin n → ℝ) :
    Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) ↔
      b₀ ≠ 0 ∧ b₀ ::ₘ Finset.univ.val.map b =
        0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) :=
  ⟨fun hbij ↦ (oddTranslateSums_ge_three_classification (by omega) b₀ b hbij).resolve_right
      (fun h ↦ by omega),
   fun ⟨hb0, hmap⟩ ↦ oddTranslateSums_standard_bijOn (by omega) b₀ b hb0 hmap⟩

/-- Lemma `lemma2`: for odd `n ≥ 3`, if `C ∪ (b₀ + C) = {0, ..., 2 ^ n - 1}`, then `b₀ ≠ 0`
and `{b₀, b 0, ..., b (n - 1)} = {0, 1, 2, 4, ..., 2 ^ (n - 1)}`. -/
theorem oddTranslateSums_eq_range_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (b₀ : ℝ) (b : Fin n → ℝ)
    (hbij : Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ))) :
    b₀ ≠ 0 ∧ b₀ ::ₘ Finset.univ.val.map b =
      0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) :=
  (oddTranslateSums_eq_range_three_or_ge_five (by rcases hodd with ⟨k, rfl⟩; omega) b₀ b).mp hbij

/-! ### Remark `rem:char0`: lift to arbitrary characteristic-zero fields -/

private theorem exists_rat_pullback_of_pair_sums {F : Type*} [Field F] [CharZero F]
    {m : ℕ} (hm : 3 ≤ m) (b : Fin m → F)
    (hpair : ∀ i j : Fin m, i ≠ j → ∃ k : ℕ, b i + b j = (k : F)) :
    ∃ q : Fin m → ℚ, ∀ i : Fin m, (q i : F) = b i := by
  have hex : ∀ i : Fin m, ∃ q : ℚ, (q : F) = b i := fun i ↦ by
    have hcard : 1 < (Finset.univ.erase i : Finset (Fin m)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.one_lt_card.mp hcard with ⟨j, hj, k, hk, hjk⟩
    rcases hpair i j (Finset.mem_erase.mp hj).1.symm with ⟨p, hp⟩
    rcases hpair i k (Finset.mem_erase.mp hk).1.symm with ⟨r, hr⟩
    rcases hpair j k hjk with ⟨s, hs⟩
    refine ⟨((p : ℚ) + (r : ℚ) - (s : ℚ)) / 2, ?_⟩
    push_cast; apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
    have : (2 : F) * (((p : F) + (r : F) - (s : F)) / 2) = (p : F) + (r : F) - (s : F) := by
      field_simp
    rw [this, ← hp, ← hr, ← hs]; ring
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩

private theorem map_ratCast_range {R : Type*} [Field R] (m : ℕ) :
    ((Finset.range m).val.map (Nat.cast : ℕ → ℚ)).map (Rat.cast : ℚ → R) =
      (Finset.range m).val.map (Nat.cast : ℕ → R) := by
  rw [Multiset.map_map]; exact Multiset.map_congr rfl fun k _ ↦ by simp

private theorem map_ratCast_powTwo {R : Type*} [Field R] (n : ℕ) :
    (0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℚ) ^ k)).map (Rat.cast : ℚ → R) =
      0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : R) ^ k) := by
  rw [Multiset.map_cons, Rat.cast_zero, Multiset.map_map]
  exact congrArg (0 ::ₘ ·) (Multiset.map_congr rfl fun k _ ↦ by simp)

/-- Remark `rem:char0` (even case): Lemma `lemma1` holds over any field `F` of characteristic `0`
for all even `n ≥ 2`. -/
theorem evenSubsetSums_eq_range_of_even_ge_two_charZero {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (b : Fin (n + 1) → F)
    (hbij : Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → F) '' (Finset.range (2 ^ n) : Set ℕ))) :
    Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : F) ^ k) := by
  rcases exists_rat_pullback_of_pair_sums (by omega) b (fun i j hij ↦ by
    rcases hbij.mapsTo (Set.mem_univ ⟨{i, j}, by rw [Finset.card_pair hij]; exact ⟨1, rfl⟩⟩) with
      ⟨k, _, hk⟩
    exact ⟨k, by simpa [evenSubsetSums_apply, Finset.sum_pair hij] using hk.symm⟩) with ⟨q, hq⟩
  have hbij_q : Finset.univ.val.map (evenSubsetSums q) =
      (Finset.range (2 ^ n)).val.map (Nat.cast : ℕ → ℚ) := by
    apply Multiset.map_injective (f := (Rat.cast : ℚ → F)) Rat.cast_injective
    rw [map_ratCast_range, Multiset.map_map, show (Rat.cast : ℚ → F) ∘ evenSubsetSums q =
      evenSubsetSums b from funext fun S ↦ by simp [evenSubsetSums_apply, ← hq]]
    exact (bijOn_natRange_iff_multiset_map (evenSubsetSums b) (2 ^ n)).mp hbij
  have hbij_r : Set.BijOn (evenSubsetSums (fun i ↦ (q i : ℝ))) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) := by
    rw [bijOn_natRange_iff_multiset_map]
    have hmap := congrArg (Multiset.map (Rat.cast : ℚ → ℝ)) hbij_q
    rwa [map_ratCast_range, Multiset.map_map, show (Rat.cast : ℚ → ℝ) ∘ evenSubsetSums q =
      evenSubsetSums (fun i ↦ (q i : ℝ)) from funext fun S ↦ by simp [evenSubsetSums_apply]] at hmap
  have hq_map : Finset.univ.val.map q = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℚ) ^ k) := by
    apply Multiset.map_injective (f := (Rat.cast : ℚ → ℝ)) Rat.cast_injective
    rw [map_ratCast_powTwo, Multiset.map_map]
    exact evenSubsetSums_eq_range_of_even_ge_two heven hn (fun i ↦ (q i : ℝ)) hbij_r
  have hcast := congrArg (Multiset.map (Rat.cast : ℚ → F)) hq_map
  rwa [map_ratCast_powTwo, Multiset.map_map, show (Rat.cast : ℚ → F) ∘ q = b from funext hq]
    at hcast

/-- Remark `rem:char0` (odd case): Lemma `lemma2` holds over any field `F` of characteristic `0`
for all odd `n ≥ 3`. -/
theorem oddTranslateSums_eq_range_of_odd_charZero {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (b₀ : F) (b : Fin n → F)
    (hbij : Set.BijOn (oddTranslateSums b₀ b) Set.univ
      ((Nat.cast : ℕ → F) '' (Finset.range (2 ^ n) : Set ℕ))) :
    b₀ ≠ 0 ∧ b₀ ::ₘ Finset.univ.val.map b =
      0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : F) ^ k) := by
  rcases exists_rat_pullback_of_pair_sums (by omega) b (fun i j hij ↦ by
    rcases hbij.mapsTo
        (Set.mem_univ (false, ⟨{i, j}, by rw [Finset.card_pair hij]; exact ⟨1, rfl⟩⟩)) with
      ⟨k, _, hk⟩
    exact ⟨k, by simpa [oddTranslateSums_apply, Finset.sum_pair hij] using hk.symm⟩) with ⟨q, hq⟩
  rcases hbij.mapsTo (Set.mem_univ (true, ⟨∅, ⟨0, rfl⟩⟩)) with ⟨m, _, hm⟩
  have hb0_q : ((m : ℚ) : F) = b₀ := by simpa using hm
  have hbij_q : Finset.univ.val.map (oddTranslateSums (m : ℚ) q) =
      (Finset.range (2 ^ n)).val.map (Nat.cast : ℕ → ℚ) := by
    apply Multiset.map_injective (f := (Rat.cast : ℚ → F)) Rat.cast_injective
    rw [map_ratCast_range, Multiset.map_map, show (Rat.cast : ℚ → F) ∘ oddTranslateSums (m : ℚ) q =
      oddTranslateSums b₀ b from funext fun ⟨flag, S⟩ ↦ by
        cases flag <;> simp [oddTranslateSums_apply, ← hq, hb0_q]]
    exact (bijOn_natRange_iff_multiset_map (oddTranslateSums b₀ b) (2 ^ n)).mp hbij
  have hbij_r : Set.BijOn (oddTranslateSums ((m : ℚ) : ℝ) (fun i ↦ (q i : ℝ))) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) := by
    rw [bijOn_natRange_iff_multiset_map]
    have hmap := congrArg (Multiset.map (Rat.cast : ℚ → ℝ)) hbij_q
    rwa [map_ratCast_range, Multiset.map_map, show (Rat.cast : ℚ → ℝ) ∘ oddTranslateSums (m : ℚ) q =
      oddTranslateSums ((m : ℚ) : ℝ) (fun i ↦ (q i : ℝ)) from funext fun ⟨flag, S⟩ ↦ by
        cases flag <;> simp [oddTranslateSums_apply]] at hmap
  rcases oddTranslateSums_eq_range_of_odd hodd hn ((m : ℚ) : ℝ) (fun i ↦ (q i : ℝ)) hbij_r with
    ⟨hm_ne_r, hr⟩
  have hq_map : (m : ℚ) ::ₘ Finset.univ.val.map q =
      0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℚ) ^ k) := by
    apply Multiset.map_injective (f := (Rat.cast : ℚ → ℝ)) Rat.cast_injective
    rw [map_ratCast_powTwo, Multiset.map_cons, Multiset.map_map]; exact hr
  refine ⟨fun h0 ↦ hm_ne_r (by
      have hm0 : (m : ℚ) = 0 := Rat.cast_injective (α := F) (by rw [hb0_q, h0, Rat.cast_zero])
      simp [hm0]), ?_⟩
  have hcast := congrArg (Multiset.map (Rat.cast : ℚ → F)) hq_map
  rwa [map_ratCast_powTwo, Multiset.map_cons, hb0_q, Multiset.map_map,
    show (Rat.cast : ℚ → F) ∘ q = b from funext hq] at hcast

/-! ### Remark `rem:char0` (second paragraph): finite candidates and large-characteristic lifts -/

private theorem int_eq_zero_of_cast_eq_zero {F : Type*} [Field F] {d : ℤ}
    (hd : (d : F) = 0) (hchar : ringChar F = 0 ∨ d.natAbs < ringChar F) : d = 0 := by
  have hnat : ((d.natAbs : ℕ) : F) = 0 := by
    rcases Int.natAbs_eq d with h | h
    · rw [← Int.cast_natCast, ← h]; exact hd
    · have hneg : ((d.natAbs : ℕ) : ℤ) = -d := by omega
      rw [← Int.cast_natCast, hneg, Int.cast_neg, hd, neg_zero]
  have hdvd : ringChar F ∣ d.natAbs := ringChar.dvd hnat
  have h0 : d.natAbs = 0 :=
    hchar.elim (fun h ↦ by rwa [h, zero_dvd_iff] at hdvd) (Nat.eq_zero_of_dvd_of_lt hdvd)
  exact Int.natAbs_eq_zero.mp h0

private theorem two_ne_zero_of_large_char {F : Type*} [Field F] {N : ℕ} (hN : 2 ≤ N)
    (hchar : ringChar F = 0 ∨ N < ringChar F) : (2 : F) ≠ 0 := by
  intro h2
  have : (2 : ℤ) = 0 :=
    int_eq_zero_of_cast_eq_zero (by simpa using h2) (hchar.imp id fun h ↦ by omega)
  omega

private theorem natCast_injOn_range_of_large_char {F : Type*} [Field F] {M N : ℕ}
    (hMN : M ≤ N) (hchar : ringChar F = 0 ∨ N < ringChar F) :
    Set.InjOn (Nat.cast : ℕ → F) (Finset.range M : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hd : (((a : ℤ) - (b : ℤ) : ℤ) : F) = 0 := by simp [hab]
  have h0 : (a : ℤ) - (b : ℤ) = 0 :=
    int_eq_zero_of_cast_eq_zero hd (hchar.imp id fun h ↦ by omega)
  omega

private theorem exists_int_double_pullback_of_pair_sums {F : Type*} [Field F] {m M : ℕ}
    (hm : 3 ≤ m) (b : Fin m → F)
    (hpair : ∀ i j : Fin m, i ≠ j → ∃ k : ℕ, k < M ∧ b i + b j = (k : F)) :
    ∃ z : Fin m → ℤ, (∀ i, (z i : F) = 2 * b i) ∧ ∀ i, -(M : ℤ) < z i ∧ z i < 2 * (M : ℤ) := by
  have hex : ∀ i : Fin m, ∃ z : ℤ, (z : F) = 2 * b i ∧ -(M : ℤ) < z ∧ z < 2 * (M : ℤ) :=
    fun i ↦ by
      have hcard : 1 < (Finset.univ.erase i : Finset (Fin m)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.one_lt_card.mp hcard with ⟨j, hj, k, hk, hjk⟩
      rcases hpair i j (Finset.mem_erase.mp hj).1.symm with ⟨p, hpM, hp⟩
      rcases hpair i k (Finset.mem_erase.mp hk).1.symm with ⟨r, hrM, hr⟩
      rcases hpair j k hjk with ⟨s, hsM, hs⟩
      refine ⟨(p : ℤ) + (r : ℤ) - (s : ℤ), ?_, by omega, by omega⟩
      push_cast; rw [← hp, ← hr, ← hs]; ring
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ (Classical.choose_spec (hex i)).1,
    fun i ↦ (Classical.choose_spec (hex i)).2⟩

private theorem mem_intBox {M : ℕ} {z : ℤ} (hlo : -(M : ℤ) < z) (hhi : z < 2 * (M : ℤ)) :
    z ∈ (Finset.range (3 * M)).image (fun k : ℕ ↦ (k : ℤ) - (M : ℤ)) :=
  Finset.mem_image.mpr ⟨(z + M).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private theorem nat_lift_bijOn {α F : Type*} [Field F] {M N : ℕ} (hMN : M ≤ N)
    (hchar : ringChar F = 0 ∨ N < ringChar F) {f : α → F}
    (hbij : Set.BijOn f Set.univ ((Nat.cast : ℕ → F) '' (Finset.range M : Set ℕ))) :
    ∃ g : α → ℕ, Set.BijOn g Set.univ (Finset.range M : Set ℕ) ∧ ∀ a, (g a : F) = f a := by
  classical
  have hinj := natCast_injOn_range_of_large_char hMN hchar
  have hex : ∀ a : α, ∃ k : ℕ, k < M ∧ (k : F) = f a := fun a ↦ by
    rcases hbij.mapsTo (Set.mem_univ a) with ⟨k, hk, hkf⟩
    exact ⟨k, Finset.mem_range.mp hk, hkf⟩
  let g : α → ℕ := fun a ↦ Classical.choose (hex a)
  have hg : ∀ a, g a < M ∧ (g a : F) = f a := fun a ↦ Classical.choose_spec (hex a)
  refine ⟨g, ⟨fun a _ ↦ Finset.mem_range.mpr (hg a).1,
    fun a₁ _ a₂ _ hEq ↦ hbij.injOn (Set.mem_univ a₁) (Set.mem_univ a₂)
      (by rw [← (hg a₁).2, ← (hg a₂).2, hEq]),
    fun k hk ↦ ?_⟩, fun a ↦ (hg a).2⟩
  rcases hbij.surjOn ⟨k, hk, rfl⟩ with ⟨a, _, ha⟩
  exact ⟨a, Set.mem_univ a, hinj (Finset.mem_range.mpr (hg a).1) hk ((hg a).2.trans ha)⟩

private theorem bijOn_natCast_real_of_nat {α : Type*} {M : ℕ} {g : α → ℕ} {h : α → ℝ}
    (hg : Set.BijOn g Set.univ (Finset.range M : Set ℕ)) (hgh : ∀ a, h a = (g a : ℝ)) :
    Set.BijOn h Set.univ ((Nat.cast : ℕ → ℝ) '' (Finset.range M : Set ℕ)) := by
  refine ⟨fun a _ ↦ ⟨g a, hg.mapsTo (Set.mem_univ a), (hgh a).symm⟩,
    fun a₁ _ a₂ _ hEq ↦ hg.injOn (Set.mem_univ a₁) (Set.mem_univ a₂)
      (Nat.cast_injective (by rwa [← hgh a₁, ← hgh a₂])), ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  rcases hg.surjOn hk with ⟨a, _, rfl⟩
  exact ⟨a, Set.mem_univ a, hgh a⟩

private theorem map_half_cast_powTwo {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) :
    (0 ::ₘ (Finset.range n).val.map (fun k ↦ 2 * (2 : ℤ) ^ k)).map (fun x : ℤ ↦ (x : F) / 2) =
      0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : F) ^ k) := by
  rw [Multiset.map_cons, Int.cast_zero, zero_div, Multiset.map_map]
  refine congrArg (0 ::ₘ ·) (Multiset.map_congr rfl fun k _ ↦ ?_)
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
  exact mul_div_cancel_left₀ ((2 : F) ^ k) h2

private theorem sum_int_natAbs_lt {m B : ℕ} (S : Finset (Fin m)) (z : Fin m → ℤ)
    (hz : ∀ i, (z i).natAbs < B) : (∑ i ∈ S, z i).natAbs ≤ m * B := by
  calc (∑ i ∈ S, z i).natAbs
      ≤ ∑ i ∈ S, (z i).natAbs := Int.natAbs_sum_le S z
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ ↦ (hz i).le
    _ = S.card * B := by simp
    _ ≤ m * B := Nat.mul_le_mul_right B (by simpa using S.card_le_univ)

/-- Remark `rem:char0` (second paragraph, finite candidate set for `lemma1`): for each fixed
`n ≥ 2`, there is a finite set `C` of integer `(n + 1)`-tuples such that over any field `F` with
`(2 : F) ≠ 0`, every solution `b : Fin (n + 1) → F` whose even-sized subset sums map bijectively
onto `{0, ..., 2 ^ n - 1}` is the reduction `(z i : F) / 2` of a half-integer candidate from `C`. -/
theorem exists_finset_halfInt_candidates_even.{u} {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Finset (Fin (n + 1) → ℤ),
      ∀ {F : Type u} [Field F], (2 : F) ≠ 0 → ∀ (b : Fin (n + 1) → F),
        Set.BijOn (evenSubsetSums b) Set.univ
          ((Nat.cast : ℕ → F) '' (Finset.range (2 ^ n) : Set ℕ)) →
        ∃ z ∈ C, ∀ i : Fin (n + 1), b i = (z i : F) / 2 := by
  let box : Finset ℤ := (Finset.range (3 * 2 ^ n)).image (fun k : ℕ ↦ (k : ℤ) - ((2 ^ n : ℕ) : ℤ))
  refine ⟨Fintype.piFinset fun _ : Fin (n + 1) ↦ box, fun {F} _ h2 b hbij ↦ ?_⟩
  rcases exists_int_double_pullback_of_pair_sums (M := 2 ^ n) (by omega) b (fun i j hij ↦ by
    rcases hbij.mapsTo (Set.mem_univ ⟨{i, j}, by rw [Finset.card_pair hij]; exact ⟨1, rfl⟩⟩) with
      ⟨k, hk, hkeq⟩
    exact ⟨k, Finset.mem_range.mp hk,
      by simpa [evenSubsetSums_apply, Finset.sum_pair hij] using hkeq.symm⟩) with ⟨z, hz, hzb⟩
  refine ⟨z, Fintype.mem_piFinset.mpr fun i ↦ mem_intBox (hzb i).1 (hzb i).2, fun i ↦ ?_⟩
  rw [hz i, mul_div_cancel_left₀ (b i) h2]

/-- Remark `rem:char0` (second paragraph, finite candidate set for `lemma2`): for each fixed
`n ≥ 3`, there is a finite set `C` of integer `(n + 1)`-tuples such that over any field `F` with
`(2 : F) ≠ 0`, every solution `(b₀, b)` whose odd-translate subset sums map bijectively onto
`{0, ..., 2 ^ n - 1}` is the reduction of a half-integer candidate from `C`. -/
theorem exists_finset_halfInt_candidates_odd.{u} {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : Finset (ℤ × (Fin n → ℤ)),
      ∀ {F : Type u} [Field F], (2 : F) ≠ 0 → ∀ (b₀ : F) (b : Fin n → F),
        Set.BijOn (oddTranslateSums b₀ b) Set.univ
          ((Nat.cast : ℕ → F) '' (Finset.range (2 ^ n) : Set ℕ)) →
        ∃ z ∈ C, b₀ = (z.1 : F) / 2 ∧ ∀ i : Fin n, b i = (z.2 i : F) / 2 := by
  let box : Finset ℤ := (Finset.range (3 * 2 ^ n)).image (fun k : ℕ ↦ (k : ℤ) - ((2 ^ n : ℕ) : ℤ))
  refine ⟨box ×ˢ (Fintype.piFinset fun _ : Fin n ↦ box), fun {F} _ h2 b₀ b hbij ↦ ?_⟩
  rcases exists_int_double_pullback_of_pair_sums (M := 2 ^ n) (by omega) b (fun i j hij ↦ by
    rcases hbij.mapsTo
        (Set.mem_univ (false, ⟨{i, j}, by rw [Finset.card_pair hij]; exact ⟨1, rfl⟩⟩)) with
      ⟨k, hk, hkeq⟩
    exact ⟨k, Finset.mem_range.mp hk,
      by simpa [oddTranslateSums_apply, Finset.sum_pair hij] using hkeq.symm⟩) with ⟨z, hz, hzb⟩
  rcases hbij.mapsTo (Set.mem_univ (true, ⟨∅, ⟨0, rfl⟩⟩)) with ⟨m, hm, hmeq⟩
  have hb0 : (m : F) = b₀ := by simpa using hmeq
  have hm_lt : m < 2 ^ n := Finset.mem_range.mp hm
  have h1 : -((2 ^ n : ℕ) : ℤ) < 2 * (m : ℤ) := by
    have : 0 < (2 ^ n : ℕ) := Nat.pos_of_ne_zero (by positivity)
    omega
  have h2m : 2 * (m : ℤ) < 2 * ((2 ^ n : ℕ) : ℤ) := by omega
  refine ⟨(2 * (m : ℤ), z), Finset.mem_product.mpr ⟨mem_intBox h1 h2m,
    Fintype.mem_piFinset.mpr fun i ↦ mem_intBox (hzb i).1 (hzb i).2⟩, ?_, fun i ↦ ?_⟩
  · simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hb0]
    exact (mul_div_cancel_left₀ b₀ h2).symm
  · rw [hz i, mul_div_cancel_left₀ (b i) h2]

/-- Remark `rem:char0` (positive-characteristic transfer, even case): for each fixed even
`n ≥ 2`, there is a threshold `N` (depending only on `n`) such that Lemma `lemma1` holds over
every field `F` of characteristic `0` or characteristic `p > N`. -/
theorem evenSubsetSums_eq_range_of_even_ge_two_large_char.{u} {n : ℕ} (heven : Even n)
    (hn : 2 ≤ n) :
    ∃ N : ℕ, ∀ {F : Type u} [Field F], (ringChar F = 0 ∨ N < ringChar F) →
      ∀ (b : Fin (n + 1) → F),
        Set.BijOn (evenSubsetSums b) Set.univ
          ((Nat.cast : ℕ → F) '' (Finset.range (2 ^ n) : Set ℕ)) →
        Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : F) ^ k) := by
  let N : ℕ := (n + 2) * 2 ^ (n + 1)
  have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hN_split : N = (n + 1) * 2 ^ (n + 1) + 2 ^ (n + 1) := by dsimp [N]; ring
  have hN2 : 2 ≤ N := by
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by norm_num)
    dsimp [N]; nlinarith
  have hMN : 2 ^ n ≤ N := by
    dsimp [N]; rw [h2pow]; nlinarith [Nat.one_le_pow n 2 (by norm_num)]
  refine ⟨N, fun {F} _ hchar b hbij ↦ ?_⟩
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_large_char hN2 hchar
  rcases exists_int_double_pullback_of_pair_sums (M := 2 ^ n) (by omega) b (fun i j hij ↦ by
    rcases hbij.mapsTo (Set.mem_univ ⟨{i, j}, by rw [Finset.card_pair hij]; exact ⟨1, rfl⟩⟩) with
      ⟨k, hk, hkeq⟩
    exact ⟨k, Finset.mem_range.mp hk,
      by simpa [evenSubsetSums_apply, Finset.sum_pair hij] using hkeq.symm⟩) with ⟨z, hz, hzb⟩
  rcases nat_lift_bijOn hMN hchar hbij with ⟨g, hg_bij, hg_eq⟩
  let r : Fin (n + 1) → ℝ := fun i ↦ (z i : ℝ) / 2
  have hrg : ∀ S : {S : Finset (Fin (n + 1)) // Even S.card}, evenSubsetSums r S = (g S : ℝ) := by
    intro S
    have hcast0 : (((∑ i ∈ S.1, z i) - 2 * (g S : ℤ) : ℤ) : F) = 0 := by
      rw [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      simp only [hz, ← Finset.mul_sum, hg_eq S, evenSubsetSums_apply, sub_self]
    have hsum_le : (∑ i ∈ S.1, z i).natAbs ≤ (n + 1) * 2 ^ (n + 1) :=
      sum_int_natAbs_lt S.1 z fun i ↦ by have := hzb i; omega
    have hg_lt : g S < 2 ^ n := Finset.mem_range.mp (hg_bij.mapsTo (Set.mem_univ S))
    have hd_le : ((∑ i ∈ S.1, z i) - 2 * (g S : ℤ)).natAbs ≤ N := by
      have htri := Int.natAbs_sub_le (∑ i ∈ S.1, z i) (2 * (g S : ℤ))
      have h2g : (2 * (g S : ℤ)).natAbs = 2 * g S := by omega
      omega
    have hZ : ∑ i ∈ S.1, z i = 2 * (g S : ℤ) :=
      sub_eq_zero.mp (int_eq_zero_of_cast_eq_zero hcast0 (hchar.imp id fun h ↦ by omega))
    have hR : ∑ i ∈ S.1, (z i : ℝ) = 2 * (g S : ℝ) := by exact_mod_cast hZ
    have h2sum : 2 * ∑ i ∈ S.1, (z i : ℝ) / 2 = ∑ i ∈ S.1, (z i : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [evenSubsetSums_apply, r]; linarith
  have hr_map := evenSubsetSums_eq_range_of_even_ge_two heven hn r
    (bijOn_natCast_real_of_nat hg_bij hrg)
  have hz_map : Finset.univ.val.map z =
    0 ::ₘ (Finset.range n).val.map (fun k ↦ 2 * (2 : ℤ) ^ k) := by
    apply Multiset.map_injective (f := (Int.cast : ℤ → ℝ)) Int.cast_injective
    have hmul := congrArg (Multiset.map (fun x : ℝ ↦ 2 * x)) hr_map
    rw [Multiset.map_map, Multiset.map_cons, mul_zero, Multiset.map_map] at hmul
    rw [Multiset.map_map, Multiset.map_cons, Int.cast_zero, Multiset.map_map]
    refine (Multiset.map_congr rfl fun i _ ↦ ?_).trans (hmul.trans ?_)
    · simp only [Function.comp_apply, r]; ring
    · exact congrArg (0 ::ₘ ·) (Multiset.map_congr rfl fun k _ ↦ by simp)
  have hcast := congrArg (Multiset.map (fun x : ℤ ↦ (x : F) / 2)) hz_map
  rw [map_half_cast_powTwo h2F n, Multiset.map_map] at hcast
  rwa [show ((fun x : ℤ ↦ (x : F) / 2) ∘ z) = b from funext fun i ↦ by
    simp only [Function.comp_apply, hz i]; exact mul_div_cancel_left₀ (b i) h2F] at hcast

/-- Remark `rem:char0` (positive-characteristic transfer, odd case): for each fixed odd
`n ≥ 3`, there is a threshold `N` (depending only on `n`) such that Lemma `lemma2` holds over
every field `F` of characteristic `0` or characteristic `p > N`. -/
theorem oddTranslateSums_eq_range_of_odd_large_char.{u} {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    ∃ N : ℕ, ∀ {F : Type u} [Field F], (ringChar F = 0 ∨ N < ringChar F) →
      ∀ (b₀ : F) (b : Fin n → F),
        Set.BijOn (oddTranslateSums b₀ b) Set.univ
          ((Nat.cast : ℕ → F) '' (Finset.range (2 ^ n) : Set ℕ)) →
        b₀ ≠ 0 ∧ b₀ ::ₘ Finset.univ.val.map b =
          0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : F) ^ k) := by
  let N : ℕ := (n + 2) * 2 ^ (n + 1)
  have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hN_split : N = n * 2 ^ (n + 1) + 2 ^ (n + 1) + 2 ^ (n + 1) := by dsimp [N]; ring
  have hN2 : 2 ≤ N := by
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by norm_num)
    dsimp [N]; nlinarith
  have hMN : 2 ^ n ≤ N := by
    dsimp [N]; rw [h2pow]; nlinarith [Nat.one_le_pow n 2 (by norm_num)]
  refine ⟨N, fun {F} _ hchar b₀ b hbij ↦ ?_⟩
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_large_char hN2 hchar
  rcases exists_int_double_pullback_of_pair_sums (M := 2 ^ n) (by omega) b (fun i j hij ↦ by
    rcases hbij.mapsTo
        (Set.mem_univ (false, ⟨{i, j}, by rw [Finset.card_pair hij]; exact ⟨1, rfl⟩⟩)) with
      ⟨k, hk, hkeq⟩
    exact ⟨k, Finset.mem_range.mp hk,
      by simpa [oddTranslateSums_apply, Finset.sum_pair hij] using hkeq.symm⟩) with ⟨z, hz, hzb⟩
  rcases hbij.mapsTo (Set.mem_univ (true, ⟨∅, ⟨0, rfl⟩⟩)) with ⟨m, hm, hmeq⟩
  have hb0_m : (m : F) = b₀ := by simpa using hmeq
  have hm_lt : m < 2 ^ n := Finset.mem_range.mp hm
  rcases nat_lift_bijOn hMN hchar hbij with ⟨g, hg_bij, hg_eq⟩
  let r : Fin n → ℝ := fun i ↦ (z i : ℝ) / 2
  have hrg : ∀ p : Bool × {S : Finset (Fin n) // Even S.card},
      oddTranslateSums (m : ℝ) r p = (g p : ℝ) := by
    intro ⟨flag, S⟩
    let lhsZ : ℤ := (if flag then 2 * (m : ℤ) else 0) + ∑ i ∈ S.1, z i
    have hcast0 : ((lhsZ - 2 * (g (flag, S) : ℤ) : ℤ) : F) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      cases flag
      · simp only [lhsZ, Bool.false_eq_true, ↓reduceIte, zero_add, Int.cast_sum, hz,
          ← Finset.mul_sum, hg_eq (false, S), oddTranslateSums_apply, sub_self]
      · simp only [lhsZ, ↓reduceIte, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_ofNat,
          Int.cast_natCast, hb0_m, hz, ← Finset.mul_sum, ← mul_add, hg_eq (true, S),
          oddTranslateSums_apply, sub_self]
    have hsum_le : (∑ i ∈ S.1, z i).natAbs ≤ n * 2 ^ (n + 1) :=
      sum_int_natAbs_lt S.1 z fun i ↦ by have := hzb i; omega
    have hflag_le : (if flag then 2 * (m : ℤ) else 0).natAbs ≤ 2 ^ (n + 1) := by
      cases flag <;> simp; omega
    have hg_lt : g (flag, S) < 2 ^ n := Finset.mem_range.mp (hg_bij.mapsTo (Set.mem_univ _))
    have hd_le : (lhsZ - 2 * (g (flag, S) : ℤ)).natAbs ≤ N := by
      have h1 := Int.natAbs_sub_le lhsZ (2 * (g (flag, S) : ℤ))
      have h2 := Int.natAbs_add_le (if flag then 2 * (m : ℤ) else 0) (∑ i ∈ S.1, z i)
      have h2g : (2 * (g (flag, S) : ℤ)).natAbs = 2 * g (flag, S) := by omega
      dsimp [lhsZ] at h1 ⊢; omega
    have hZ : lhsZ = 2 * (g (flag, S) : ℤ) :=
      sub_eq_zero.mp (int_eq_zero_of_cast_eq_zero hcast0 (hchar.imp id fun h ↦ by omega))
    have hR : (if flag then 2 * (m : ℝ) else 0) + ∑ i ∈ S.1, (z i : ℝ) = 2 * (g (flag, S) : ℝ) := by
      cases flag <;> exact_mod_cast hZ
    have h2sum : 2 * ∑ i ∈ S.1, (z i : ℝ) / 2 = ∑ i ∈ S.1, (z i : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    cases flag
    · simp only [oddTranslateSums_apply, Bool.false_eq_true, ↓reduceIte, zero_add, r] at hR ⊢
      linarith
    · simp only [oddTranslateSums_apply, ↓reduceIte, r] at hR ⊢
      linarith
  rcases oddTranslateSums_eq_range_of_odd hodd hn (m : ℝ) r
      (bijOn_natCast_real_of_nat hg_bij hrg) with ⟨hm_ne_r, hr_map⟩
  have hm_ne_zero : m ≠ 0 := fun h0 ↦ hm_ne_r (by simp [h0])
  have hb0_ne : b₀ ≠ 0 := fun h0 ↦ hm_ne_zero (by
    have hd : ((m : ℤ) : F) = 0 := by simpa [hb0_m] using h0
    have hZ : (m : ℤ) = 0 := int_eq_zero_of_cast_eq_zero hd (hchar.imp id fun h ↦ by omega)
    omega)
  have hz_map : (2 * (m : ℤ)) ::ₘ Finset.univ.val.map z =
      0 ::ₘ (Finset.range n).val.map (fun k ↦ 2 * (2 : ℤ) ^ k) := by
    apply Multiset.map_injective (f := (Int.cast : ℤ → ℝ)) Int.cast_injective
    have hmul := congrArg (Multiset.map (fun x : ℝ ↦ 2 * x)) hr_map
    rw [Multiset.map_cons, Multiset.map_map, Multiset.map_cons, mul_zero, Multiset.map_map] at hmul
    rw [Multiset.map_cons, Multiset.map_map, Multiset.map_cons, Int.cast_zero, Multiset.map_map]
    refine (congrArg₂ (· ::ₘ ·) (by simp) (Multiset.map_congr rfl fun i _ ↦ ?_)).trans
      (hmul.trans ?_)
    · simp only [Function.comp_apply, r]; ring
    · exact congrArg (0 ::ₘ ·) (Multiset.map_congr rfl fun k _ ↦ by simp)
  refine ⟨hb0_ne, ?_⟩
  have hcast := congrArg (Multiset.map (fun x : ℤ ↦ (x : F) / 2)) hz_map
  rw [map_half_cast_powTwo h2F n, Multiset.map_cons, Multiset.map_map] at hcast
  rwa [show ((2 * (m : ℤ) : ℤ) : F) / 2 = b₀ by
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hb0_m]
      exact mul_div_cancel_left₀ b₀ h2F,
    show ((fun x : ℤ ↦ (x : F) / 2) ∘ z) = b from funext fun i ↦ by
      simp only [Function.comp_apply, hz i]; exact mul_div_cancel_left₀ (b i) h2F] at hcast

/-- Remark `rem:char0` (small-characteristic exception, cf. Example `ex:f17`): over `ZMod 17`
at `n = 4`, the tuple `![0, 5, 6, 7, 14]` has even-sized subset sums mapping bijectively onto
`{0, 1, ..., 15} ⊂ ZMod 17`, yet its multiset of entries is not `{0, 1, 2, 4, 8}`. -/
theorem evenSubsetSums_exceptional_f17 :
    let b : Fin 5 → ZMod 17 := ![0, 5, 6, 7, 14]
    Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ZMod 17) '' (Finset.range (2 ^ 4) : Set ℕ)) ∧
    Finset.univ.val.map b ≠ 0 ::ₘ (Finset.range 4).val.map (fun k ↦ (2 : ZMod 17) ^ k) := by
  let b : Fin 5 → ZMod 17 := ![0, 5, 6, 7, 14]
  let c : Fin 4 → ZMod 17 := ![5, 6, 7, 14]
  refine ⟨?_, ?_⟩
  · have hcomp : evenSubsetSums b ∘ evenSubsetsEquiv 4 = fun T : Finset (Fin 4) ↦ ∑ i ∈ T, c i :=
      funext fun T ↦ by
        rw [Function.comp_apply, evenSubsetsEquiv_sum_of_zero b rfl T, allSubsetSums_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        fin_cases i <;> rfl
    rw [← bijOn_comp_equiv (evenSubsetsEquiv 4), hcomp]
    have hlt : ∀ T : Finset (Fin 4), (∑ i ∈ T, c i).val < 2 ^ 4 := by decide
    have hinj : ∀ T₁ T₂ : Finset (Fin 4), ∑ i ∈ T₁, c i = ∑ i ∈ T₂, c i → T₁ = T₂ := by decide
    have hsurj : ∀ k : Fin 16, ∃ T : Finset (Fin 4), ∑ i ∈ T, c i = (k.1 : ZMod 17) := by decide
    refine ⟨fun T _ ↦ ⟨(∑ i ∈ T, c i).val, Finset.mem_range.mpr (hlt T), ZMod.natCast_zmod_val _⟩,
      fun T₁ _ T₂ _ hEq ↦ hinj T₁ T₂ hEq, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    rcases hsurj ⟨k, Finset.mem_range.mp hk⟩ with ⟨T, hT⟩
    exact ⟨T, Set.mem_univ T, hT⟩
  · intro hEq
    have h1_rhs : (1 : ZMod 17) ∈ 0 ::ₘ (Finset.range 4).val.map (fun k ↦ (2 : ZMod 17) ^ k) :=
      Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
    rcases Multiset.mem_map.mp (hEq ▸ h1_rhs) with ⟨i, _, hi⟩
    fin_cases i <;> exact absurd hi (by decide)

/-- Sharpness of the large-characteristic threshold in
`evenSubsetSums_eq_range_of_even_ge_two_large_char`: at `n = 4`, any threshold `N` valid for all
fields of characteristic `0` or `p > N` must satisfy `17 ≤ N` (witnessed by `ZMod 17` and
`evenSubsetSums_exceptional_f17`). -/
theorem evenSubsetSums_large_char_threshold_ge_seventeen (N : ℕ)
    (hN : ∀ {F : Type} [Field F], (ringChar F = 0 ∨ N < ringChar F) →
      ∀ (b : Fin 5 → F),
        Set.BijOn (evenSubsetSums b) Set.univ
          ((Nat.cast : ℕ → F) '' (Finset.range (2 ^ 4) : Set ℕ)) →
        Finset.univ.val.map b = 0 ::ₘ (Finset.range 4).val.map (fun k ↦ (2 : F) ^ k)) :
    17 ≤ N := by
  by_contra hlt
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hchar : ringChar (ZMod 17) = 17 := ZMod.ringChar_zmod_n 17
  rcases evenSubsetSums_exceptional_f17 with ⟨hbij, hne⟩
  exact hne (hN (F := ZMod 17) (Or.inr (by omega)) ![0, 5, 6, 7, 14] hbij)

end Papers.arxiv_2609_26762
