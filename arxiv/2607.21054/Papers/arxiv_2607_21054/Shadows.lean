module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.ConvexHull
public import Papers.arxiv_2607_21054.Errata
public import Papers.arxiv_2607_21054.Geometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Channel Decompositions, Shadow Cardinalities, and Linear-Time Bruhat Decision

Formalizes Section 6.2 (`numchannels`, Corollary 6.4, Proposition 6.5), Section 1 Theorem 1.2
computable decision criterion (`bruhatLEDec`), and the `O(ℓ(y))` Bruhat comparison corollary
for the affine Coxeter group `Ã₂` under standard Lean axioms.

## Source correspondence

- `Shadows.tex` (`arXiv:2607.21054`): Theorem 1.2 (`99–104`),
  Section 6.2 examples (`1524–1526`), Proposition `numchannels` (`1529–1554`, repaired for `m = 0`
  and odd `n` via `repairedNumChannelsZeroOdd`), Corollary 6.4 (`1560–1569`), Proposition 6.5
  (`1574–1605`), and the `O(ℓ(y))` Bruhat comparison corollary (`1630–1635`).

## Formalization Notes

Proposition `numchannels` (`Shadows.tex:1534–1535`) for `m = 0` and odd `n` omits `(n - 1) ^ (3)`
(counterexample `(5, 0)` formalized in `Errata.lean`); `numchannels_zero_odd` formalizes the
repaired sequence `repairedNumChannelsZeroOdd n`.
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### 1. Channel Bounds and Proposition 6.5 -/

/-- Minimum `(α + β)`-channel index `c` appearing in `Sh (coord n m)` for `n ≥ 2, m ≥ 0`. -/
def cMin (n m : ℤ) : ℤ :=
  if m = 0 then 2 - n else 2 - n - (m - epsParity m) / 2

/-- Unfolding lemma for `cMin`. -/
theorem cMin_def (n m : ℤ) :
    cMin n m = if m = 0 then 2 - n else 2 - n - (m - epsParity m) / 2 := by rfl

/-- Maximum `(α + β)`-channel index `c` appearing in `Sh (coord n m)` for `n ≥ 2, m ≥ 0`. -/
def cMax (n m : ℤ) : ℤ :=
  if m = 0 then (n - epsParity n) / 2 else (n + 2 * m - 3 * epsParity n) / 2

/-- Unfolding lemma for `cMax`. -/
theorem cMax_def (n m : ℤ) :
    cMax n m = if m = 0 then (n - epsParity n) / 2 else (n + 2 * m - 3 * epsParity n) / 2 := by
  rfl

private theorem parity_split (x : ℤ) :
    ∃ q r : ℤ, x = 2 * q + r ∧ epsParity x = r ∧ (r = 0 ∨ r = 1) := by
  rcases Int.even_or_odd x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨q, 0, by ring, ?_, Or.inl rfl⟩
    rw [show q + q = 2 * q by ring, epsParity_two_mul]
  · exact ⟨q, 1, rfl, epsParity_two_mul_add_one q, Or.inr rfl⟩

/-- For `n ≥ 2` and `m ≥ 0`, `cMin n m ≤ cMax n m`. -/
theorem cMin_le_cMax {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) : cMin n m ≤ cMax n m := by
  rcases parity_split n with ⟨qn, rn, rfl, hen, hrn⟩
  rcases parity_split m with ⟨qm, rm, rfl, hem, hrm⟩
  rw [cMin_def, cMax_def, hen, hem]
  rcases hrn with rfl | rfl <;> rcases hrm with rfl | rfl <;> split_ifs <;> omega

private theorem kCount_zero_cases {n c : ℤ} (hn : 2 ≤ n) :
    (cMin n 0 ≤ c ∧ c ≤ cMax n 0 → 2 ≤ kCount n 0 c) ∧
    (¬(cMin n 0 ≤ c ∧ c ≤ cMax n 0) → kCount n 0 c = 0) := by
  rcases parity_split n with ⟨qn, rn, rfl, hen, hrn⟩
  rw [cMin_def, cMax_def, kCount_def, hen]
  simp only [↓reduceIte]
  rcases hrn with rfl | rfl <;> constructor <;> intro hc <;> split_ifs <;> omega

private theorem kCount_pos_cases {n m c : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (cMin n m ≤ c ∧ c ≤ cMax n m → 2 ≤ kCount n m c) ∧
    (¬(cMin n m ≤ c ∧ c ≤ cMax n m) → kCount n m c = 0) := by
  rcases parity_split n with ⟨qn, rn, rfl, hen, hrn⟩
  rcases parity_split m with ⟨qm, rm, rfl, hem, hrm⟩
  rw [cMin_def, cMax_def, kCount_def, hen, hem]
  have hm0 : 2 * qm + rm ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  rcases hrn with rfl | rfl <;> rcases hrm with rfl | rfl <;>
    constructor <;> intro hc <;> split_ifs <;> omega

/-- For `n ≥ 2` and `m ≥ 0`, `kCount n m c` is nonnegative for every `c : ℤ`. -/
theorem kCount_nonneg {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) : 0 ≤ kCount n m c := by
  by_cases hc : cMin n m ≤ c ∧ c ≤ cMax n m
  · by_cases hm0 : m = 0
    · subst hm0; exact le_trans (by decide) ((kCount_zero_cases hn).1 hc)
    · exact le_trans (by decide) ((kCount_pos_cases hn (by omega)).1 hc)
  · by_cases hm0 : m = 0
    · subst hm0; rw [(kCount_zero_cases hn).2 hc]
    · rw [(kCount_pos_cases hn (by omega)).2 hc]

/-- For `n ≥ 2`, `m ≥ 0`, and `c ∈ [cMin n m, cMax n m]`, `2 ≤ kCount n m c`. -/
theorem two_le_kCount_of_mem_Icc {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m)
    (hc1 : cMin n m ≤ c) (hc2 : c ≤ cMax n m) : 2 ≤ kCount n m c := by
  by_cases hm0 : m = 0
  · subst hm0; exact (kCount_zero_cases hn).1 ⟨hc1, hc2⟩
  · exact (kCount_pos_cases hn (by omega)).1 ⟨hc1, hc2⟩

/-- For `n ≥ 2`, `m ≥ 0`, and `c ∉ [cMin n m, cMax n m]`, `kCount n m c = 0`. -/
theorem kCount_eq_zero_of_not_mem_Icc {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m)
    (hc : ¬(cMin n m ≤ c ∧ c ≤ cMax n m)) : kCount n m c = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; exact (kCount_zero_cases hn).2 hc
  · exact (kCount_pos_cases hn (by omega)).2 hc

private theorem mem_Sh_channel_iff_mem_Icc {n m c ki : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    (coordEven (2 * ki) (c - ki) ∈ Sh (coord n m) ∧
      sameChannel rootAlphaBeta (coordEven (2 * ki) (c - ki)) (coordEven 0 c)) ↔
      ki ∈ Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2) := by
  have hi : Even (2 * ki) := even_two_mul ki
  have hchan : sameChannel rootAlphaBeta (coordEven (2 * ki) (c - ki)) (coordEven 0 c) :=
    (sameChannel_alphaBeta_coordEven_zero_iff hi (c - ki) c).mpr (by ring)
  rw [shadowscondition hn hm hi, show (2 * ki + 2 * (c - ki)) / 2 = c by omega]
  obtain ⟨q, hq⟩ := even_kCount n m c
  rw [Finset.mem_Icc, show q + q = 2 * q by ring] at *
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; omega
  · intro h; exact ⟨⟨by omega, by omega⟩, hchan⟩

private theorem card_Icc_kCount {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    (Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2)).card = (kCount n m c).toNat := by
  rw [Int.card_Icc]
  obtain ⟨q, hq⟩ := even_kCount n m c
  have hnn := kCount_nonneg hn hm (c := c)
  omega

private theorem channel_set_eq_image {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    {x : W | x ∈ Sh (coord n m) ∧ sameChannel rootAlphaBeta x (coordEven 0 c)} =
      (fun ki : ℤ ↦ coordEven (2 * ki) (c - ki)) ''
        (Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2) : Set ℤ) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hx, hch⟩
    obtain ⟨i, j, ⟨ki, rfl⟩, rfl⟩ := exists_coordEven x
    have hi : Even (ki + ki) := ⟨ki, rfl⟩
    have hj : j = c - ki := by
      have h2 := (sameChannel_alphaBeta_coordEven_zero_iff hi j c).mp hch
      omega
    subst hj
    rw [show ki + ki = 2 * ki by ring] at hx hch ⊢
    exact ⟨ki, (mem_Sh_channel_iff_mem_Icc hn hm).mp ⟨hx, hch⟩, rfl⟩
  · rintro ⟨ki, hki, rfl⟩
    exact (mem_Sh_channel_iff_mem_Icc hn hm).mpr hki

private theorem coordEven_channel_inj (c : ℤ) :
    Function.Injective (fun ki : ℤ ↦ coordEven (2 * ki) (c - ki)) := by
  intro a b h
  have h1 := coordEven_injOn (even_two_mul a) (even_two_mul b) h
  have h2 := congrArg Prod.fst h1
  omega

/-- For `n ≥ 2`, `m ≥ 0`, and every `c : ℤ`, the intersection of `Sh (coord n m)` with the
`(α + β)`-channel of `coordEven 0 c` is finite. -/
theorem finite_channel_inter_Sh {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    ({x : W | x ∈ Sh (coord n m) ∧ sameChannel rootAlphaBeta x (coordEven 0 c)}).Finite := by
  rw [channel_set_eq_image hn hm]
  exact (Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2)).finite_toSet.image _

/-- Proposition 6.5 (`Shadows.tex:1574-1605`): the `(α + β)`-channel containing `coordEven 0 c`
has `(kCount n m c).toNat` elements in `Sh (coord n m)`. -/
theorem card_channel_inter_Sh {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    Nat.card {x : W | x ∈ Sh (coord n m) ∧ sameChannel rootAlphaBeta x (coordEven 0 c)} =
      (kCount n m c).toNat := by
  rw [channel_set_eq_image hn hm, Nat.card_image_of_injective (coordEven_channel_inj c)]
  change Nat.card (Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2)) = _
  rw [Nat.card_eq_finsetCard, card_Icc_kCount hn hm]

private theorem Sh_coord_eq_sigma_image {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    Sh (coord n m) = (fun p : (Σ _ : ℤ, ℤ) ↦ coordEven (2 * p.2) (p.1 - p.2)) ''
      (((Finset.Icc (cMin n m) (cMax n m)).sigma
        fun c ↦ Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2)) : Set (Σ _ : ℤ, ℤ)) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]
  constructor
  · intro hx
    obtain ⟨i, j, ⟨ki, rfl⟩, rfl⟩ := exists_coordEven x
    rw [show ki + ki = 2 * ki by ring] at hx ⊢
    have hs := (shadowscondition hn hm (even_two_mul ki)).mp hx
    set c := ki + j
    have hc_eq : (2 * ki + 2 * j) / 2 = c := by omega
    rw [hc_eq] at hs
    have hk_ne : kCount n m c ≠ 0 := by omega
    have hc_mem : cMin n m ≤ c ∧ c ≤ cMax n m := by
      by_contra hnot
      exact hk_ne (kCount_eq_zero_of_not_mem_Icc hn hm hnot)
    obtain ⟨q, hq⟩ := even_kCount n m c
    rw [show q + q = 2 * q by ring] at hq
    have hq_div : kCount n m c / 2 = q := by omega
    refine ⟨⟨c, ki⟩, ⟨hc_mem, ?_⟩, by rw [show c - ki = j by omega]⟩
    dsimp only
    omega
  · rintro ⟨⟨c, ki⟩, ⟨_, hki⟩, rfl⟩
    exact ((mem_Sh_channel_iff_mem_Icc hn hm).mpr (Finset.mem_Icc.mpr hki)).1

private theorem coordEven_sigma_inj :
    Function.Injective (fun p : (Σ _ : ℤ, ℤ) ↦ coordEven (2 * p.2) (p.1 - p.2)) := by
  rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
  have h1 := coordEven_injOn (even_two_mul k₁) (even_two_mul k₂) h
  have hf := congrArg Prod.fst h1
  have hs := congrArg Prod.snd h1
  dsimp only at hf hs
  have hc : c₁ = c₂ := by omega
  have hk : k₁ = k₂ := by omega
  subst hc; subst hk; rfl

/-- For `n ≥ 2` and `m ≥ 0`, the shadow `Sh (coord n m)` is finite. -/
theorem finite_Sh_coord {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) : (Sh (coord n m)).Finite := by
  rw [Sh_coord_eq_sigma_image hn hm]
  exact ((Finset.Icc (cMin n m) (cMax n m)).sigma
    fun c ↦ Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2)).finite_toSet.image _

/-- Sum of channel sizes over `Finset.Icc (cMin n m) (cMax n m)` equals `Nat.card (Sh (coord n m))`.
-/
theorem card_Sh_coord_eq_sum_Icc {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    Nat.card (Sh (coord n m)) =
      ∑ c ∈ Finset.Icc (cMin n m) (cMax n m), (kCount n m c).toNat := by
  rw [Sh_coord_eq_sigma_image hn hm, Nat.card_image_of_injective coordEven_sigma_inj]
  change Nat.card ((Finset.Icc (cMin n m) (cMax n m)).sigma
    fun c ↦ Finset.Icc (1 - kCount n m c / 2) (kCount n m c / 2)) = _
  rw [Nat.card_eq_finsetCard, Finset.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ card_Icc_kCount hn hm

/-! ### 2. Proposition 6.3 (`channelSizes`, `numchannels`) -/

/-- Ordered list of `(α + β)`-channel sizes in `Sh (coord n m)` for `c ∈ [cMin n m .. cMax n m]`.
-/
noncomputable def channelSizes (n m : ℤ) : List ℕ :=
  (List.range (cMax n m - cMin n m + 1).toNat).map fun t : ℕ ↦
    Nat.card {x : W |
      x ∈ Sh (coord n m) ∧ sameChannel rootAlphaBeta x (coordEven 0 (cMin n m + (t : ℤ)))}

/-- Unfolding lemma for `channelSizes`. -/
theorem channelSizes_def (n m : ℤ) : channelSizes n m =
    (List.range (cMax n m - cMin n m + 1).toNat).map fun t : ℕ ↦
      Nat.card {x : W |
        x ∈ Sh (coord n m) ∧ sameChannel rootAlphaBeta x (coordEven 0 (cMin n m + (t : ℤ)))} := by
  rfl

/-- Explicit `kCount` formula for `channelSizes n m` when `n ≥ 2` and `m ≥ 0`. -/
theorem channelSizes_eq_map_kCount {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    channelSizes n m = (List.range (cMax n m - cMin n m + 1).toNat).map fun t : ℕ ↦
      (kCount n m (cMin n m + (t : ℤ))).toNat := by
  rw [channelSizes_def]
  exact List.map_congr_left fun t _ ↦ card_channel_inter_Sh hn hm

/-- Every entry of `channelSizes n m` (`n ≥ 2, m ≥ 0`) is at least `2` (in particular nonzero). -/
theorem two_le_of_mem_channelSizes {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) {s : ℕ}
    (hs : s ∈ channelSizes n m) : 2 ≤ s := by
  rw [channelSizes_eq_map_kCount hn hm, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [List.mem_range] at ht
  have hk := two_le_kCount_of_mem_Icc hn hm (c := cMin n m + (t : ℤ)) (by omega) (by omega)
  omega

/-- Channels outside `[cMin n m, cMax n m]` intersect `Sh (coord n m)` in `0` elements. -/
theorem card_channel_inter_Sh_eq_zero_of_not_mem {n m c : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m)
    (hc : ¬(cMin n m ≤ c ∧ c ≤ cMax n m)) :
    Nat.card {x : W | x ∈ Sh (coord n m) ∧ sameChannel rootAlphaBeta x (coordEven 0 c)} = 0 := by
  rw [card_channel_inter_Sh hn hm, kCount_eq_zero_of_not_mem_Icc hn hm hc]
  rfl

private theorem sum_Icc_int_eq_list_range (a : ℤ) (k : ℕ) (g : ℤ → ℕ) :
    ∑ c ∈ Finset.Icc a (a + k), g c =
      ((List.range (k + 1)).map fun t : ℕ ↦ g (a + (t : ℤ))).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Icc a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + ((k + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (k : ℤ))) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : a + ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (k : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot, ih, add_comm]
    conv_rhs =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

/-- The sum of `channelSizes n m` equals `Nat.card (Sh (coord n m))`. -/
theorem sum_channelSizes {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    (channelSizes n m).sum = Nat.card (Sh (coord n m)) := by
  rw [channelSizes_eq_map_kCount hn hm, card_Sh_coord_eq_sum_Icc hn hm]
  have hle := cMin_le_cMax hn hm
  set k : ℕ := (cMax n m - cMin n m).toNat
  have hkc : cMax n m = cMin n m + k := by omega
  have hlen : (cMax n m - cMin n m + 1).toNat = k + 1 := by omega
  rw [hlen, hkc, sum_Icc_int_eq_list_range]

private theorem list_range_flatMap_three (r : ℕ) (g h : ℕ → ℕ)
    (hh : ∀ j < r, h (3 * j) = g j ∧ h (3 * j + 1) = g j ∧ h (3 * j + 2) = g j) :
    ((List.range r).flatMap fun j ↦ [g j, g j, g j]) = (List.range (3 * r)).map h := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr := hh r (Nat.lt_succ_self r)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih (fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)),
      show 3 * (r + 1) = 3 * r + 3 by omega, List.range_add, List.map_append,
      show List.range 3 = [0, 1, 2] by decide, List.map_map]
    simp [Function.comp_def, hr.1, hr.2.1, hr.2.2]

private theorem list_range'_eq_map (s r : ℕ) :
    List.range' s r = (List.range r).map (s + ·) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [List.range', ih (s + 1), List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
    congr 1
    exact List.map_congr_left fun j _ ↦ by dsimp [Function.comp_def]; omega

private theorem list_range_reverse (r : ℕ) :
    (List.range r).reverse = (List.range r).map (fun j ↦ r - 1 - j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    conv_lhs =>
      rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.comp_def]
    congr 1
    exact List.map_congr_left fun j _ ↦ by omega

private theorem flatMap_range'_three (s r : ℕ) :
    ((List.range' s r).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) =
      (List.range (3 * r)).map (fun t ↦ 2 * (s + t / 3)) := by
  rw [list_range'_eq_map, List.flatMap_map]
  exact list_range_flatMap_three r (fun j ↦ 2 * (s + j)) (fun t ↦ 2 * (s + t / 3))
    (fun j _ ↦ ⟨by omega, by omega, by omega⟩)

private theorem flatMap_range'_reverse_three (s r : ℕ) :
    (((List.range' s r).reverse).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) =
      (List.range (3 * r)).map (fun t ↦ 2 * (s + r - 1 - t / 3)) := by
  rw [list_range'_eq_map, ← List.map_reverse, list_range_reverse, List.flatMap_map,
    List.flatMap_map]
  refine list_range_flatMap_three r (fun j ↦ 2 * (s + (r - 1 - j)))
    (fun t ↦ 2 * (s + r - 1 - t / 3)) (fun j hj ↦ ?_)
  have h1 : (3 * j) / 3 = j := by omega
  have h2 : (3 * j + 1) / 3 = j := by omega
  have h3 : (3 * j + 2) / 3 = j := by omega
  rw [h1, h2, h3]; exact ⟨by omega, by omega, by omega⟩

private theorem list_range_map_add (a b : ℕ) (f : ℕ → ℕ) :
    (List.range (a + b)).map f =
      (List.range a).map f ++ (List.range b).map (fun j ↦ f (a + j)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

private theorem ediv3_add (Q : ℤ) (u : ℕ) :
    (3 * Q + (u : ℤ)) / 3 = Q + ((u / 3 : ℕ) : ℤ) := by
  have h1 : u = 3 * (u / 3) + u % 3 := by omega
  have h2 : u % 3 < 3 := Nat.mod_lt u (by decide)
  omega

private theorem ediv6_add_two_mul (Q : ℤ) (u : ℕ) :
    (6 * Q + 2 * (u : ℤ)) / 6 = Q + ((u / 3 : ℕ) : ℤ) := by
  have h1 : u = 3 * (u / 3) + u % 3 := by omega
  have h2 : u % 3 < 3 := Nat.mod_lt u (by decide)
  omega

private theorem ediv6_sub_two_sub_two_mul (Q : ℤ) (u : ℕ) :
    (6 * Q - 2 - 2 * (u : ℤ)) / 6 = Q - 1 - ((u / 3 : ℕ) : ℤ) := by
  have h1 : u = 3 * (u / 3) + u % 3 := by omega
  have h2 : u % 3 < 3 := Nat.mod_lt u (by decide)
  omega

private theorem int_toNat_two_mul {q : ℤ} (hq : 0 ≤ q) : (2 * q).toNat = 2 * q.toNat := by
  omega

private theorem kCount_zero_toNat {n c : ℤ} (hc1 : 4 - 2 * n ≤ 2 * c)
    (hc2 : 2 * c ≤ n - epsParity n) (hnn : 0 ≤ n + c + 1 + epsParity n) :
    (kCount n 0 c).toNat = 2 * ((n + c + 1 + epsParity n) / 3).toNat := by
  have hc : 4 - 2 * n ≤ 2 * c ∧ 2 * c ≤ n - epsParity n := ⟨hc1, hc2⟩
  rw [kCount_def]; simp only [hc, ↓reduceIte]
  exact int_toNat_two_mul (Int.ediv_nonneg hnn (by decide))

private theorem kCount_pos_A_toNat {n m c : ℤ} (hm : 1 ≤ m)
    (h1 : 4 - 2 * n - m + epsParity m ≤ 2 * c)
    (h2 : 2 * c ≤ n - m - 2 * epsParity n + 3 * epsParity m - epsParity n * epsParity m)
    (hnn : 0 ≤ 2 * n + 4 * m + 2 * c - 2 + 6 * epsParity n) :
    (kCount n m c).toNat =
      2 * ((2 * n + 4 * m + 2 * c - 2 + 6 * epsParity n) / 6).toNat := by
  have hm0 : m ≠ 0 := by omega
  have hA : 4 - 2 * n - m + epsParity m ≤ 2 * c ∧
      2 * c ≤ n - m - 2 * epsParity n + 3 * epsParity m - epsParity n * epsParity m := ⟨h1, h2⟩
  rw [kCount_def]; simp only [hm0, hA, ↓reduceIte]
  exact int_toNat_two_mul (Int.ediv_nonneg hnn (by decide))

private theorem kCount_pos_B_toNat {n m c : ℤ} (hm : 1 ≤ m)
    (h1 : n - m + 2 - 3 * epsParity n + 3 * epsParity m ≤ 2 * c)
    (h2 : 2 * c ≤ n + 2 * m - 3 * epsParity n)
    (hnn : 0 ≤ 4 * n + 2 * m - 2 * c + 2 - 2 * epsParity m) :
    (kCount n m c).toNat =
      2 * ((4 * n + 2 * m - 2 * c + 2 - 2 * epsParity m) / 6).toNat := by
  have hm0 : m ≠ 0 := by omega
  have hnotA : ¬(4 - 2 * n - m + epsParity m ≤ 2 * c ∧
      2 * c ≤ n - m - 2 * epsParity n + 3 * epsParity m - epsParity n * epsParity m) := by
    rintro ⟨_, hA⟩
    rcases epsParity_zero_or_one n with hn | hn <;>
      rcases epsParity_zero_or_one m with hm' | hm' <;>
      simp only [hn, hm'] at h1 hA <;> omega
  have hB : n - m + 2 - 3 * epsParity n + 3 * epsParity m ≤ 2 * c ∧
      2 * c ≤ n + 2 * m - 3 * epsParity n := ⟨h1, h2⟩
  rw [kCount_def]; simp only [hm0, hnotA, hB, ↓reduceIte]
  exact int_toNat_two_mul (Int.ediv_nonneg hnn (by decide))

/-- Proposition 6.3 (`numchannels`, `Shadows.tex:1531-1532`): channel sizes for `m = 0`, even `n`.
-/
theorem numchannels_zero_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    channelSizes n 0 =
      ((List.range' 1 (n / 2 - 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++ [n, n] := by
  rcases hev with ⟨a, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, a = r + 1 := ⟨a - 1, by omega⟩
  subst hr
  have hen : epsParity ((r + 1 + (r + 1) : ℕ) : ℤ) = 0 := by
    rw [show ((r + 1 + (r + 1) : ℕ) : ℤ) = 2 * (r + 1 : ℤ) by push_cast; ring, epsParity_two_mul]
  have hlen : (cMax ((r + 1 + (r + 1) : ℕ) : ℤ) 0 -
      cMin ((r + 1 + (r + 1) : ℕ) : ℤ) 0 + 1).toNat = 3 * r + 2 := by
    rw [cMin_def, cMax_def, hen]; simp only [↓reduceIte]; omega
  rw [channelSizes_eq_map_kCount (by omega) le_rfl, hlen, list_range_map_add (3 * r) 2,
    flatMap_range'_three, show (r + 1 + (r + 1)) / 2 - 1 = r by omega,
    show List.range 2 = [0, 1] by decide]
  congr 1
  · refine List.map_congr_left fun u hu ↦ ?_
    rw [List.mem_range] at hu
    rw [cMin_def] at *
    simp only [↓reduceIte]
    rw [kCount_zero_toNat (by omega) (by rw [hen]; omega) (by omega), hen]
    rw [show ((r + 1 + (r + 1) : ℕ) : ℤ) + (2 - ((r + 1 + (r + 1) : ℕ) : ℤ) + (u : ℤ)) + 1 + 0 =
        3 * (1 : ℤ) + (u : ℤ) by push_cast; ring, ediv3_add]
    omega
  · simp only [List.map_cons, List.map_nil]
    have hc (w : ℕ) (hw : w ≤ 1) :
        (kCount ((r + 1 + (r + 1) : ℕ) : ℤ) 0
          (cMin ((r + 1 + (r + 1) : ℕ) : ℤ) 0 + ((3 * r + w : ℕ) : ℤ))).toNat =
          r + 1 + (r + 1) := by
      rw [cMin_def]; simp only [↓reduceIte]
      rw [kCount_zero_toNat (by omega) (by rw [hen]; omega) (by omega), hen]
      have hd : (((r + 1 + (r + 1) : ℕ) : ℤ) + (2 - ((r + 1 + (r + 1) : ℕ) : ℤ) +
          ((3 * r + w : ℕ) : ℤ)) + 1 + 0) / 3 = (r : ℤ) + 1 := by omega
      rw [hd]; omega
    rw [hc 0 (by omega), hc 1 (by omega)]

/-- Proposition 6.3 (`numchannels`, repaired `Shadows.tex:1534-1535`): channel sizes for `m = 0`,
odd `n ≥ 3` match `repairedNumChannelsZeroOdd n`. -/
theorem numchannels_zero_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    channelSizes n 0 = repairedNumChannelsZeroOdd n := by
  rcases hodd with ⟨a, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, a = r + 1 := ⟨a - 1, by omega⟩
  subst hr
  have hen : epsParity ((2 * (r + 1) + 1 : ℕ) : ℤ) = 1 := by
    rw [show ((2 * (r + 1) + 1 : ℕ) : ℤ) = 2 * (r + 1 : ℤ) + 1 by push_cast; ring,
      epsParity_two_mul_add_one]
  have hlen : (cMax ((2 * (r + 1) + 1 : ℕ) : ℤ) 0 -
      cMin ((2 * (r + 1) + 1 : ℕ) : ℤ) 0 + 1).toNat = 2 + (3 * r + 1) := by
    rw [cMin_def, cMax_def, hen]; simp only [↓reduceIte]; omega
  rw [channelSizes_eq_map_kCount (by omega) le_rfl, hlen, list_range_map_add 2 (3 * r + 1),
    list_range_map_add (3 * r) 1, show List.range 2 = [0, 1] by decide,
    show List.range 1 = [0] by decide, repairedNumChannelsZeroOdd_def,
    show (2 * (r + 1) + 1 - 1) / 2 - 1 = r by omega, flatMap_range'_three]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, ← List.append_assoc]
  have hc (t : ℕ) (ht : t ≤ 2 + 3 * r) :
      (kCount ((2 * (r + 1) + 1 : ℕ) : ℤ) 0
        (cMin ((2 * (r + 1) + 1 : ℕ) : ℤ) 0 + (t : ℤ))).toNat = 2 * (1 + (t + 1) / 3) := by
    rw [cMin_def]; simp only [↓reduceIte]
    rw [kCount_zero_toNat (by omega) (by rw [hen]; omega) (by omega), hen]
    have hq : (((2 * (r + 1) + 1 : ℕ) : ℤ) + (2 - ((2 * (r + 1) + 1 : ℕ) : ℤ) + (t : ℤ)) + 1 + 1) =
        3 * (1 : ℤ) + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hq, ediv3_add]; omega
  have h0 : (kCount ((2 * (r + 1) + 1 : ℕ) : ℤ) 0
      (cMin ((2 * (r + 1) + 1 : ℕ) : ℤ) 0 + ((0 : ℕ) : ℤ))).toNat = 2 := by
    rw [hc 0 (by omega)]
  have h1 : (kCount ((2 * (r + 1) + 1 : ℕ) : ℤ) 0
      (cMin ((2 * (r + 1) + 1 : ℕ) : ℤ) 0 + ((1 : ℕ) : ℤ))).toNat = 2 := by
    rw [hc 1 (by omega)]
  have hlast : (kCount ((2 * (r + 1) + 1 : ℕ) : ℤ) 0
      (cMin ((2 * (r + 1) + 1 : ℕ) : ℤ) 0 + ((2 + (3 * r + 0) : ℕ) : ℤ))).toNat =
      2 * (r + 1) + 1 + 1 := by
    rw [hc (2 + (3 * r + 0)) (by omega), show (2 + (3 * r + 0) + 1) / 3 = r + 1 by omega]; omega
  have hmid : (List.range (3 * r)).map (fun u ↦ (kCount ((2 * (r + 1) + 1 : ℕ) : ℤ) 0
      (cMin ((2 * (r + 1) + 1 : ℕ) : ℤ) 0 + ((2 + u : ℕ) : ℤ))).toNat) =
      (List.range (3 * r)).map (fun t ↦ 2 * (2 + t / 3)) := by
    refine List.map_congr_left fun u hu ↦ ?_
    rw [List.mem_range] at hu
    rw [hc (2 + u) (by omega), show (2 + u + 1) / 3 = u / 3 + 1 by omega]; omega
  rw [h0, h1, hlast, hmid]

private theorem map_range_five_chunks (a b s₁ s₂ : ℕ) (f : ℕ → ℕ)
    (hfA : ∀ u < 2 + 3 * a, f u = 2 * (s₁ + (u + 1) / 3))
    (hfB : ∀ v < 1 + 3 * b + 2, f (2 + 3 * a + v) = 2 * (s₂ + b + 1 - (v + 2) / 3)) :
    (List.range (2 + 3 * a + 1 + 3 * b + 2)).map f =
      [2 * s₁, 2 * s₁] ++
        ((List.range' (s₁ + 1) a).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
        [2 * (s₂ + b + 1)] ++
        (((List.range' (s₂ + 1) b).reverse).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
        [2 * s₂, 2 * s₂] := by
  rw [list_range_map_add (2 + 3 * a + 1 + 3 * b) 2,
    list_range_map_add (2 + 3 * a + 1) (3 * b),
    list_range_map_add (2 + 3 * a) 1, list_range_map_add 2 (3 * a),
    flatMap_range'_three, flatMap_range'_reverse_three]
  have h1 : (List.range 2).map f = [2 * s₁, 2 * s₁] := by
    rw [show List.range 2 = [0, 1] by decide]
    simp only [List.map_cons, List.map_nil, hfA 0 (by omega), hfA 1 (by omega),
      show (0 + 1) / 3 = 0 by decide, add_zero]
  have h2 : (List.range (3 * a)).map (fun j ↦ f (2 + j)) =
      (List.range (3 * a)).map (fun t ↦ 2 * (s₁ + 1 + t / 3)) := by
    refine List.map_congr_left fun u hu ↦ ?_
    rw [List.mem_range] at hu; rw [hfA (2 + u) (by omega)]; omega
  have h3 : (List.range 1).map (fun j ↦ f (2 + 3 * a + j)) = [2 * (s₂ + b + 1)] := by
    rw [show List.range 1 = [0] by decide, List.map_cons, List.map_nil, hfB 0 (by omega),
      show (0 + 2) / 3 = 0 by decide, Nat.sub_zero]
  have h4 : (List.range (3 * b)).map (fun j ↦ f (2 + 3 * a + 1 + j)) =
      (List.range (3 * b)).map (fun t ↦ 2 * (s₂ + 1 + b - 1 - t / 3)) := by
    refine List.map_congr_left fun u hu ↦ ?_
    rw [List.mem_range] at hu
    rw [show 2 + 3 * a + 1 + u = 2 + 3 * a + (1 + u) by omega, hfB (1 + u) (by omega)]
    have hdiv : (1 + u + 2) / 3 = u / 3 + 1 := by omega
    have hb : u / 3 ≤ b - 1 := by omega
    omega
  have h5 : (List.range 2).map (fun j ↦ f (2 + 3 * a + 1 + 3 * b + j)) = [2 * s₂, 2 * s₂] := by
    rw [show List.range 2 = [0, 1] by decide, List.map_cons, List.map_cons, List.map_nil]
    have hw0 := hfB (1 + 3 * b + 0) (by omega)
    have hw1 := hfB (1 + 3 * b + 1) (by omega)
    simp only [Nat.add_assoc] at hw0 hw1 ⊢
    rw [hw0, hw1]
    refine congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)
  rw [h1, h2, h3, h4, h5]

private theorem map_range_two_chunks (a b s₁ s₂ : ℕ) (f : ℕ → ℕ)
    (hfA : ∀ t < 3 * a, f t = 2 * (s₁ + t / 3))
    (hfB : ∀ u < 3 * b, f (3 * a + u) = 2 * (s₂ + b - 1 - u / 3)) :
    (List.range (3 * a + 3 * b)).map f =
      ((List.range' s₁ a).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
        (((List.range' s₂ b).reverse).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) := by
  rw [list_range_map_add (3 * a) (3 * b), flatMap_range'_three, flatMap_range'_reverse_three]
  congr 1
  · refine List.map_congr_left fun t ht ↦ ?_
    rw [List.mem_range] at ht; exact hfA t ht
  · refine List.map_congr_left fun u hu ↦ ?_
    rw [List.mem_range] at hu; exact hfB u hu

private theorem channelSizes_pos_even_m (a' b' rn : ℕ) (hrn : rn = 0 ∨ rn = 1) :
    channelSizes ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b' + 2 : ℕ) : ℤ) =
      [2 * (b' + 1 + rn), 2 * (b' + 1 + rn)] ++
        ((List.range' (b' + 2 + rn) a').flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
        [2 * (a' + b' + 2 + rn)] ++
        (((List.range' (a' + 2 + rn) b').reverse).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
        [2 * (a' + 1 + rn), 2 * (a' + 1 + rn)] := by
  have hen : epsParity ((2 * a' + 2 + rn : ℕ) : ℤ) = (rn : ℤ) := by
    rcases hrn with rfl | rfl
    · rw [show ((2 * a' + 2 + 0 : ℕ) : ℤ) = 2 * (a' + 1 : ℤ) by push_cast; ring,
        epsParity_two_mul]; rfl
    · rw [show ((2 * a' + 2 + 1 : ℕ) : ℤ) = 2 * (a' + 1 : ℤ) + 1 by push_cast; ring,
        epsParity_two_mul_add_one]; rfl
  have hem : epsParity ((2 * b' + 2 : ℕ) : ℤ) = 0 := by
    rw [show ((2 * b' + 2 : ℕ) : ℤ) = 2 * (b' + 1 : ℤ) by push_cast; ring, epsParity_two_mul]
  have hm0 : ((2 * b' + 2 : ℕ) : ℤ) ≠ 0 := by omega
  have hcMin : cMin ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b' + 2 : ℕ) : ℤ) =
      -(2 : ℤ) * a' - b' - 1 - rn := by
    rw [cMin_def, hem]; simp only [hm0, ↓reduceIte]; omega
  have hlen : (cMax ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b' + 2 : ℕ) : ℤ) -
      cMin ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b' + 2 : ℕ) : ℤ) + 1).toNat =
      2 + 3 * a' + 1 + 3 * b' + 2 := by
    rw [cMax_def, hcMin, hen]; simp only [hm0, ↓reduceIte]; rcases hrn with rfl | rfl <;> omega
  rw [channelSizes_eq_map_kCount (by omega) (by omega), hlen]
  have hfive := map_range_five_chunks a' b' (b' + 1 + rn) (a' + 1 + rn) (fun t : ℕ ↦
      (kCount ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b' + 2 : ℕ) : ℤ)
        (cMin ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b' + 2 : ℕ) : ℤ) + (t : ℤ))).toNat)
    (fun u hu ↦ by
      rw [kCount_pos_A_toNat (by omega) (by rw [hcMin, hem]; omega)
        (by rw [hcMin, hen, hem]; omega) (by rw [hcMin, hen]; omega), hcMin, hen]
      rw [show 2 * ((2 * a' + 2 + rn : ℕ) : ℤ) + 4 * ((2 * b' + 2 : ℕ) : ℤ) +
          2 * (-(2 : ℤ) * a' - b' - 1 - rn + (u : ℤ)) - 2 + 6 * (rn : ℤ) =
          6 * ((b' + 1 + rn : ℕ) : ℤ) + 2 * ((u + 1 : ℕ) : ℤ) by push_cast; ring,
        ediv6_add_two_mul]
      omega)
    (fun v hv ↦ by
      rw [kCount_pos_B_toNat (by omega) (by rw [hcMin, hen, hem]; omega)
        (by rw [hcMin, hen]; omega) (by rw [hcMin, hem]; omega), hcMin, hem]
      rw [show 4 * ((2 * a' + 2 + rn : ℕ) : ℤ) + 2 * ((2 * b' + 2 : ℕ) : ℤ) -
          2 * (-(2 : ℤ) * a' - b' - 1 - rn + ((2 + 3 * a' + v : ℕ) : ℤ)) + 2 - 2 * 0 =
          6 * ((a' + b' + 3 + rn : ℕ) : ℤ) - 2 - 2 * ((v + 2 : ℕ) : ℤ) by push_cast; ring,
        ediv6_sub_two_sub_two_mul]
      omega)
  rw [hfive, show b' + 1 + rn + 1 = b' + 2 + rn by omega,
    show a' + 1 + rn + b' + 1 = a' + b' + 2 + rn by omega,
    show a' + 1 + rn + 1 = a' + 2 + rn by omega]

private theorem channelSizes_pos_odd_m (a' b rn : ℕ) (hrn : rn = 0 ∨ rn = 1) :
    channelSizes ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ) =
      ((List.range' (b + 1 + rn) (a' + 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
        (((List.range' (a' + 1 + rn) b).reverse).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) := by
  have hen : epsParity ((2 * a' + 2 + rn : ℕ) : ℤ) = (rn : ℤ) := by
    rcases hrn with rfl | rfl
    · rw [show ((2 * a' + 2 + 0 : ℕ) : ℤ) = 2 * (a' + 1 : ℤ) by push_cast; ring,
        epsParity_two_mul]; rfl
    · rw [show ((2 * a' + 2 + 1 : ℕ) : ℤ) = 2 * (a' + 1 : ℤ) + 1 by push_cast; ring,
        epsParity_two_mul_add_one]; rfl
  have hem : epsParity ((2 * b + 1 : ℕ) : ℤ) = 1 := by
    rw [show ((2 * b + 1 : ℕ) : ℤ) = 2 * (b : ℤ) + 1 by push_cast; ring,
      epsParity_two_mul_add_one]
  have hm0 : ((2 * b + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hcMin : cMin ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ) =
      -(2 : ℤ) * a' - b - rn := by
    rw [cMin_def, hem]; simp only [hm0, ↓reduceIte]; omega
  have hlen : (cMax ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ) -
      cMin ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ) + 1).toNat =
      3 * (a' + 1) + 3 * b := by
    rw [cMax_def, hcMin, hen]; simp only [hm0, ↓reduceIte]; rcases hrn with rfl | rfl <;> omega
  rw [channelSizes_eq_map_kCount (by omega) (by omega), hlen]
  exact map_range_two_chunks (a' + 1) b (b + 1 + rn) (a' + 1 + rn) (fun t : ℕ ↦
      (kCount ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ)
        (cMin ((2 * a' + 2 + rn : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ) + (t : ℤ))).toNat)
    (fun t ht ↦ by
      rw [kCount_pos_A_toNat (by omega) (by rw [hcMin, hem]; omega)
        (by rw [hcMin, hen, hem]; omega) (by rw [hcMin, hen]; omega), hcMin, hen]
      rw [show 2 * ((2 * a' + 2 + rn : ℕ) : ℤ) + 4 * ((2 * b + 1 : ℕ) : ℤ) +
          2 * (-(2 : ℤ) * a' - b - rn + (t : ℤ)) - 2 + 6 * (rn : ℤ) =
          6 * ((b + 1 + rn : ℕ) : ℤ) + 2 * (t : ℤ) by push_cast; ring, ediv6_add_two_mul]
      omega)
    (fun u hu ↦ by
      rw [kCount_pos_B_toNat (by omega) (by rw [hcMin, hen, hem]; omega)
        (by rw [hcMin, hen]; omega) (by rw [hcMin, hem]; omega), hcMin, hem]
      rw [show 4 * ((2 * a' + 2 + rn : ℕ) : ℤ) + 2 * ((2 * b + 1 : ℕ) : ℤ) -
          2 * (-(2 : ℤ) * a' - b - rn + ((3 * (a' + 1) + u : ℕ) : ℤ)) + 2 - 2 * 1 =
          6 * ((a' + 1 + rn + b : ℕ) : ℤ) - 2 - 2 * (u : ℤ) by push_cast; ring,
        ediv6_sub_two_sub_two_mul]
      have hub : u / 3 ≤ b - 1 := by omega
      omega)

/-- Proposition 6.3 (`numchannels`, `Shadows.tex:1539`): channel sizes for `m ≥ 1`, even `n`, even
`m`. -/
theorem numchannels_pos_even_even {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_ev : Even n)
    (hm_ev : Even m) :
    channelSizes n m = [m, m] ++
      ((List.range' (m / 2 + 1) (n / 2 - 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
      [n + m] ++
      (((List.range' (n / 2 + 1) (m / 2 - 1)).reverse).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
      [n, n] := by
  rcases hn_ev with ⟨a, rfl⟩; rcases hm_ev with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show a' + 1 + (a' + 1) = 2 * a' + 2 + 0 by omega,
    show b' + 1 + (b' + 1) = 2 * b' + 2 by omega, channelSizes_pos_even_m a' b' 0 (Or.inl rfl)]
  simp only [Nat.add_zero, show (2 * b' + 2) / 2 + 1 = b' + 2 by omega,
    show (2 * a' + 2) / 2 - 1 = a' by omega, show (2 * a' + 2) / 2 + 1 = a' + 2 by omega,
    show (2 * b' + 2) / 2 - 1 = b' by omega, show 2 * (b' + 1) = 2 * b' + 2 by omega,
    show 2 * (a' + b' + 2) = 2 * a' + 2 + (2 * b' + 2) by omega,
    show 2 * (a' + 1) = 2 * a' + 2 by omega]

/-- Proposition 6.3 (`numchannels`, `Shadows.tex:1541-1542`): channel sizes for `m ≥ 1`, even `n`,
odd `m`. -/
theorem numchannels_pos_even_odd {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_ev : Even n)
    (hm_odd : Odd m) :
    channelSizes n m =
      ((List.range' (m / 2 + 1) (n / 2)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
      (((List.range' (n / 2) ((m - 1) / 2)).reverse).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) := by
  rcases hn_ev with ⟨a, rfl⟩; rcases hm_odd with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show a' + 1 + (a' + 1) = 2 * a' + 2 + 0 by omega, channelSizes_pos_odd_m a' b 0 (Or.inl rfl)]
  simp only [Nat.add_zero, show (2 * b + 1) / 2 + 1 = b + 1 by omega,
    show (2 * a' + 2) / 2 = a' + 1 by omega, show (2 * b + 1 - 1) / 2 = b by omega]

/-- Proposition 6.3 (`numchannels`, `Shadows.tex:1546-1547`): channel sizes for `m ≥ 1`, odd `n`,
even `m`. -/
theorem numchannels_pos_odd_even {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_odd : Odd n)
    (hm_ev : Even m) :
    channelSizes n m = [m + 2, m + 2] ++
      ((List.range' (m / 2 + 2) ((n - 1) / 2 - 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
      [n + m + 1] ++
      (((List.range' ((n - 1) / 2 + 2) (m / 2 - 1)).reverse).flatMap
        fun k ↦ [2 * k, 2 * k, 2 * k]) ++
      [n + 1, n + 1] := by
  rcases hn_odd with ⟨a, rfl⟩; rcases hm_ev with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show 2 * (a' + 1) + 1 = 2 * a' + 2 + 1 by omega,
    show b' + 1 + (b' + 1) = 2 * b' + 2 by omega, channelSizes_pos_even_m a' b' 1 (Or.inr rfl)]
  simp only [show (2 * b' + 2) / 2 + 2 = b' + 2 + 1 by omega,
    show (2 * a' + 2 + 1 - 1) / 2 - 1 = a' by omega,
    show (2 * a' + 2 + 1 - 1) / 2 + 2 = a' + 2 + 1 by omega,
    show (2 * b' + 2) / 2 - 1 = b' by omega,
    show 2 * (b' + 1 + 1) = 2 * b' + 2 + 2 by omega,
    show 2 * (a' + b' + 2 + 1) = 2 * a' + 2 + 1 + (2 * b' + 2) + 1 by omega,
    show 2 * (a' + 1 + 1) = 2 * a' + 2 + 1 + 1 by omega]

/-- Proposition 6.3 (`numchannels`, `Shadows.tex:1548-1549`): channel sizes for `m ≥ 1`, odd `n`,
odd `m`. -/
theorem numchannels_pos_odd_odd {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_odd : Odd n)
    (hm_odd : Odd m) :
    channelSizes n m =
      ((List.range' ((m + 3) / 2) ((n - 1) / 2)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++
      (((List.range' ((n + 1) / 2) ((m - 1) / 2)).reverse).flatMap
        fun k ↦ [2 * k, 2 * k, 2 * k]) := by
  rcases hn_odd with ⟨a, rfl⟩; rcases hm_odd with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show 2 * (a' + 1) + 1 = 2 * a' + 2 + 1 by omega,
    channelSizes_pos_odd_m a' b 1 (Or.inr rfl)]
  simp only [show (2 * b + 1 + 3) / 2 = b + 1 + 1 by omega,
    show (2 * a' + 2 + 1 - 1) / 2 = a' + 1 by omega,
    show (2 * a' + 2 + 1 + 1) / 2 = a' + 1 + 1 by omega,
    show (2 * b + 1 - 1) / 2 = b by omega]

/-- Characterization of which `(α + β)`-channel `coord n m` belongs to. -/
theorem sameChannel_alphaBeta_coord_zero_iff (n m c : ℤ) :
    sameChannel rootAlphaBeta (coord n m) (coordEven 0 c) ↔
      if Even n then 2 * c = n + 2 * m else 2 * c = n - m - 1 - epsParity m := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, coord_of_even hn, sameChannel_alphaBeta_coordEven_zero_iff hn m c]
    omega
  · simp only [hn, ↓reduceIte]
    rw [coord_of_odd (Int.not_even_iff_odd.mp hn),
      sameChannel_alphaBeta_coordEven_zero_iff ((even_coordInv_fst_iff n m).mpr hn),
      coordInv_fst, coordInv_snd]
    omega

/-- The `(α + β)`-channel containing `coord n m` lies in `[cMin n m, cMax n m]` with exact size
and position matching Proposition 6.3 (`Shadows.tex:1532-1549`). -/
theorem coord_channel_mem_Icc {n m : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) :
    let c : ℤ := if Even n then (n + 2 * m) / 2 else (n - m - 1 - epsParity m) / 2
    cMin n m ≤ c ∧ c ≤ cMax n m ∧
    sameChannel rootAlphaBeta (coord n m) (coordEven 0 c) ∧
    (channelSizes n m)[(c - cMin n m).toNat]? = some (kCount n m c).toNat := by
  intro c
  have hchan : sameChannel rootAlphaBeta (coord n m) (coordEven 0 c) := by
    rw [sameChannel_alphaBeta_coord_zero_iff]
    dsimp only [c]
    rcases parity_split n with ⟨qn, rn, rfl, hen, hrn⟩
    rcases parity_split m with ⟨qm, rm, rfl, hem, hrm⟩
    rcases hrn with rfl | rfl
    · have hev : Even (2 * qn + 0) := ⟨qn, by ring⟩
      simp only [hev, ↓reduceIte]; omega
    · have hno : ¬Even (2 * qn + 1) := Int.not_even_iff_odd.mpr ⟨qn, rfl⟩
      simp only [hno, ↓reduceIte, hem]; rcases hrm with rfl | rfl <;> omega
  have hmem : cMin n m ≤ c ∧ c ≤ cMax n m := by
    dsimp only [c]
    rcases parity_split n with ⟨qn, rn, rfl, hen, hrn⟩
    rcases parity_split m with ⟨qm, rm, rfl, hem, hrm⟩
    rw [cMin_def, cMax_def, hen, hem]
    rcases hrn with rfl | rfl
    · have hev : Even (2 * qn + 0) := ⟨qn, by ring⟩
      simp only [hev, ↓reduceIte]
      rcases hrm with rfl | rfl <;> split_ifs <;> omega
    · have hno : ¬Even (2 * qn + 1) := Int.not_even_iff_odd.mpr ⟨qn, rfl⟩
      simp only [hno, ↓reduceIte]
      rcases hrm with rfl | rfl <;> split_ifs <;> omega
  refine ⟨hmem.1, hmem.2, hchan, ?_⟩
  rw [channelSizes_eq_map_kCount hn hm, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some]
  rw [show cMin n m + ((c - cMin n m).toNat : ℤ) = c by omega]

/-! ### 3. Corollary 6.4 (`S_{n, m}`, `Shadows.tex:1560-1569`) -/

private theorem sum_flatMap_triple_two_mul (s r : ℕ) :
    ((List.range' s r).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]).sum =
      3 * r * (2 * s + r - 1) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [List.range', List.flatMap_cons, List.sum_append, ih (s + 1)]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    cases r with
    | zero => simp; ring
    | succ k =>
      have h1 : 2 * (s + 1) + (k + 1) - 1 = 2 * s + k + 2 := by omega
      have h2 : 2 * s + (k + 1 + 1) - 1 = 2 * s + k + 1 := by omega
      rw [h1, h2]; ring

private theorem sum_reverse_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    ((l.reverse).flatMap f).sum = (l.flatMap f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.reverse_cons, List.flatMap_append, List.sum_append, ih, add_comm]

private theorem nat_card_div_four_of_mul {c r : ℕ} (h : 4 * c = r) : c = r / 4 ∧ 4 * c = r :=
  ⟨by rw [← h, Nat.mul_div_right _ (by decide)], h⟩

/-- Corollary 6.4 (`m = 0`, even `n ≥ 2`): `|Sh (coord n 0)| = (3n² + 2n) / 4`. -/
theorem card_Sh_coord_zero_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    Nat.card (Sh (coord n 0)) = (3 * n ^ 2 + 2 * n) / 4 ∧
      4 * Nat.card (Sh (coord n 0)) = 3 * n ^ 2 + 2 * n := by
  refine nat_card_div_four_of_mul ?_
  rw [← sum_channelSizes (n := n) (m := 0) (by omega) le_rfl, numchannels_zero_even hn hev]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, sum_flatMap_triple_two_mul]
  rcases hev with ⟨a, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [show (k + 1 + (k + 1)) / 2 - 1 = k by omega, show 2 * 1 + k - 1 = k + 1 by omega]
  ring

/-- Corollary 6.4 (`m = 0`, odd `n ≥ 3`): `|Sh (coord n 0)| = (3n² + 4n - 7) / 4`. -/
theorem card_Sh_coord_zero_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    Nat.card (Sh (coord n 0)) = (3 * n ^ 2 + 4 * n - 7) / 4 ∧
      4 * Nat.card (Sh (coord n 0)) = 3 * n ^ 2 + 4 * n - 7 := by
  refine nat_card_div_four_of_mul ?_
  rw [← sum_channelSizes (n := n) (m := 0) (by omega) le_rfl, numchannels_zero_odd hn hodd,
    repairedNumChannelsZeroOdd_def]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, sum_flatMap_triple_two_mul]
  rcases hodd with ⟨a, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [show (2 * (k + 1) + 1 - 1) / 2 - 1 = k by omega, show 2 * 2 + k - 1 = k + 3 by omega]
  have hle : 7 ≤ 3 * (2 * (k + 1) + 1) ^ 2 + 4 * (2 * (k + 1) + 1) := by nlinarith
  have hsum : 4 * (2 + 2 + 3 * k * (k + 3) + (2 * (k + 1) + 1 + 1)) + 7 =
      3 * (2 * (k + 1) + 1) ^ 2 + 4 * (2 * (k + 1) + 1) := by ring
  omega

/-- Corollary 6.4 (even `n`, even `m`): `|Sh (coord n m)| = (12nm + 3n² + 3m² - 6n - 6m) / 4`. -/
theorem card_Sh_coord_pos_even_even {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_ev : Even n)
    (hm_ev : Even m) :
    Nat.card (Sh (coord n m)) = (12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 6 * n - 6 * m) / 4 ∧
      4 * Nat.card (Sh (coord n m)) = 12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 6 * n - 6 * m := by
  refine nat_card_div_four_of_mul ?_
  rw [← sum_channelSizes (n := n) (m := m) (by omega) (by omega),
    numchannels_pos_even_even hn hm hn_ev hm_ev]
  simp only [List.sum_append, sum_reverse_flatMap, sum_flatMap_triple_two_mul, List.sum_cons,
    List.sum_nil, add_zero]
  rcases hn_ev with ⟨a, rfl⟩; rcases hm_ev with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show (a' + 1 + (a' + 1)) / 2 - 1 = a' by omega,
    show (b' + 1 + (b' + 1)) / 2 + 1 = b' + 2 by omega,
    show (a' + 1 + (a' + 1)) / 2 + 1 = a' + 2 by omega,
    show (b' + 1 + (b' + 1)) / 2 - 1 = b' by omega,
    show 2 * (b' + 2) + a' - 1 = 2 * b' + a' + 3 by omega,
    show 2 * (a' + 2) + b' - 1 = 2 * a' + b' + 3 by omega]
  have hle : 6 * (a' + 1 + (a' + 1)) + 6 * (b' + 1 + (b' + 1)) ≤
      12 * (a' + 1 + (a' + 1)) * (b' + 1 + (b' + 1)) + 3 * (a' + 1 + (a' + 1)) ^ 2 +
        3 * (b' + 1 + (b' + 1)) ^ 2 := by nlinarith
  have hsum : 4 * (b' + 1 + (b' + 1) + (b' + 1 + (b' + 1)) + 3 * a' * (2 * b' + a' + 3) +
      (a' + 1 + (a' + 1) + (b' + 1 + (b' + 1))) + 3 * b' * (2 * a' + b' + 3) +
      (a' + 1 + (a' + 1) + (a' + 1 + (a' + 1)))) +
      6 * (a' + 1 + (a' + 1)) + 6 * (b' + 1 + (b' + 1)) =
      12 * (a' + 1 + (a' + 1)) * (b' + 1 + (b' + 1)) + 3 * (a' + 1 + (a' + 1)) ^ 2 +
        3 * (b' + 1 + (b' + 1)) ^ 2 := by ring
  omega

/-- Corollary 6.4 (even `n`, odd `m`): `|Sh (coord n m)| = (12nm + 3n² + 3m² - 6n - 12m + 9) / 4`.
-/
theorem card_Sh_coord_pos_even_odd {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_ev : Even n)
    (hm_odd : Odd m) :
    Nat.card (Sh (coord n m)) =
        (12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 6 * n - 12 * m + 9) / 4 ∧
      4 * Nat.card (Sh (coord n m)) =
        12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 6 * n - 12 * m + 9 := by
  refine nat_card_div_four_of_mul ?_
  rw [← sum_channelSizes (n := n) (m := m) (by omega) (by omega),
    numchannels_pos_even_odd hn hm hn_ev hm_odd]
  simp only [List.sum_append, sum_reverse_flatMap, sum_flatMap_triple_two_mul]
  rcases hn_ev with ⟨a, rfl⟩; rcases hm_odd with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show (2 * b + 1) / 2 + 1 = b + 1 by omega,
    show (a' + 1 + (a' + 1)) / 2 = a' + 1 by omega,
    show (2 * b + 1 - 1) / 2 = b by omega,
    show 2 * (b + 1) + (a' + 1) - 1 = 2 * b + a' + 2 by omega,
    show 2 * (a' + 1) + b - 1 = 2 * a' + b + 1 by omega]
  have hle : 6 * (a' + 1 + (a' + 1)) + 12 * (2 * b + 1) ≤
      12 * (a' + 1 + (a' + 1)) * (2 * b + 1) + 3 * (a' + 1 + (a' + 1)) ^ 2 +
        3 * (2 * b + 1) ^ 2 := by nlinarith
  have hsum : 4 * (3 * (a' + 1) * (2 * b + a' + 2) + 3 * b * (2 * a' + b + 1)) +
      6 * (a' + 1 + (a' + 1)) + 12 * (2 * b + 1) =
      12 * (a' + 1 + (a' + 1)) * (2 * b + 1) + 3 * (a' + 1 + (a' + 1)) ^ 2 +
        3 * (2 * b + 1) ^ 2 + 9 := by ring
  omega

/-- Corollary 6.4 (odd `n`, even `m`): `|Sh (coord n m)| = (12nm + 3n² + 3m² - 6m - 11) / 4`. -/
theorem card_Sh_coord_pos_odd_even {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_odd : Odd n)
    (hm_ev : Even m) :
    Nat.card (Sh (coord n m)) = (12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 6 * m - 11) / 4 ∧
      4 * Nat.card (Sh (coord n m)) = 12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 6 * m - 11 := by
  refine nat_card_div_four_of_mul ?_
  rw [← sum_channelSizes (n := n) (m := m) (by omega) (by omega),
    numchannels_pos_odd_even hn hm hn_odd hm_ev]
  simp only [List.sum_append, sum_reverse_flatMap, sum_flatMap_triple_two_mul, List.sum_cons,
    List.sum_nil, add_zero]
  rcases hn_odd with ⟨a, rfl⟩; rcases hm_ev with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show (b' + 1 + (b' + 1)) / 2 + 2 = b' + 3 by omega,
    show (2 * (a' + 1) + 1 - 1) / 2 - 1 = a' by omega,
    show (2 * (a' + 1) + 1 - 1) / 2 + 2 = a' + 3 by omega,
    show (b' + 1 + (b' + 1)) / 2 - 1 = b' by omega,
    show 2 * (b' + 3) + a' - 1 = 2 * b' + a' + 5 by omega,
    show 2 * (a' + 3) + b' - 1 = 2 * a' + b' + 5 by omega]
  have hle : 6 * (b' + 1 + (b' + 1)) + 11 ≤
      12 * (2 * (a' + 1) + 1) * (b' + 1 + (b' + 1)) + 3 * (2 * (a' + 1) + 1) ^ 2 +
        3 * (b' + 1 + (b' + 1)) ^ 2 := by nlinarith
  have hsum : 4 * (b' + 1 + (b' + 1) + 2 + (b' + 1 + (b' + 1) + 2) +
      3 * a' * (2 * b' + a' + 5) + (2 * (a' + 1) + 1 + (b' + 1 + (b' + 1)) + 1) +
      3 * b' * (2 * a' + b' + 5) + (2 * (a' + 1) + 1 + 1 + (2 * (a' + 1) + 1 + 1))) +
      6 * (b' + 1 + (b' + 1)) + 11 =
      12 * (2 * (a' + 1) + 1) * (b' + 1 + (b' + 1)) + 3 * (2 * (a' + 1) + 1) ^ 2 +
        3 * (b' + 1 + (b' + 1)) ^ 2 := by ring
  omega

/-- Corollary 6.4 (odd `n`, odd `m`): `|Sh (coord n m)| = (12nm + 3n² + 3m² - 12m - 6) / 4`. -/
theorem card_Sh_coord_pos_odd_odd {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hn_odd : Odd n)
    (hm_odd : Odd m) :
    Nat.card (Sh (coord n m)) = (12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 12 * m - 6) / 4 ∧
      4 * Nat.card (Sh (coord n m)) = 12 * n * m + 3 * n ^ 2 + 3 * m ^ 2 - 12 * m - 6 := by
  refine nat_card_div_four_of_mul ?_
  rw [← sum_channelSizes (n := n) (m := m) (by omega) (by omega),
    numchannels_pos_odd_odd hn hm hn_odd hm_odd]
  simp only [List.sum_append, sum_reverse_flatMap, sum_flatMap_triple_two_mul]
  rcases hn_odd with ⟨a, rfl⟩; rcases hm_odd with ⟨b, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show (2 * b + 1 + 3) / 2 = b + 2 by omega,
    show (2 * (a' + 1) + 1 - 1) / 2 = a' + 1 by omega,
    show (2 * (a' + 1) + 1 + 1) / 2 = a' + 2 by omega,
    show (2 * b + 1 - 1) / 2 = b by omega,
    show 2 * (b + 2) + (a' + 1) - 1 = 2 * b + a' + 4 by omega,
    show 2 * (a' + 2) + b - 1 = 2 * a' + b + 3 by omega]
  have hle : 12 * (2 * b + 1) + 6 ≤
      12 * (2 * (a' + 1) + 1) * (2 * b + 1) + 3 * (2 * (a' + 1) + 1) ^ 2 +
        3 * (2 * b + 1) ^ 2 := by nlinarith
  have hsum : 4 * (3 * (a' + 1) * (2 * b + a' + 4) + 3 * b * (2 * a' + b + 3)) +
      12 * (2 * b + 1) + 6 =
      12 * (2 * (a' + 1) + 1) * (2 * b + 1) + 3 * (2 * (a' + 1) + 1) ^ 2 +
        3 * (2 * b + 1) ^ 2 := by ring
  omega

/-! ### 4. Theorem 1.2, Linear-Time Bruhat Decision, and Concrete Examples -/

/-- Computable parity indicator `ε_k` (`0` if `k` is even, `1` if `k` is odd). -/
def epsParityComp (k : ℤ) : ℤ :=
  if k % 2 = 0 then 0 else 1

/-- Unfolding lemma for `epsParityComp`. -/
theorem epsParityComp_def (k : ℤ) : epsParityComp k = if k % 2 = 0 then 0 else 1 := by rfl

/-- Agreement between `epsParityComp` and `epsParity`. -/
theorem epsParityComp_eq (k : ℤ) : epsParityComp k = epsParity k := by
  simp only [epsParityComp_def, epsParity_def, Int.even_iff]

/-- Computable mirror of `kCount`. -/
def kCountComp (n m c : ℤ) : ℤ :=
  let en := epsParityComp n
  let em := epsParityComp m
  if m = 0 then
    if 4 - 2 * n ≤ 2 * c ∧ 2 * c ≤ n - en then 2 * ((n + c + 1 + en) / 3) else 0
  else if 4 - 2 * n - m + em ≤ 2 * c ∧ 2 * c ≤ n - m - 2 * en + 3 * em - en * em then
    2 * ((2 * n + 4 * m + 2 * c - 2 + 6 * en) / 6)
  else if n - m + 2 - 3 * en + 3 * em ≤ 2 * c ∧ 2 * c ≤ n + 2 * m - 3 * en then
    2 * ((4 * n + 2 * m - 2 * c + 2 - 2 * em) / 6)
  else 0

/-- Unfolding lemma for `kCountComp`. -/
theorem kCountComp_def (n m c : ℤ) : kCountComp n m c =
    let en := epsParityComp n
    let em := epsParityComp m
    if m = 0 then
      if 4 - 2 * n ≤ 2 * c ∧ 2 * c ≤ n - en then 2 * ((n + c + 1 + en) / 3) else 0
    else if 4 - 2 * n - m + em ≤ 2 * c ∧ 2 * c ≤ n - m - 2 * en + 3 * em - en * em then
      2 * ((2 * n + 4 * m + 2 * c - 2 + 6 * en) / 6)
    else if n - m + 2 - 3 * en + 3 * em ≤ 2 * c ∧ 2 * c ≤ n + 2 * m - 3 * en then
      2 * ((4 * n + 2 * m - 2 * c + 2 - 2 * em) / 6)
    else 0 := by rfl

/-- Agreement between `kCountComp` and `kCount`. -/
theorem kCountComp_eq (n m c : ℤ) : kCountComp n m c = kCount n m c := by
  simp only [kCountComp_def, kCount_def, epsParityComp_eq]

/-- Computable boolean shadow-box membership test (`shadowscondition`). -/
def inShadowBoxBool (n m i j : ℤ) : Bool :=
  let k := kCountComp n m ((i + 2 * j) / 2)
  decide (2 - k ≤ i ∧ i ≤ k)

/-- Unfolding lemma for `inShadowBoxBool`. -/
theorem inShadowBoxBool_def (n m i j : ℤ) :
    inShadowBoxBool n m i j =
      decide (2 - kCountComp n m ((i + 2 * j) / 2) ≤ i ∧ i ≤ kCountComp n m ((i + 2 * j) / 2)) := by
  rfl

/-- `inShadowBoxBool n m i j = true` iff `inShadowBox n m i j`. -/
theorem inShadowBoxBool_eq_true_iff (n m i j : ℤ) :
    inShadowBoxBool n m i j = true ↔ inShadowBox n m i j := by
  simp only [inShadowBoxBool_def, inShadowBox_def, kCountComp_eq, decide_eq_true_eq]

/-- Computable coordinate action of the diagram automorphism `shiftAut k` on even coordinates. -/
def shiftCoords (k : ZMod 3) (p : ℤ × ℤ) : ℤ × ℤ :=
  if k = 0 then p
  else if k = 1 then (-p.1 - p.2 + epsParityComp p.2, p.1 - epsParityComp p.2)
  else (p.2 + epsParityComp p.2, -p.1 - p.2)

/-- Unfolding lemma for `shiftCoords`. -/
theorem shiftCoords_def (k : ZMod 3) (p : ℤ × ℤ) : shiftCoords k p =
    if k = 0 then p
    else if k = 1 then (-p.1 - p.2 + epsParityComp p.2, p.1 - epsParityComp p.2)
    else (p.2 + epsParityComp p.2, -p.1 - p.2) := by rfl

/-- Linear-time decision procedure for Bruhat order `x ≤ y` on reduced words in `Ã₂`
(`Shadows.tex:1630-1635`). -/
def bruhatLEDec (x y : List (ZMod 3)) : Bool :=
  if !(decide (x.length ≤ y.length)) then false
  else if y.isEmpty then true
  else
    let (nx, mx) := wordsToCoordsLinear x
    let (ny, my) := wordsToCoordsLinear y
    let k : ZMod 3 :=
      if 0 < ny ∧ -ny ≤ my then 0 else if ny ≤ 0 ∧ 0 < my then 2 else 1
    let (nx', mx') := shiftCoords k (nx, mx)
    let (ny', my') := shiftCoords k (ny, my)
    if 0 ≤ my' then inShadowBoxBool ny' my' nx' mx'
    else
      let n₁ := ny' + my' + 1 - epsParityComp my'
      let m₁ := -my' - 1
      if 2 ≤ n₁ then inShadowBoxBool n₁ m₁ nx' mx'
      else if m₁ = 0 then decide ((nx' = 0 ∧ mx' = 0) ∨ (nx' = 2 ∧ mx' = -1))
      else inShadowBoxBool (m₁ + 1) 0 nx' (-nx' - mx')

/-- Unfolding lemma for `bruhatLEDec`. -/
theorem bruhatLEDec_def (x y : List (ZMod 3)) : bruhatLEDec x y =
    if !(decide (x.length ≤ y.length)) then false
    else if y.isEmpty then true
    else
      let (nx, mx) := wordsToCoordsLinear x
      let (ny, my) := wordsToCoordsLinear y
      let k : ZMod 3 :=
        if 0 < ny ∧ -ny ≤ my then 0 else if ny ≤ 0 ∧ 0 < my then 2 else 1
      let (nx', mx') := shiftCoords k (nx, mx)
      let (ny', my') := shiftCoords k (ny, my)
      if 0 ≤ my' then inShadowBoxBool ny' my' nx' mx'
      else
        let n₁ := ny' + my' + 1 - epsParityComp my'
        let m₁ := -my' - 1
        if 2 ≤ n₁ then inShadowBoxBool n₁ m₁ nx' mx'
        else if m₁ = 0 then decide ((nx' = 0 ∧ mx' = 0) ∨ (nx' = 2 ∧ mx' = -1))
        else inShadowBoxBool (m₁ + 1) 0 nx' (-nx' - mx') := by rfl

private theorem zmod3_cases_sh (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem shiftAut_zero_coordEven (n m : ℤ) :
    shiftAut 0 (coordEven n m) = coordEven n m := by
  rw [coordEven_def, shiftAut_wordProd]; simp

private theorem shiftAut_shiftCoords (k : ZMod 3) {p : ℤ × ℤ} (hp : Even p.1) :
    Even (shiftCoords k p).1 ∧
    shiftAut k (coordEven p.1 p.2) = coordEven (shiftCoords k p).1 (shiftCoords k p).2 := by
  rcases zmod3_cases_sh k with rfl | rfl | rfl
  · simp only [shiftCoords_def, ↓reduceIte]
    exact ⟨hp, shiftAut_zero_coordEven p.1 p.2⟩
  · simp only [shiftCoords_def, show (1 : ZMod 3) ≠ 0 by decide, ↓reduceIte, epsParityComp_eq]
    refine ⟨?_, shiftAut_one_coordEven hp p.2⟩
    rw [show -p.1 - p.2 + epsParity p.2 = -p.1 - (p.2 - epsParity p.2) by ring]
    exact hp.neg.sub (even_sub_epsParity p.2)
  · simp only [shiftCoords_def, show (2 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte, epsParityComp_eq]
    exact ⟨even_add_epsParity p.2, shiftAut_two_coordEven hp p.2⟩

private theorem region_shiftCoords_mem {ny my : ℤ} (hny : Even ny) (hne : (ny, my) ≠ (0, 0)) :
    let k : ZMod 3 := if 0 < ny ∧ -ny ≤ my then 0 else if ny ≤ 0 ∧ 0 < my then 2 else 1
    2 ≤ (shiftCoords k (ny, my)).1 ∧
      -(shiftCoords k (ny, my)).1 ≤ (shiftCoords k (ny, my)).2 := by
  intro k
  have hne' : ny ≠ 0 ∨ my ≠ 0 := by
    rw [← not_and_or]
    exact fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  rcases parity_split ny with ⟨qn, rn, hny_eq, _, hrn⟩
  rcases parity_split my with ⟨qm, rm, hmy_eq, hem, hrm⟩
  have hrn0 : rn = 0 := by
    rcases hrn with rfl | rfl
    · rfl
    · exfalso; exact Int.not_even_iff_odd.mpr ⟨qn, hny_eq⟩ hny
  subst hrn0; rw [add_zero] at hny_eq
  dsimp only [k]
  split_ifs with h0 h1 <;>
    simp only [shiftCoords_def, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte, epsParityComp_eq, hem]
  · omega
  · rcases hrm with rfl | rfl <;> omega
  · rcases hrm with rfl | rfl <;> omega

private theorem coord_one_zero_eq : coord 1 0 = s 0 ∧ coord 1 0 = coordEven 2 (-1) := by
  have h1 : coord 1 0 = coordEven 2 (-1) := by
    rw [coord_of_odd (by decide : Odd (1 : ℤ)), coordInv_fst, coordInv_snd, epsParity_zero]
    congr 1
  have h2 : coord 1 0 = s 0 := by
    rw [coord_eq_wordProd_normalFormWord le_rfl le_rfl]
    simp [normalFormWord_def, gammaWord_succ, gammaWord_zero, deltaWord_zero,
      cs.wordProd_cons, cs.wordProd_nil, ← s_def]
  exact ⟨h2, h1⟩

private theorem coordInv_fst_eq_one {ny' my' : ℤ} (hny' : Even ny') (h2 : -ny' ≤ my')
    (hn1 : ¬(2 ≤ ny' + my' + 1 - epsParityComp my')) :
    ny' + my' + 1 - epsParityComp my' = 1 := by
  rw [epsParityComp_eq] at hn1 ⊢
  obtain ⟨qn, rfl⟩ := hny'
  rcases parity_split my' with ⟨qm, rm, _, hem, hrm⟩
  rw [hem] at hn1 ⊢
  rcases hrm with rfl | rfl <;> omega

/-- Theorem 1.2 & Bruhat decision correctness (`Shadows.tex:99-104, 1630-1635`): for reduced
words `x, y : List (ZMod 3)`, `bruhatLEDec x y = true` iff `x ≤ y` in Bruhat order. -/
theorem bruhatLEDec_eq_true_iff {x y : List (ZMod 3)} (hx : cs.IsReduced x) (hy : cs.IsReduced y) :
    bruhatLEDec x y = true ↔ cs.BruhatLE (cs.wordProd x) (cs.wordProd y) := by
  rw [bruhatLEDec_def]
  by_cases hlen : x.length ≤ y.length
  · simp only [hlen, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hy0 : y.isEmpty
    · obtain rfl : y = [] := List.isEmpty_iff.mp hy0
      obtain rfl : x = [] := by simpa using hlen
      simp [cs.wordProd_nil, cs.bruhatLE_one_iff]
    · simp only [hy0, Bool.false_eq_true, ↓reduceIte]
      have hy_ne : y ≠ [] := fun h ↦ by simp [h] at hy0
      set nx := (wordsToCoordsLinear x).1; set mx := (wordsToCoordsLinear x).2
      set ny := (wordsToCoordsLinear y).1; set my := (wordsToCoordsLinear y).2
      have hx_ev : Even nx := by
        simpa only [nx, wordsToCoordsLinear_eq] using even_wordsToCoords x
      have hy_ev : Even ny := by
        simpa only [ny, wordsToCoordsLinear_eq] using even_wordsToCoords y
      have hpx : coordEven nx mx = cs.wordProd x := by
        simpa only [nx, mx, wordsToCoordsLinear_eq] using coordEven_wordsToCoords hx
      have hpy : coordEven ny my = cs.wordProd y := by
        simpa only [ny, my, wordsToCoordsLinear_eq] using coordEven_wordsToCoords hy
      have hne : (ny, my) ≠ (0, 0) := by
        intro h0
        obtain ⟨hn0, hm0⟩ := Prod.mk.inj h0
        have hleny : cs.length (cs.wordProd y) = 0 := by
          rw [← hpy, hn0, hm0, coordEven_zero_zero, cs.length_one]
        rw [hy.eq] at hleny
        exact hy_ne (List.eq_nil_of_length_eq_zero hleny)
      let k : ZMod 3 := if 0 < ny ∧ -ny ≤ my then 0 else if ny ≤ 0 ∧ 0 < my then 2 else 1
      obtain ⟨hnx', hshx⟩ := shiftAut_shiftCoords k hx_ev
      obtain ⟨hny', hshy⟩ := shiftAut_shiftCoords k hy_ev
      have hreg := region_shiftCoords_mem hy_ev hne
      dsimp only at hreg ⊢
      set nx' := (shiftCoords k (nx, mx)).1; set mx' := (shiftCoords k (nx, mx)).2
      set ny' := (shiftCoords k (ny, my)).1; set my' := (shiftCoords k (ny, my)).2
      have hbr_iff : cs.BruhatLE (cs.wordProd x) (cs.wordProd y) ↔
          coordEven nx' mx' ∈ Sh (coordEven ny' my') := by
        rw [← hpx, ← hpy, ← shiftAut_bruhatLE_iff k, hshx, hshy, ← mem_Sh_iff_bruhatLE]
      have hci_all :
          coordEven ny' my' = coord (ny' + my' + 1 - epsParityComp my') (-my' - 1) := by
        rw [← coord_of_even hny', ← coord_coordInv ny' my', coordInv_fst, coordInv_snd,
          epsParityComp_eq]
      rw [hbr_iff]
      split_ifs with hm_nn hn1 hm1
      · rw [inShadowBoxBool_eq_true_iff, ← mem_Sh_coord_iff_inShadowBox hreg.1 hm_nn hnx',
          coord_of_even hny']
      · rw [hci_all, inShadowBoxBool_eq_true_iff,
          ← mem_Sh_coord_iff_inShadowBox hn1 (by omega) hnx']
      · have hn1_eq := coordInv_fst_eq_one hny' hreg.2 hn1
        rw [hci_all, hn1_eq, hm1, Sh_coord_one_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
          ← coordEven_zero_zero, coord_one_zero_eq.1.symm.trans coord_one_zero_eq.2,
          decide_eq_true_eq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; rw [h1, h2]
          · right; rw [h1, h2]
        · rintro (h | h)
          · left; exact Prod.mk.inj (coordEven_injOn hnx' (by decide) h)
          · right; exact Prod.mk.inj (coordEven_injOn hnx' (by decide) h)
      · have hn1_eq := coordInv_fst_eq_one hny' hreg.2 hn1
        rw [hci_all, hn1_eq, ← swap12Aut_mem_Sh_iff, swap12Aut_coordEven hnx',
          swap12Aut_coord_one, inShadowBoxBool_eq_true_iff,
          ← mem_Sh_coord_iff_inShadowBox (by omega) le_rfl hnx']
  · simp only [hlen, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hbr
    rw [cs.bruhatLE_iff_exists_sublist_wordProd_eq hy] at hbr
    obtain ⟨σ, hσ, hprod⟩ := hbr
    have h1 := hσ.length_le
    have h2 := cs.length_wordProd_le σ
    rw [hprod, hx.eq] at h2
    omega

/-- Linear-time Bruhat comparison corollary (`Shadows.tex:1630-1635`): `bruhatLEDec` decides
Bruhat order `x ≤ y` on reduced words while `wordsToCoordsLinear` inspects at most `4 * y.length`
list entries in total. -/
theorem bruhatLEDec_linear_complexity {x y : List (ZMod 3)} (hx : cs.IsReduced x)
    (hy : cs.IsReduced y) :
    (bruhatLEDec x y = true ↔ cs.BruhatLE (cs.wordProd x) (cs.wordProd y)) ∧
      (x.length ≤ y.length →
        (decPrefixVisits x + x.length) + (decPrefixVisits y + y.length) ≤ 4 * y.length) := by
  refine ⟨bruhatLEDec_eq_true_iff hx hy, fun hlen ↦ ?_⟩
  have hx' := wordsToCoordsLinear_visits_le x
  have hy' := wordsToCoordsLinear_visits_le y
  omega

/-- Concrete example from `Shadows.tex:1524`: `(α + β)`-channel sizes of `Sh (coord 5 7)`. -/
theorem example_5_7_numchannels :
    channelSizes 5 7 = [10, 10, 10, 12, 12, 12, 10, 10, 10, 8, 8, 8, 6, 6, 6] := by
  change channelSizes ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) = _
  rw [numchannels_pos_odd_odd (n := 5) (m := 7) (by decide) (by decide) (by decide) (by decide)]
  decide

/-- Concrete example from `Shadows.tex:1526`: `coordEven (-4) 6 ∈ Sh (coord 5 7)`. -/
theorem example_neg4_6_mem_Sh_5_7 : coordEven (-4) 6 ∈ Sh (coord 5 7) := by
  rw [shadowscondition (by decide) (by decide) (by decide : Even (-4 : ℤ))]
  simp only [← kCountComp_eq]
  decide

end Papers.arxiv_2607_21054
