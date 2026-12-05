module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "Sharp Bounds for Discrete
   Cube Skeletons", arXiv:2607.15502v2, https://arxiv.org/abs/2607.15502. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_15502.Defs
public import Papers.arxiv_2607_15502.DigitSet

/-!
# Explicit Upper-Bound Carrier Construction for Discrete Cube Skeleta

This module formalizes the base-`h` carrier construction and the sharp `O_{n,k}(N ^ β)` upper bound
on `minSkeletonCard n k N` for filled discrete `k`-skeleta in `ℤⁿ` (`0 ≤ k < n`) in Lean with
standard axioms.

For base `h ≥ 2`, let `T_h = {1, …, h^{2n} - 1}` and `I_h = [-h^{2n}, 2h^{2n}] ∩ ℤ`. The finite
carrier `upperSkeletonCarrier n k h ⊂ ℤⁿ` is the union over all `k`-element coordinate subsets
`J ⊆ Fin n` of the product sets assigning `I_h` to free coordinates `j ∈ J` and the zero-digit set
`digitSet n h` to fixed coordinates `j ∉ J`. Whenever a center `x ∈ T_h ^ n` and radius
`1 ≤ r < h^{2n}` satisfy `x j - r ∈ digitSet n h` and `x j + r ∈ digitSet n h` for every `j`, the
skeleton `discreteCubeSkeleton k x r` is contained in `upperSkeletonCarrier n k h`. Choosing the
minimal `h ≥ 2` with `N ≤ (h^{2n} - 1)^n` yields `N` centers in `T_h ^ n` whose skeleta lie inside
`upperSkeletonCarrier n k h`, establishing `minSkeletonCard n k N ≤ C * N ^ skeletonExponent n k`.

## Main declarations

* `Papers.«arxiv-2607.15502».upperSkeletonCarrier`: the explicit finite carrier `B_h ⊂ ℤⁿ` built
  from coordinate products of `[-h^{2n}, 2h^{2n}] ∩ ℤ` on `k` free coordinates and `digitSet n h`
  on `n - k` fixed coordinates.
* `Papers.«arxiv-2607.15502».upperSkeletonCarrier_def`: definitional unfolding identity for
  `upperSkeletonCarrier`.
* `Papers.«arxiv-2607.15502».mem_upperSkeletonCarrier`: membership characterization for
  `upperSkeletonCarrier n k h`.
* `Papers.«arxiv-2607.15502».discreteCubeSkeleton_subset_upperSkeletonCarrier`: inclusion
  `discreteCubeSkeleton k x r ⊆ upperSkeletonCarrier n k h` for centers `x ∈ {1, …, h^{2n} - 1}^n`
  and radii `1 ≤ r < h^{2n}` placing `x j ∓ r` inside `digitSet n h`.
* `Papers.«arxiv-2607.15502».card_upperSkeletonCarrier_le`: union-product cardinality bound
  `(upperSkeletonCarrier n k h).card ≤ n.choose k * (digitSet n h).card ^ (n - k) *
  (3 * h ^ (2 * n) + 1) ^ k`.
* `Papers.«arxiv-2607.15502».exists_pos_const_minSkeletonCard_upper`: for `k < n`, existence of a
  constant `C > 0` such that `(minSkeletonCard n k N : ℝ) ≤ C * (N : ℝ) ^ skeletonExponent n k`
  for all `N ≥ 1`.

## Source correspondence

In `main.tex` (`arXiv:2607.15502v2`), Section 5:
* `\label{prop:upper}` (Proposition 5.2, carrier construction $B_h$ and upper bound on
  $F_{n,k}(N)$):
  `upperSkeletonCarrier`, `discreteCubeSkeleton_subset_upperSkeletonCarrier`,
  `card_upperSkeletonCarrier_le`, `exists_pos_const_minSkeletonCard_upper`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15502

/-- Explicit upper-bound lattice carrier `B_h ⊂ ℤⁿ`, defined as the union over all `k`-element
coordinate subsets `J ⊆ Fin n` of the Cartesian product assigning the integer interval
`[-h^{2n}, 2h^{2n}]` to coordinates `j ∈ J` and `digitSet n h` to coordinates `j ∉ J`. -/
def upperSkeletonCarrier (n k h : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun J ↦
    Fintype.piFinset fun j : Fin n ↦
      if j ∈ J then Finset.Icc (-(h : ℤ) ^ (2 * n)) (2 * (h : ℤ) ^ (2 * n))
      else digitSet n h

/-- Unfolding identity for `upperSkeletonCarrier`. -/
theorem upperSkeletonCarrier_def (n k h : ℕ) :
    upperSkeletonCarrier n k h =
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun J ↦
        Fintype.piFinset fun j : Fin n ↦
          if j ∈ J then Finset.Icc (-(h : ℤ) ^ (2 * n)) (2 * (h : ℤ) ^ (2 * n))
          else digitSet n h :=
  rfl

/-- A lattice point `y : Fin n → ℤ` belongs to `upperSkeletonCarrier n k h` if and only if there is
a `k`-element subset `J` of `Fin n` such that `-h^{2n} ≤ y j ≤ 2h^{2n}` for `j ∈ J` and
`y i ∈ digitSet n h` for `i ∉ J`. -/
@[simp, grind =]
theorem mem_upperSkeletonCarrier {n k h : ℕ} {y : Fin n → ℤ} :
    y ∈ upperSkeletonCarrier n k h ↔
      ∃ J : Finset (Fin n), J.card = k ∧
        (∀ j ∈ J, -(h : ℤ) ^ (2 * n) ≤ y j ∧ y j ≤ 2 * (h : ℤ) ^ (2 * n)) ∧
        ∀ i : Fin n, i ∉ J → y i ∈ digitSet n h := by
  rw [upperSkeletonCarrier_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨J, hJ, hy⟩
    rw [Finset.mem_powersetCard] at hJ
    rw [Fintype.mem_piFinset] at hy
    refine ⟨J, hJ.2, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · have hj' := hy j
      simp only [hj, ↓reduceIte, Finset.mem_Icc] at hj'
      exact hj'
    · have hi' := hy i
      simp only [hi, ↓reduceIte] at hi'
      exact hi'
  · rintro ⟨J, hJcard, hI, hD⟩
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    split_ifs with hj
    · exact Finset.mem_Icc.mpr (hI j hj)
    · exact hD j hj

/-- If a center `x : Fin n → ℤ` has coordinates in `{1, …, h^{2n} - 1}` and a positive integer
radius `1 ≤ r < h^{2n}` places both `x j - r` and `x j + r` inside `digitSet n h` for every `j`,
then the filled discrete `k`-skeleton `discreteCubeSkeleton k x r` is contained in
`upperSkeletonCarrier n k h`. -/
theorem discreteCubeSkeleton_subset_upperSkeletonCarrier {n k h r : ℕ} {x : Fin n → ℤ}
    (hx : ∀ j : Fin n, 1 ≤ x j ∧ x j < (h : ℤ) ^ (2 * n))
    (hr1 : 1 ≤ r) (hr2 : r < h ^ (2 * n))
    (hD : ∀ j : Fin n, x j - (r : ℤ) ∈ digitSet n h ∧ x j + (r : ℤ) ∈ digitSet n h) :
    discreteCubeSkeleton k x r ⊆ upperSkeletonCarrier n k h := by
  intro y hy
  rcases mem_discreteCubeSkeleton.mp hy with ⟨J, hJcard, hle, heq⟩
  have hr_pos : (1 : ℤ) ≤ (r : ℤ) := Nat.one_le_cast.mpr hr1
  have hr_lt : (r : ℤ) < (h : ℤ) ^ (2 * n) := by
    exact_mod_cast hr2
  refine mem_upperSkeletonCarrier.mpr ⟨J, hJcard, ?_, ?_⟩
  · intro j hj
    have hxj := hx j
    have hyj := abs_le.mp (hle j hj)
    omega
  · intro i hi
    have hyi := (abs_eq (by omega : (0 : ℤ) ≤ (r : ℤ))).mp (heq i hi)
    rcases hyi with hyi | hyi
    · have heq_add : y i = x i + (r : ℤ) := by omega
      rw [heq_add]
      exact (hD i).2
    · have heq_sub : y i = x i - (r : ℤ) := by omega
      rw [heq_sub]
      exact (hD i).1

/-- Union-product upper bound on the cardinality of `upperSkeletonCarrier n k h`:
`(upperSkeletonCarrier n k h).card ≤ n.choose k * (digitSet n h).card ^ (n - k) *
(3 * h ^ (2 * n) + 1) ^ k`. -/
theorem card_upperSkeletonCarrier_le (n k h : ℕ) :
    (upperSkeletonCarrier n k h).card ≤
      Nat.choose n k * (digitSet n h).card ^ (n - k) * (3 * h ^ (2 * n) + 1) ^ k := by
  let I_h : Finset ℤ := Finset.Icc (-(h : ℤ) ^ (2 * n)) (2 * (h : ℤ) ^ (2 * n))
  have hI_card : I_h.card = 3 * h ^ (2 * n) + 1 := by
    change (Finset.Icc (-(h : ℤ) ^ (2 * n)) (2 * (h : ℤ) ^ (2 * n))).card = 3 * h ^ (2 * n) + 1
    rw [Int.card_Icc, ← Nat.cast_pow]
    omega
  have hpiece : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Fintype.piFinset fun j : Fin n ↦ if j ∈ J then I_h else digitSet n h).card =
        (digitSet n h).card ^ (n - k) * (3 * h ^ (2 * n) + 1) ^ k := by
    intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    rw [Fintype.card_piFinset]
    simp_rw [apply_ite Finset.card]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hmem : ({x ∈ (Finset.univ : Finset (Fin n)) | x ∈ J}).card = k := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hJ.2
    have hnotMem : ({x ∈ (Finset.univ : Finset (Fin n)) | x ∉ J}).card = n - k := by
      have hsdiff : ({x ∈ (Finset.univ : Finset (Fin n)) | x ∉ J}) = Finset.univ \ J := by
        ext x
        simp
      rw [hsdiff, Finset.card_sdiff_of_subset hJ.1, Finset.card_fin, hJ.2]
    rw [hmem, hnotMem, hI_card, Nat.mul_comm]
  calc (upperSkeletonCarrier n k h).card
      ≤ ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Fintype.piFinset fun j : Fin n ↦ if j ∈ J then I_h else digitSet n h).card := by
        rw [upperSkeletonCarrier_def]
        exact Finset.card_biUnion_le
    _ = ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((digitSet n h).card ^ (n - k) * (3 * h ^ (2 * n) + 1) ^ k) :=
        Finset.sum_congr rfl hpiece
    _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card *
          ((digitSet n h).card ^ (n - k) * (3 * h ^ (2 * n) + 1) ^ k) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose n k * (digitSet n h).card ^ (n - k) * (3 * h ^ (2 * n) + 1) ^ k := by
        rw [Finset.card_powersetCard, Finset.card_fin, Nat.mul_assoc]

private lemma card_upperSkeletonCarrier_le_monomial {n k h : ℕ} (hkn : k < n) (hh : 2 ≤ h) :
    (upperSkeletonCarrier n k h).card ≤
      (Nat.choose n k * (2 * n * 4 ^ (2 * n - 1)) ^ (n - k) * 4 ^ k) *
        h ^ (2 * n ^ 2 - (n - k)) := by
  have hn : 1 ≤ n := by omega
  let C_dig : ℕ := 2 * n * 4 ^ (2 * n - 1)
  have hdig : (digitSet n h).card ^ (n - k) ≤ C_dig ^ (n - k) * h ^ ((2 * n - 1) * (n - k)) := by
    calc (digitSet n h).card ^ (n - k)
        ≤ (C_dig * h ^ (2 * n - 1)) ^ (n - k) :=
          Nat.pow_le_pow_left (card_digitSet_le_mul_pow hn hh) (n - k)
      _ = C_dig ^ (n - k) * h ^ ((2 * n - 1) * (n - k)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
  have hpow_pos : 1 ≤ h ^ (2 * n) := Nat.one_le_pow (2 * n) h (by omega)
  have hI : (3 * h ^ (2 * n) + 1) ^ k ≤ 4 ^ k * h ^ (2 * n * k) := by
    calc (3 * h ^ (2 * n) + 1) ^ k
        ≤ (4 * h ^ (2 * n)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 4 ^ k * h ^ (2 * n * k) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
  have hm : 2 * n - 1 + 1 = 2 * n := by omega
  have hkd : (n - k) + k = n := by omega
  have hexp : (2 * n - 1) * (n - k) + 2 * n * k = 2 * n ^ 2 - (n - k) := by
    apply Nat.eq_sub_of_add_eq
    calc (2 * n - 1) * (n - k) + 2 * n * k + (n - k)
        = (2 * n - 1 + 1) * (n - k) + 2 * n * k := by ring
      _ = 2 * n * (n - k) + 2 * n * k := by rw [hm]
      _ = 2 * n * ((n - k) + k) := by ring
      _ = 2 * n * n := by rw [hkd]
      _ = 2 * n ^ 2 := by ring
  calc (upperSkeletonCarrier n k h).card
      ≤ Nat.choose n k * (digitSet n h).card ^ (n - k) * (3 * h ^ (2 * n) + 1) ^ k :=
        card_upperSkeletonCarrier_le n k h
    _ ≤ Nat.choose n k * (C_dig ^ (n - k) * h ^ ((2 * n - 1) * (n - k))) *
          (4 ^ k * h ^ (2 * n * k)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hdig) hI
    _ = (Nat.choose n k * C_dig ^ (n - k) * 4 ^ k) *
          (h ^ ((2 * n - 1) * (n - k)) * h ^ (2 * n * k)) := by ring
    _ = (Nat.choose n k * C_dig ^ (n - k) * 4 ^ k) * h ^ (2 * n ^ 2 - (n - k)) := by
        rw [← Nat.pow_add, hexp]

private lemma cast_upper_exponent_eq {n k : ℕ} (hkn : k < n) :
    ((2 * n ^ 2 - (n - k) : ℕ) : ℝ) = ((2 * n ^ 2 : ℕ) : ℝ) * skeletonExponent n k := by
  have hsub_le : n - k ≤ 2 * n ^ 2 := by
    calc n - k ≤ n := Nat.sub_le n k
      _ ≤ n * n := Nat.le_mul_self n
      _ ≤ 2 * n ^ 2 := by
        have hnn : n * n = n ^ 2 := (sq n).symm
        omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hsub_le, Nat.cast_sub hkn.le, skeletonExponent_def]
  push_cast
  field_simp [hn_ne]

private lemma pow_two_mul_sq_le_mul_N {n h N : ℕ} (hn : 1 ≤ n) (hh2 : 2 ≤ h) (hN : 1 ≤ N)
    (hmin : ∀ m : ℕ, m < h → ¬ (2 ≤ m ∧ N ≤ (m ^ (2 * n) - 1) ^ n)) :
    h ^ (2 * n ^ 2) ≤ 2 ^ (n * (2 * n + 1)) * N := by
  rcases eq_or_lt_of_le hh2 with rfl | hh3
  · have hexp_le : 2 * n ^ 2 ≤ n * (2 * n + 1) := by
      calc 2 * n ^ 2 ≤ 2 * n ^ 2 + n := Nat.le_add_right _ _
        _ = n * (2 * n + 1) := by ring
    calc 2 ^ (2 * n ^ 2)
        ≤ 2 ^ (n * (2 * n + 1)) := Nat.pow_le_pow_right (by omega) hexp_le
      _ = 2 ^ (n * (2 * n + 1)) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (n * (2 * n + 1)) * N := Nat.mul_le_mul_left _ hN
  · let m : ℕ := h - 1
    have hm2 : 2 ≤ m := by omega
    have hm_lt : m < h := by omega
    have hnot : ¬ N ≤ (m ^ (2 * n) - 1) ^ n := fun hle ↦ hmin m hm_lt ⟨hm2, hle⟩
    have hN_gt : (m ^ (2 * n) - 1) ^ n ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge hnot)
    have hm_pow_ge : 2 ≤ m ^ (2 * n) := by
      calc 2 ≤ m := hm2
        _ = m ^ 1 := (Nat.pow_one m).symm
        _ ≤ m ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbase : h ^ (2 * n) ≤ 2 ^ (2 * n + 1) * (m ^ (2 * n) - 1) := by
      calc h ^ (2 * n)
          ≤ (2 * m) ^ (2 * n) := Nat.pow_le_pow_left (by omega) (2 * n)
        _ = 2 ^ (2 * n) * m ^ (2 * n) := Nat.mul_pow 2 m (2 * n)
        _ ≤ 2 ^ (2 * n) * (2 * (m ^ (2 * n) - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (2 * n + 1) * (m ^ (2 * n) - 1) := by ring
    calc h ^ (2 * n ^ 2)
        = (h ^ (2 * n)) ^ n := by
          rw [← Nat.pow_mul]
          congr 1
          ring
      _ ≤ (2 ^ (2 * n + 1) * (m ^ (2 * n) - 1)) ^ n := Nat.pow_le_pow_left hbase n
      _ = 2 ^ (n * (2 * n + 1)) * (m ^ (2 * n) - 1) ^ n := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
          congr 2
          ring
      _ ≤ 2 ^ (n * (2 * n + 1)) * N := Nat.mul_le_mul_left _ hN_gt

/-- For fixed integers `0 ≤ k < n`, there exists a constant `C > 0` such that
`(minSkeletonCard n k N : ℝ) ≤ C * (N : ℝ) ^ skeletonExponent n k` for every positive integer
`N ≥ 1`. -/
theorem exists_pos_const_minSkeletonCard_upper {n k : ℕ} (hkn : k < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (minSkeletonCard n k N : ℝ) ≤ C * (N : ℝ) ^ skeletonExponent n k := by
  classical
  have hn : 1 ≤ n := by omega
  let C₀ : ℕ := Nat.choose n k * (2 * n * 4 ^ (2 * n - 1)) ^ (n - k) * 4 ^ k
  have hC₀_pos : 0 < C₀ :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.choose_pos hkn.le)
        (Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))))
      (Nat.pow_pos (by omega))
  let β : ℝ := skeletonExponent n k
  have hβ_pos : 0 < β := skeletonExponent_pos hkn
  let C : ℝ := (C₀ : ℝ) * ((2 : ℝ) ^ (n * (2 * n + 1))) ^ β
  have hC_pos : 0 < C :=
    mul_pos (Nat.cast_pos.mpr hC₀_pos) (Real.rpow_pos_of_pos (by positivity) β)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hex : ∃ h : ℕ, 2 ≤ h ∧ N ≤ (h ^ (2 * n) - 1) ^ n := by
    refine ⟨N + 2, by omega, ?_⟩
    have hpow1 : N + 2 ≤ (N + 2) ^ (2 * n) := by
      calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (N + 2) ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    calc N ≤ N + 1 := Nat.le_succ N
      _ = (N + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (N + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
      _ ≤ ((N + 2) ^ (2 * n) - 1) ^ n := Nat.pow_le_pow_left (by omega) n
  let h : ℕ := Nat.find hex
  have hh_spec : 2 ≤ h ∧ N ≤ (h ^ (2 * n) - 1) ^ n := Nat.find_spec hex
  have hh2 : 2 ≤ h := hh_spec.1
  have hN_le : N ≤ (h ^ (2 * n) - 1) ^ n := hh_spec.2
  let T : Finset ℤ := Finset.Icc 1 ((h : ℤ) ^ (2 * n) - 1)
  have hT_card : T.card = h ^ (2 * n) - 1 := by
    have hpow_ge : 1 ≤ h ^ (2 * n) := Nat.one_le_pow (2 * n) h (by omega)
    change (Finset.Icc 1 ((h : ℤ) ^ (2 * n) - 1)).card = h ^ (2 * n) - 1
    rw [Int.card_Icc, ← Nat.cast_pow]
    omega
  let grid : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ T
  have hgrid_card : grid.card = (h ^ (2 * n) - 1) ^ n := by
    rw [Fintype.card_piFinset_const, hT_card]
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Finset.exists_subset_card_eq (hN_le.trans_eq hgrid_card.symm)
  have hx_bounds : ∀ x ∈ S, ∀ j : Fin n, 1 ≤ x j ∧ x j < (h : ℤ) ^ (2 * n) := by
    intro x hx j
    have hxj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hS_sub hx) j)
    omega
  have hrad_ex : ∀ x : Fin n → ℤ, ∃ r : ℕ, 1 ≤ r ∧
      (x ∈ S → r < h ^ (2 * n) ∧
        ∀ j : Fin n, x j - (r : ℤ) ∈ digitSet n h ∧ x j + (r : ℤ) ∈ digitSet n h) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨r, hr1, hr2, hD⟩ := exists_radius_mem_digitSet hn hh2 (hx_bounds x hx)
      exact ⟨r, hr1, fun _ ↦ ⟨hr2, hD⟩⟩
    · exact ⟨1, le_rfl, fun hxS ↦ absurd hxS hx⟩
  choose rad hrad1 hradS using hrad_ex
  have hmin_le : minSkeletonCard n k N ≤ (upperSkeletonCarrier n k h).card :=
    minSkeletonCard_le_of_card_eq hS_card (fun x _ ↦ hrad1 x) fun x hx ↦
      discreteCubeSkeleton_subset_upperSkeletonCarrier
        (hx_bounds x hx) (hrad1 x) (hradS x hx).1 (hradS x hx).2
  have hcard_mono : (upperSkeletonCarrier n k h).card ≤ C₀ * h ^ (2 * n ^ 2 - (n - k)) :=
    card_upperSkeletonCarrier_le_monomial hkn hh2
  have hh_pow_real : ((h ^ (2 * n ^ 2 - (n - k)) : ℕ) : ℝ) = ((h : ℝ) ^ (2 * n ^ 2)) ^ β := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, cast_upper_exponent_eq hkn,
      Real.rpow_mul (Nat.cast_nonneg h), Real.rpow_natCast]
  have hhN_nat : h ^ (2 * n ^ 2) ≤ 2 ^ (n * (2 * n + 1)) * N :=
    pow_two_mul_sq_le_mul_N hn hh2 hN (fun m hm ↦ Nat.find_min hex hm)
  have hhN_real : (h : ℝ) ^ (2 * n ^ 2) ≤ (2 : ℝ) ^ (n * (2 * n + 1)) * (N : ℝ) := by
    exact_mod_cast hhN_nat
  have hrpow_le : ((h : ℝ) ^ (2 * n ^ 2)) ^ β ≤
      ((2 : ℝ) ^ (n * (2 * n + 1))) ^ β * (N : ℝ) ^ β := by
    calc ((h : ℝ) ^ (2 * n ^ 2)) ^ β
        ≤ ((2 : ℝ) ^ (n * (2 * n + 1)) * (N : ℝ)) ^ β :=
          Real.rpow_le_rpow (by positivity) hhN_real hβ_pos.le
      _ = ((2 : ℝ) ^ (n * (2 * n + 1))) ^ β * (N : ℝ) ^ β :=
          Real.mul_rpow (by positivity) (by positivity)
  calc (minSkeletonCard n k N : ℝ)
      ≤ ((upperSkeletonCarrier n k h).card : ℝ) := Nat.cast_le.mpr hmin_le
    _ ≤ ((C₀ * h ^ (2 * n ^ 2 - (n - k)) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_mono
    _ = (C₀ : ℝ) * ((h ^ (2 * n ^ 2 - (n - k)) : ℕ) : ℝ) := Nat.cast_mul _ _
    _ = (C₀ : ℝ) * ((h : ℝ) ^ (2 * n ^ 2)) ^ β := by rw [hh_pow_real]
    _ ≤ (C₀ : ℝ) * (((2 : ℝ) ^ (n * (2 * n + 1))) ^ β * (N : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg C₀)
    _ = C * (N : ℝ) ^ β := by ring

end Papers.arxiv_2607_15502
