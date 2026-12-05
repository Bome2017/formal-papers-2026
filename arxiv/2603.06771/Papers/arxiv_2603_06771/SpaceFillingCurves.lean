module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Lemmas
public import Papers.arxiv_2603_06771.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space-Filling Curves: Recursiveness, 3D Morton, and Reverse-Gap Impossibility

This module formalizes Sections 4, 4.1, 4.2, and the reverse-SFC impossibility remark of
Section 5.2 in `arXiv:2603.06771` (`main.tex`):

- **Section 4 (`main.tex:446-463,529-540,567`)**: Every recursive SFC is bijective
  (`IsRecursiveSFC.bijective`), maps every octree node path at depth `d ≤ L` onto a single
  contiguous dyadic code interval `[b * 8^(L - d), (b + 1) * 8^(L - d))`
  (`IsRecursiveSFC.octantPath_code_interval`), and induces contiguous index ranges
  `[start, stop)` in any SFC-sorted point cloud (`sorted_code_interval_contiguous`).
- **Section 4.1 (`main.tex:503-512`)**: 3D Morton (Z-order) bit-interleaving encoding and
  decoding (`mortonEquiv`), the worked example `C_M(3, 7, 2) = 190` at `L = 3` (`main.tex:509`),
  recursiveness for all `l` (`isRecursiveSFC_morton`), and discontinuity for all `l ≥ 2`
  (`not_isContinuousSFC_morton`).
- **Section 5.2 (`main.tex:609`)**: Impossibility of a continuous / bounded-gap reverse SFC map
  `S_l → [0, 2^(3l))` (`no_unit_step_reverse_sfc`, `exists_adj_code_gap_ge`,
  `sfc_reverse_gap_unbounded`), proving via a 3-axis grid Poincaré bound that every bijection
  `S_l ≃ Fin (2^(3l))` exhibits orthogonally adjacent cells with code gap at least
  `2^(2l) / 12`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_06771

private theorem two_pow_three_mul (l : ℕ) : 2 ^ (3 * l) = 8 ^ l := by
  rw [pow_mul]
  rfl

/-! ### 1. General Recursive SFC Bijectivity and Octant Contiguity (Sections 4 & 5.1) -/

/-- Every recursive SFC of level `l` is automatically bijective (`main.tex:446-453`). -/
theorem IsRecursiveSFC.bijective {l : ℕ} {C : Grid3D l → Fin (2 ^ (3 * l))}
    (hC : IsRecursiveSFC l C) : Function.Bijective C := by
  induction l with
  | zero =>
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u v _ ↦ ?_, by rw [card_grid3D, Fintype.card_fin]⟩
    funext j
    exact Fin.ext (by have := (u j).isLt; have := (v j).isLt; omega)
  | succ l ih =>
    obtain ⟨π, Csub, hsub, hformula⟩ := isRecursiveSFC_succ_iff.mp hC
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u v huv ↦ ?_, by rw [card_grid3D, Fintype.card_fin]⟩
    have hu : u = octantEmbed (π (π.symm (gridTopOctant u))) (gridLocalCell u) := by
      simp
    have hv : v = octantEmbed (π (π.symm (gridTopOctant v))) (gridLocalCell v) := by
      simp
    set i₁ : Fin 8 := π.symm (gridTopOctant u)
    set i₂ : Fin 8 := π.symm (gridTopOctant v)
    have hval : i₁.val * 2 ^ (3 * l) + (Csub (π i₁) (gridLocalCell u)).val =
        i₂.val * 2 ^ (3 * l) + (Csub (π i₂) (gridLocalCell v)).val := by
      rw [← hformula i₁ (gridLocalCell u), ← hformula i₂ (gridLocalCell v), ← hu, ← hv, huv]
    have hpos : 0 < 2 ^ (3 * l) := pow_pos (by decide) (3 * l)
    have hr₁ := (Csub (π i₁) (gridLocalCell u)).isLt
    have hr₂ := (Csub (π i₂) (gridLocalCell v)).isLt
    have hi_val : i₁.val = i₂.val := by
      have hdiv := congrArg (· / 2 ^ (3 * l)) hval
      rw [Nat.mul_comm i₁.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₁, Nat.add_zero,
        Nat.mul_comm i₂.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₂, Nat.add_zero] at hdiv
      exact hdiv
    have hi : i₁ = i₂ := Fin.ext hi_val
    have hsub_eq : Csub (π i₁) (gridLocalCell u) = Csub (π i₁) (gridLocalCell v) := by
      ext
      rw [hi] at hval ⊢
      omega
    have hloc : gridLocalCell u = gridLocalCell v := (ih (hsub (π i₁))).1 hsub_eq
    rw [hu, hv, hi, hloc]

/-- Package a recursive SFC as an explicit equivalence `Grid3D l ≃ Fin (2 ^ (3 * l))`. -/
noncomputable def IsRecursiveSFC.toEquiv {l : ℕ} {C : Grid3D l → Fin (2 ^ (3 * l))}
    (hC : IsRecursiveSFC l C) : Grid3D l ≃ Fin (2 ^ (3 * l)) :=
  Equiv.ofBijective C hC.bijective

/-- Octant box obtained by following a sequence of child octant indices from root box `B`. -/
noncomputable def octantPathBox (B : BoxIntegral.Box (Fin 3)) :
    List (Fin 8) → BoxIntegral.Box (Fin 3)
  | [] => B
  | oct :: rest => octantPathBox (subOctant B oct) rest

/-- Predicate characterizing whether a discrete grid cell `p ∈ Grid3D L` lies inside the
sub-octant specified by `path` of depth `path.length ≤ L`. -/
def memOctantPath : {L : ℕ} → (path : List (Fin 8)) → path.length ≤ L → Grid3D L → Prop
  | _, [], _, _ => True
  | 0, _ :: _, hlen, _ => False.elim (by simp at hlen)
  | _ + 1, oct :: rest, hlen, p =>
      gridTopOctant p = oct ∧ memOctantPath rest (Nat.le_of_succ_le_succ hlen) (gridLocalCell p)

/-- Continuous-to-discrete alignment along any octree path: if `p ∈ halfOpenBox (octantPathBox B
path)`, then its level-`L` discretisation satisfies `memOctantPath path`. -/
theorem discretizePoint_memOctantPath (B : BoxIntegral.Box (Fin 3)) :
    ∀ {L : ℕ} (path : List (Fin 8)) (hlen : path.length ≤ L) (p : EuclideanSpace ℝ (Fin 3)),
      p ∈ halfOpenBox (octantPathBox B path) → ∀ (hpB : p ∈ halfOpenBox B),
      memOctantPath path hlen (discretizePoint B L p hpB)
  | _, [], _, _, _, _ => by simp [memOctantPath]
  | 0, _ :: _, hlen, _, _, _ => False.elim (by simp at hlen)
  | l + 1, oct :: rest, hlen, p, hp, hpB => by
    have hsub : ∀ (B' : BoxIntegral.Box (Fin 3)) (r : List (Fin 8)),
        halfOpenBox (octantPathBox B' r) ⊆ halfOpenBox B' := by
      intro B' r
      induction r generalizing B' with
      | nil => exact Set.Subset.rfl
      | cons o rs ih =>
        exact Set.Subset.trans (ih (subOctant B' o)) (halfOpenBox_subOctant_subset B' o)
    have hpoct : p ∈ halfOpenBox (subOctant B oct) := hsub (subOctant B oct) rest hp
    have hdisc := discretizePoint_subOctant B l oct p hpoct
    change gridTopOctant (discretizePoint B (l + 1) p hpB) = oct ∧
      memOctantPath rest (Nat.le_of_succ_le_succ hlen)
        (gridLocalCell (discretizePoint B (l + 1) p hpB))
    have heq : discretizePoint B (l + 1) p hpB =
        octantEmbed oct (discretizePoint (subOctant B oct) l p hpoct) := hdisc
    rw [heq, gridTopOctant_octantEmbed, gridLocalCell_octantEmbed]
    exact ⟨rfl, discretizePoint_memOctantPath (subOctant B oct) rest
      (Nat.le_of_succ_le_succ hlen) p hp hpoct⟩

/-- Octant contiguity theorem (`main.tex:446-455,529-536,567`): under ANY recursive SFC `C` of
level `L`, every octree node path of depth `d ≤ L` corresponds to a single contiguous dyadic
code interval `[b * 8^(L - d), (b + 1) * 8^(L - d))` with `b < 8^d`. -/
theorem IsRecursiveSFC.octantPath_code_interval :
    ∀ {L : ℕ} {C : Grid3D L → Fin (2 ^ (3 * L))} (_hC : IsRecursiveSFC L C)
      (path : List (Fin 8)) (hlen : path.length ≤ L),
      ∃ b : ℕ, b < 8 ^ path.length ∧
        ∀ p : Grid3D L,
          memOctantPath path hlen p ↔
            b * 8 ^ (L - path.length) ≤ (C p).val ∧
              (C p).val < (b + 1) * 8 ^ (L - path.length)
  | L, C, _, [], _ => by
    refine ⟨0, by simp, fun p ↦ ?_⟩
    simp only [memOctantPath, List.length_nil, Nat.sub_zero, Nat.zero_mul, Nat.zero_le,
      Nat.zero_add, Nat.one_mul, true_and, true_iff]
    rw [← two_pow_three_mul]
    exact (C p).isLt
  | 0, _, _, _ :: _, hlen => False.elim (by simp at hlen)
  | l + 1, C, hC, oct :: rest, hlen => by
    obtain ⟨π, Csub, hsub, hformula⟩ := isRecursiveSFC_succ_iff.mp hC
    have hlen' : rest.length ≤ l := Nat.le_of_succ_le_succ hlen
    obtain ⟨b', hb', hiff'⟩ := (hsub oct).octantPath_code_interval rest hlen'
    set i : Fin 8 := π.symm oct
    refine ⟨i.val * 8 ^ rest.length + b', ?_, fun p ↦ ?_⟩
    · rw [List.length_cons, pow_succ']
      have hi : i.val + 1 ≤ 8 := i.isLt
      have hmul : (i.val + 1) * 8 ^ rest.length ≤ 8 * 8 ^ rest.length :=
        Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · set j : Fin 8 := π.symm (gridTopOctant p)
      have hp_eq : p = octantEmbed (π j) (gridLocalCell p) := by simp [j]
      have hCp : (C p).val = j.val * 8 ^ l + (Csub (π j) (gridLocalCell p)).val := by
        calc (C p).val
            = (C (octantEmbed (π j) (gridLocalCell p))).val := by rw [← hp_eq]
          _ = j.val * 2 ^ (3 * l) + (Csub (π j) (gridLocalCell p)).val :=
              hformula j (gridLocalCell p)
          _ = j.val * 8 ^ l + (Csub (π j) (gridLocalCell p)).val :=
              congrArg (· + _) (congrArg (j.val * ·) (two_pow_three_mul l))
      have hsub_lt : (Csub (π j) (gridLocalCell p)).val < 8 ^ l :=
        two_pow_three_mul l ▸ (Csub (π j) (gridLocalCell p)).isLt
      have hpow : 8 ^ rest.length * 8 ^ (l - rest.length) = 8 ^ l := by
        rw [← pow_add, Nat.add_sub_cancel' hlen']
      have hsub_len : l + 1 - (oct :: rest).length = l - rest.length := by
        simp [Nat.succ_sub_succ]
      rw [hsub_len]
      have hlo_eq : (i.val * 8 ^ rest.length + b') * 8 ^ (l - rest.length) =
          i.val * 8 ^ l + b' * 8 ^ (l - rest.length) := by
        rw [Nat.add_mul, Nat.mul_assoc, hpow]
      have hhi_eq : (i.val * 8 ^ rest.length + b' + 1) * 8 ^ (l - rest.length) =
          i.val * 8 ^ l + (b' + 1) * 8 ^ (l - rest.length) := by
        rw [Nat.add_assoc, Nat.add_mul, Nat.mul_assoc, hpow]
      have hb'_le : (b' + 1) * 8 ^ (l - rest.length) ≤ 8 ^ l := by
        calc (b' + 1) * 8 ^ (l - rest.length)
            ≤ 8 ^ rest.length * 8 ^ (l - rest.length) :=
              Nat.mul_le_mul_right _ hb'
          _ = 8 ^ l := hpow
      change (gridTopOctant p = oct ∧ memOctantPath rest hlen' (gridLocalCell p)) ↔
        (i.val * 8 ^ rest.length + b') * 8 ^ (l - rest.length) ≤ (C p).val ∧
          (C p).val < (i.val * 8 ^ rest.length + b' + 1) * 8 ^ (l - rest.length)
      rw [hlo_eq, hhi_eq, hCp]
      constructor
      · rintro ⟨hoct, hmem⟩
        have hji : j = i := by simp [j, i, hoct]
        rw [hji]
        have hπi : π i = oct := π.apply_symm_apply oct
        rw [hπi]
        have hloc := (hiff' (gridLocalCell p)).mp hmem
        omega
      · rintro ⟨hlo, hhi⟩
        have hji_val : j.val = i.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (j.val + 1) * 8 ^ l ≤ i.val * 8 ^ l := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          · have h1 : (i.val + 1) * 8 ^ l ≤ j.val * 8 ^ l := Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
        have hji : j = i := Fin.ext hji_val
        have hoct : gridTopOctant p = oct := by
          have := congrArg π hji
          simpa [j, i] using this
        refine ⟨hoct, (hiff' (gridLocalCell p)).mpr ?_⟩
        rw [hji, show π i = oct from π.apply_symm_apply oct] at hlo hhi
        omega

/-- Binary-search lower bound index on a sorted array of codes (`main.tex:534`): the count of
entries strictly below threshold `t`. -/
def lowerBoundIdx {n : ℕ} (code : Fin n → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ code j < t).card

/-- `lowerBoundIdx` never exceeds the array length `n`. -/
theorem lowerBoundIdx_le {n : ℕ} (code : Fin n → ℕ) (t : ℕ) :
    lowerBoundIdx code t ≤ n := by
  simpa [lowerBoundIdx] using
    Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ code j < t)

/-- `lowerBoundIdx` is monotone in the threshold `t`. -/
@[gcongr]
theorem lowerBoundIdx_mono {n : ℕ} (code : Fin n → ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    lowerBoundIdx code t₁ ≤ lowerBoundIdx code t₂ := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj h

/-- `lowerBoundIdx` at threshold `0` is always `0`. -/
@[simp]
theorem lowerBoundIdx_zero {n : ℕ} (code : Fin n → ℕ) : lowerBoundIdx code 0 = 0 := by
  simp [lowerBoundIdx]

/-- If every entry of `code` is strictly below `t`, then `lowerBoundIdx code t = n`. -/
theorem lowerBoundIdx_eq_of_forall_lt {n : ℕ} {code : Fin n → ℕ} {t : ℕ}
    (h : ∀ j : Fin n, code j < t) : lowerBoundIdx code t = n := by
  have hall : (Finset.univ.filter fun j : Fin n ↦ code j < t) = Finset.univ := by
    ext j; simp [h j]
  simp [lowerBoundIdx, hall]

/-- Characterization of `lowerBoundIdx` on a sorted code array: `code j < t` iff
`j.val < lowerBoundIdx code t` (`main.tex:534`). -/
theorem code_lt_iff_val_lt_lowerBoundIdx {n : ℕ} {code : Fin n → ℕ} (hmono : Monotone code)
    (t : ℕ) (j : Fin n) :
    code j < t ↔ j.val < lowerBoundIdx code t := by
  set S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ code k < t
  set T : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val < S.card
  have hST : S ⊆ T := by
    intro k hk
    have hk_lt : code k < t := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    rw [show T = Finset.univ.filter fun k : Fin n ↦ k.val < S.card from rfl,
      Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    by_contra hge
    push Not at hge
    have hsub : (Finset.univ.filter fun m : Fin n ↦ m.val ≤ k.val) ⊆ S := by
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact lt_of_le_of_lt (hmono (Fin.le_def.mpr hm)) hk_lt
    have hcard : (Finset.univ.filter fun m : Fin n ↦ m.val ≤ k.val).card = k.val + 1 := by
      have hbij : (Finset.univ.filter fun m : Fin n ↦ m.val ≤ k.val).card =
          (Finset.range (k.val + 1)).card := by
        apply Finset.card_bij (fun m _ ↦ m.val)
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢
          omega
        · intro m₁ _ m₂ _ h
          exact Fin.ext h
        · intro r hr
          simp only [Finset.mem_range] at hr
          refine ⟨⟨r, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  have hTcard : T.card = S.card := by
    have hSle : S.card ≤ n := by simpa [S] using Finset.card_le_univ S
    have hbij : T.card = (Finset.range S.card).card := by
      apply Finset.card_bij (fun m _ ↦ m.val)
      · intro m hm
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢
        exact hm
      · intro m₁ _ m₂ _ h
        exact Fin.ext h
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, by simp [T, hr], rfl⟩
    rw [hbij, Finset.card_range]
  have heq : S = T := Finset.eq_of_subset_of_card_le hST (le_of_eq hTcard)
  have hmem : j ∈ S ↔ j ∈ T := by rw [heq]
  simpa [S, T, lowerBoundIdx] using hmem

/-- Sorted-array contiguous index range theorem (`main.tex:534,540,567`): in a point cloud sorted
by nondecreasing SFC codes, every code interval `[lo, hi)` selects a single contiguous index
range `[lowerBoundIdx code lo, lowerBoundIdx code hi)`. -/
theorem sorted_code_interval_contiguous {n : ℕ} {code : Fin n → ℕ} (hmono : Monotone code)
    (lo hi : ℕ) (j : Fin n) :
    (lo ≤ code j ∧ code j < hi) ↔
      (lowerBoundIdx code lo ≤ j.val ∧ j.val < lowerBoundIdx code hi) := by
  have h1 := code_lt_iff_val_lt_lowerBoundIdx hmono lo j
  have h2 := code_lt_iff_val_lt_lowerBoundIdx hmono hi j
  omega

/-! ### 2. The 3D Morton SFC (Section 4.1, `main.tex:503-512`) -/

/-- Spread binary bits of `n` into base-8 digit positions (every third bit). -/
def spread3 (n : ℕ) : ℕ :=
  Nat.ofDigits 8 (Nat.digits 2 n)

/-- 3D Morton (Z-order) bit-interleaving encoding `C_M(x, y, z)` (`main.tex:505-507`), placing
`x` bits in positions `3k + 2`, `y` bits in `3k + 1`, and `z` bits in `3k`. -/
def mortonEncodeNat (x y z : ℕ) : ℕ :=
  4 * spread3 x + 2 * spread3 y + spread3 z

/-- Extract `x` coordinate bits from a 3D Morton code (`main.tex:509`). -/
def mortonDecodeX (c : ℕ) : ℕ :=
  Nat.ofDigits 2 ((Nat.digits 8 c).map (· / 4))

/-- Extract `y` coordinate bits from a 3D Morton code (`main.tex:509`). -/
def mortonDecodeY (c : ℕ) : ℕ :=
  Nat.ofDigits 2 ((Nat.digits 8 c).map fun d ↦ (d / 2) % 2)

/-- Extract `z` coordinate bits from a 3D Morton code (`main.tex:509`). -/
def mortonDecodeZ (c : ℕ) : ℕ :=
  Nat.ofDigits 2 ((Nat.digits 8 c).map (· % 2))

/-- Base-8 bit-spreading recurrence. -/
theorem spread3_eq (n : ℕ) : spread3 n = n % 2 + 8 * spread3 (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spread3]
  · rw [spread3, Nat.digits_eq_cons_digits_div (by decide) hn.ne', Nat.ofDigits_cons, spread3]

@[simp]
theorem spread3_zero : spread3 0 = 0 := by simp [spread3]

/-- Recurrence for `mortonEncodeNat`. -/
theorem mortonEncodeNat_eq (x y z : ℕ) :
    mortonEncodeNat x y z =
      (4 * (x % 2) + 2 * (y % 2) + z % 2) + 8 * mortonEncodeNat (x / 2) (y / 2) (z / 2) := by
  simp only [mortonEncodeNat, spread3_eq x, spread3_eq y, spread3_eq z]
  ring

/-- Recurrence for `mortonDecodeX`. -/
theorem mortonDecodeX_eq (c : ℕ) : mortonDecodeX c = c % 8 / 4 + 2 * mortonDecodeX (c / 8) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [mortonDecodeX]
  · rw [mortonDecodeX, Nat.digits_eq_cons_digits_div (by decide) hc.ne', List.map_cons,
      Nat.ofDigits_cons, mortonDecodeX]

/-- Recurrence for `mortonDecodeY`. -/
theorem mortonDecodeY_eq (c : ℕ) :
    mortonDecodeY c = (c % 8 / 2) % 2 + 2 * mortonDecodeY (c / 8) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [mortonDecodeY]
  · rw [mortonDecodeY, Nat.digits_eq_cons_digits_div (by decide) hc.ne', List.map_cons,
      Nat.ofDigits_cons, mortonDecodeY]

/-- Recurrence for `mortonDecodeZ`. -/
theorem mortonDecodeZ_eq (c : ℕ) : mortonDecodeZ c = c % 8 % 2 + 2 * mortonDecodeZ (c / 8) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [mortonDecodeZ]
  · rw [mortonDecodeZ, Nat.digits_eq_cons_digits_div (by decide) hc.ne', List.map_cons,
      Nat.ofDigits_cons, mortonDecodeZ]

@[simp]
theorem mortonDecodeX_zero : mortonDecodeX 0 = 0 := by simp [mortonDecodeX]

@[simp]
theorem mortonDecodeY_zero : mortonDecodeY 0 = 0 := by simp [mortonDecodeY]

@[simp]
theorem mortonDecodeZ_zero : mortonDecodeZ 0 = 0 := by simp [mortonDecodeZ]

/-- Range bound: coordinates in `[0, 2^l)^3` encode into `[0, 2^(3l))`. -/
theorem mortonEncodeNat_lt {l x y z : ℕ} (hx : x < 2 ^ l) (hy : y < 2 ^ l) (hz : z < 2 ^ l) :
    mortonEncodeNat x y z < 2 ^ (3 * l) := by
  rw [two_pow_three_mul]
  induction l generalizing x y z with
  | zero =>
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    obtain rfl : z = 0 := by omega
    simp [mortonEncodeNat]
  | succ l ih =>
    rw [pow_succ] at hx hy hz
    have hrec := ih (x := x / 2) (y := y / 2) (z := z / 2) (by omega) (by omega) (by omega)
    rw [mortonEncodeNat_eq, pow_succ]
    omega

/-- Decoding a code in `[0, 2^(3l))` yields coordinates in `[0, 2^l)^3`. -/
theorem mortonDecode_lt {l c : ℕ} (hc : c < 2 ^ (3 * l)) :
    mortonDecodeX c < 2 ^ l ∧ mortonDecodeY c < 2 ^ l ∧ mortonDecodeZ c < 2 ^ l := by
  rw [two_pow_three_mul] at hc
  induction l generalizing c with
  | zero =>
    obtain rfl : c = 0 := by simpa using hc
    simp
  | succ l ih =>
    rw [pow_succ] at hc
    obtain ⟨hx, hy, hz⟩ := ih (c := c / 8) (by omega)
    rw [mortonDecodeX_eq, mortonDecodeY_eq, mortonDecodeZ_eq, pow_succ]
    omega

private theorem mortonDecode_mortonEncodeNat (x y z : ℕ) :
    mortonDecodeX (mortonEncodeNat x y z) = x ∧
      mortonDecodeY (mortonEncodeNat x y z) = y ∧
      mortonDecodeZ (mortonEncodeNat x y z) = z := by
  rcases Nat.eq_zero_or_pos (x + y + z) with h0 | hpos
  · obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ y = 0 ∧ z = 0 := by omega
    simp [mortonEncodeNat]
  · obtain ⟨hx, hy, hz⟩ := mortonDecode_mortonEncodeNat (x / 2) (y / 2) (z / 2)
    rw [mortonDecodeX_eq, mortonDecodeY_eq, mortonDecodeZ_eq, mortonEncodeNat_eq]
    generalize mortonEncodeNat (x / 2) (y / 2) (z / 2) = m at hx hy hz
    have hdiv : (4 * (x % 2) + 2 * (y % 2) + z % 2 + 8 * m) / 8 = m := by omega
    rw [hdiv, hx, hy, hz]
    omega
termination_by x + y + z

/-- Decoding `x` inverts `mortonEncodeNat`. -/
@[simp]
theorem mortonDecodeX_mortonEncodeNat (x y z : ℕ) :
    mortonDecodeX (mortonEncodeNat x y z) = x := (mortonDecode_mortonEncodeNat x y z).1

/-- Decoding `y` inverts `mortonEncodeNat`. -/
@[simp]
theorem mortonDecodeY_mortonEncodeNat (x y z : ℕ) :
    mortonDecodeY (mortonEncodeNat x y z) = y := (mortonDecode_mortonEncodeNat x y z).2.1

/-- Decoding `z` inverts `mortonEncodeNat`. -/
@[simp]
theorem mortonDecodeZ_mortonEncodeNat (x y z : ℕ) :
    mortonDecodeZ (mortonEncodeNat x y z) = z := (mortonDecode_mortonEncodeNat x y z).2.2

/-- Re-encoding the three decoded coordinates recovers every Morton code. -/
@[simp]
theorem mortonEncodeNat_mortonDecode (c : ℕ) :
    mortonEncodeNat (mortonDecodeX c) (mortonDecodeY c) (mortonDecodeZ c) = c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [mortonEncodeNat]
  · have h := mortonEncodeNat_mortonDecode (c / 8)
    rw [mortonEncodeNat_eq, mortonDecodeX_eq c, mortonDecodeY_eq c, mortonDecodeZ_eq c]
    generalize mortonDecodeX (c / 8) = x at h
    generalize mortonDecodeY (c / 8) = y at h
    generalize mortonDecodeZ (c / 8) = z at h
    have hx : (c % 8 / 4 + 2 * x) / 2 = x := by omega
    have hy : ((c % 8 / 2) % 2 + 2 * y) / 2 = y := by omega
    have hz : (c % 8 % 2 + 2 * z) / 2 = z := by omega
    rw [hx, hy, hz, h]
    omega
termination_by c

/-- Level-`l` 3D Morton encoding `C_M : Grid3D l → Fin (2^(3l))` (`main.tex:505-507`). -/
def mortonEncode (l : ℕ) (p : Grid3D l) : Fin (2 ^ (3 * l)) :=
  ⟨mortonEncodeNat (p 0).val (p 1).val (p 2).val,
    mortonEncodeNat_lt (p 0).isLt (p 1).isLt (p 2).isLt⟩

/-- Level-`l` 3D Morton decoding `C_M⁻¹ : Fin (2^(3l)) → Grid3D l` (`main.tex:509`). -/
def mortonDecode (l : ℕ) (c : Fin (2 ^ (3 * l))) : Grid3D l :=
  fun j ↦
    match j with
    | ⟨0, _⟩ => ⟨mortonDecodeX c.val, (mortonDecode_lt c.isLt).1⟩
    | ⟨1, _⟩ => ⟨mortonDecodeY c.val, (mortonDecode_lt c.isLt).2.1⟩
    | ⟨2, _⟩ => ⟨mortonDecodeZ c.val, (mortonDecode_lt c.isLt).2.2⟩

/-- Level-`l` 3D Morton SFC bijection `Grid3D l ≃ Fin (2^(3l))` (`main.tex:503-510`). -/
def mortonEquiv (l : ℕ) : Grid3D l ≃ Fin (2 ^ (3 * l)) where
  toFun := mortonEncode l
  invFun := mortonDecode l
  left_inv p := by
    funext j
    fin_cases j
    · ext; exact mortonDecodeX_mortonEncodeNat (p 0).val (p 1).val (p 2).val
    · ext; exact mortonDecodeY_mortonEncodeNat (p 0).val (p 1).val (p 2).val
    · ext; exact mortonDecodeZ_mortonEncodeNat (p 0).val (p 1).val (p 2).val
  right_inv c := by
    ext
    exact mortonEncodeNat_mortonDecode c.val

/-- Forward action of `mortonEquiv l` is `mortonEncode l`. -/
@[simp]
theorem mortonEquiv_apply (l : ℕ) (p : Grid3D l) :
    mortonEquiv l p = mortonEncode l p := by rfl

/-- Inverse action of `mortonEquiv l` is `mortonDecode l`. -/
@[simp]
theorem mortonEquiv_symm_apply (l : ℕ) (c : Fin (2 ^ (3 * l))) :
    (mortonEquiv l).symm c = mortonDecode l c := by rfl

/-- `x`-coordinate projection of `mortonDecode l c`. -/
theorem mortonDecode_apply_zero (l : ℕ) (c : Fin (2 ^ (3 * l))) :
    (mortonDecode l c 0).val = mortonDecodeX c.val := by rfl

/-- Worked example from Section 4.1 (`main.tex:509`): at `L = 3`, `(3, 7, 2)` encodes to `190`. -/
theorem mortonEncode_example_3_7_2 :
    (mortonEncode 3 ![⟨3, by decide⟩, ⟨7, by decide⟩, ⟨2, by decide⟩]).val = 190 := by
  decide

/-- Decoding `190` at `L = 3` recovers `(3, 7, 2)` (`main.tex:509`). -/
theorem mortonDecode_example_190 :
    mortonDecode 3 ⟨190, by decide⟩ = ![⟨3, by decide⟩, ⟨7, by decide⟩, ⟨2, by decide⟩] := by
  decide

/-- Octant-block decomposition of 3D Morton codes. -/
theorem mortonEncodeNat_octant {l ox oy oz x y z : ℕ}
    (hox : ox < 2) (hoy : oy < 2) (hoz : oz < 2)
    (hx : x < 2 ^ l) (hy : y < 2 ^ l) (hz : z < 2 ^ l) :
    mortonEncodeNat (ox * 2 ^ l + x) (oy * 2 ^ l + y) (oz * 2 ^ l + z) =
      (4 * ox + 2 * oy + oz) * 2 ^ (3 * l) + mortonEncodeNat x y z := by
  induction l generalizing x y z with
  | zero =>
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    obtain rfl : z = 0 := by omega
    simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.mul_zero]
    rw [mortonEncodeNat_eq ox oy oz]
    have h0x : ox / 2 = 0 := Nat.div_eq_of_lt hox
    have h0y : oy / 2 = 0 := Nat.div_eq_of_lt hoy
    have h0z : oz / 2 = 0 := Nat.div_eq_of_lt hoz
    have hmx : ox % 2 = ox := Nat.mod_eq_of_lt hox
    have hmy : oy % 2 = oy := Nat.mod_eq_of_lt hoy
    have hmz : oz % 2 = oz := Nat.mod_eq_of_lt hoz
    rw [h0x, h0y, h0z, hmx, hmy, hmz]
    simp [mortonEncodeNat]
  | succ l ih =>
    rw [pow_succ] at hx hy hz ⊢
    have hmx : ox * (2 ^ l * 2) = 2 * (ox * 2 ^ l) := by ring
    have hmy : oy * (2 ^ l * 2) = 2 * (oy * 2 ^ l) := by ring
    have hmz : oz * (2 ^ l * 2) = 2 * (oz * 2 ^ l) := by ring
    have hrx : (ox * (2 ^ l * 2) + x) % 2 = x % 2 := by rw [hmx]; omega
    have hry : (oy * (2 ^ l * 2) + y) % 2 = y % 2 := by rw [hmy]; omega
    have hrz : (oz * (2 ^ l * 2) + z) % 2 = z % 2 := by rw [hmz]; omega
    have hdx : (ox * (2 ^ l * 2) + x) / 2 = ox * 2 ^ l + x / 2 := by rw [hmx]; omega
    have hdy : (oy * (2 ^ l * 2) + y) / 2 = oy * 2 ^ l + y / 2 := by rw [hmy]; omega
    have hdz : (oz * (2 ^ l * 2) + z) / 2 = oz * 2 ^ l + z / 2 := by rw [hmz]; omega
    rw [mortonEncodeNat_eq, hrx, hry, hrz, hdx, hdy, hdz,
      ih (x := x / 2) (y := y / 2) (z := z / 2) (by omega) (by omega) (by omega),
      mortonEncodeNat_eq x y z]
    have hpow : 2 ^ (3 * (l + 1)) = 8 * 2 ^ (3 * l) := by
      rw [two_pow_three_mul, two_pow_three_mul, pow_succ']
    rw [hpow]
    ring

/-- The 3D Morton SFC is recursive at every subdivision level `l` (`main.tex:504`). -/
theorem isRecursiveSFC_morton (l : ℕ) : IsRecursiveSFC l (mortonEncode l) := by
  induction l with
  | zero => exact isRecursiveSFC_zero _
  | succ l ih =>
    rw [isRecursiveSFC_succ_iff]
    refine ⟨Equiv.refl (Fin 8), fun _ ↦ mortonEncode l, fun _ ↦ ih, fun i q ↦ ?_⟩
    simp only [Equiv.refl_apply, mortonEncode, octantEmbed_apply_val, octCoordBit_zero,
      octCoordBit_one, octCoordBit_two]
    have hrec := mortonEncodeNat_octant (l := l) (ox := i.val / 4) (oy := (i.val / 2) % 2)
      (oz := i.val % 2) (by omega) (by omega) (by omega) (q 0).isLt (q 1).isLt (q 2).isLt
    have hi : 4 * (i.val / 4) + 2 * (i.val / 2 % 2) + i.val % 2 = i.val := by omega
    rw [hrec, hi]

/-- The 3D Morton SFC is NOT continuous for any level `l ≥ 2` (`main.tex:516`): consecutive
codes `15` (`(1, 1, 3)`) and `16` (`(0, 2, 0)`) jump by `L∞` distance `3 > 1`. -/
theorem not_isContinuousSFC_morton {l : ℕ} (hl : 2 ≤ l) :
    ¬ IsContinuousSFC (mortonEquiv l) := by
  rw [isContinuousSFC_iff]
  intro hcont
  have h16 : 16 < 2 ^ (3 * l) := by
    have h64 : 2 ^ (3 * 2) ≤ 2 ^ (3 * l) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hstep := hcont 16 (by decide) h16
  rw [gridLInfDist_eq] at hstep
  have hz16 : ((mortonEquiv l).symm ⟨16, h16⟩ 2).val = 0 := by
    change mortonDecodeZ 16 = 0
    decide
  have hz15 : ((mortonEquiv l).symm ⟨15, by omega⟩ 2).val = 3 := by
    change mortonDecodeZ 15 = 3
    decide
  rw [hz16, hz15] at hstep
  have hdist : Nat.dist 0 3 = 3 := by decide
  rw [hdist] at hstep
  omega

/-! ### 4. Impossibility of a Continuous Reverse SFC Map (Section 5.2, `main.tex:609`) -/

/-- Discrete 1D intermediate-value lemma on `Fin N`: if `P` holds at some `a` and fails at
some `b`, then there exist adjacent indices `u, v` (`Nat.dist u v = 1`) where `P u ∧ ¬ P v`. -/
private theorem exists_adj_transition_fin {N : ℕ} (P : Fin N → Prop)
    {a b : Fin N} (ha : P a) (hb : ¬ P b) :
    ∃ u v : Fin N, Nat.dist u.val v.val = 1 ∧ P u ∧ ¬ P v := by
  classical
  suffices ∀ d : ℕ, ∀ a b : Fin N, Nat.dist a.val b.val = d → P a → ¬ P b →
      ∃ u v : Fin N, Nat.dist u.val v.val = 1 ∧ P u ∧ ¬ P v from
    this (Nat.dist a.val b.val) a b rfl ha hb
  intro d
  induction d with
  | zero =>
    intro a b hd ha hb
    have hab : a = b := Fin.ext (by simp only [Nat.dist] at hd; omega)
    exact False.elim (hb (hab ▸ ha))
  | succ d ih =>
    intro a b hd ha hb
    rcases d with _ | d
    · exact ⟨a, b, hd, ha, hb⟩
    · by_cases hlt : a.val < b.val
      · let m : Fin N := ⟨a.val + 1, by omega⟩
        have hmval : m.val = a.val + 1 := rfl
        have hdm : Nat.dist m.val b.val = d + 1 := by
          simp only [Nat.dist] at hd ⊢
          omega
        by_cases hm : P m
        · exact ih m b hdm hm hb
        · exact ⟨a, m, by simp only [Nat.dist, hmval]; omega, ha, hm⟩
      · have hgt : b.val < a.val := by
          by_contra hle; push Not at hle
          have : a.val = b.val := by omega
          rw [this, Nat.dist_self] at hd; omega
        let m : Fin N := ⟨a.val - 1, by omega⟩
        have hmval : m.val = a.val - 1 := rfl
        have hdm : Nat.dist m.val b.val = d + 1 := by
          simp only [Nat.dist] at hd ⊢
          omega
        by_cases hm : P m
        · exact ih m b hdm hm hb
        · exact ⟨a, m, by simp only [Nat.dist, hmval]; omega, ha, hm⟩

/-- Quantitative lower bound on worst-case code discontinuities of ANY 3D SFC bijection
(`main.tex:609`): for every `l ≥ 1` and every bijection `C : Grid3D l ≃ Fin (2^(3l))`, there
exist orthogonally adjacent cells `u, v ∈ S_l` (`gridL1Dist u v = 1`, hence `gridLInfDist u v =
1`) with `2^(2l) ≤ 12 * |C(u) - C(v)|`. -/
theorem exists_adj_code_gap_ge {l : ℕ} (hl : 1 ≤ l) (C : Grid3D l ≃ Fin (2 ^ (3 * l))) :
    ∃ u v : Grid3D l, gridL1Dist u v = 1 ∧ 2 ^ (2 * l) ≤ 12 * Nat.dist (C u).val (C v).val := by
  classical
  set N := 2 ^ l
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl
    simpa [N] using this
  have hNpos : 0 < N := by omega
  have hN3 : 2 ^ (3 * l) = N ^ 3 := by
    dsimp only [N]
    rw [← pow_mul, Nat.mul_comm]
  set t := 2 ^ (3 * l) / 2
  have h2t : 2 * t = N ^ 3 := by
    have heven : 2 ∣ 2 ^ (3 * l) := dvd_pow_self 2 (by omega : 3 * l ≠ 0)
    have := Nat.mul_div_cancel' heven
    omega
  set A : Finset (Grid3D l) := Finset.univ.filter fun u ↦ (C u).val < t
  set B : Finset (Grid3D l) := Finset.univ.filter fun u ↦ t ≤ (C u).val
  have hAcard : A.card = t := by
    have hbij : A.card = (Finset.range t).card := by
      apply Finset.card_bij (fun u _ ↦ (C u).val)
      · intro u hu
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ h
        exact C.injective (Fin.ext h)
      · intro r hr
        simp only [Finset.mem_range] at hr
        have hlt : r < 2 ^ (3 * l) := by omega
        refine ⟨C.symm ⟨r, hlt⟩, ?_, by simp⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact hr
    rw [hbij, Finset.card_range]
  have hBcard : B.card = t := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
    have hunion : A ∪ B = Finset.univ := by
      ext u
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum : A.card + B.card = Fintype.card (Grid3D l) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    rw [card_grid3D, hN3, hAcard] at hsum
    omega
  set AdjPairs : Finset (Grid3D l × Grid3D l) :=
    Finset.univ.filter fun p ↦ gridL1Dist p.1 p.2 = 1
  have hAdjNE : AdjPairs.Nonempty := by
    let u0 : Grid3D l := fun _ ↦ ⟨0, hNpos⟩
    let v0 : Grid3D l := ![⟨1, by omega⟩, ⟨0, hNpos⟩, ⟨0, hNpos⟩]
    refine ⟨(u0, v0), ?_⟩
    simp only [AdjPairs, Finset.mem_filter, Finset.mem_univ, true_and, gridL1Dist_eq]
    simp [u0, v0, Nat.dist]
  obtain ⟨⟨u_max, v_max⟩, hmax_mem, hmax_ge⟩ :=
    Finset.exists_max_image AdjPairs (fun p ↦ Nat.dist (C p.1).val (C p.2).val) hAdjNE
  set M := Nat.dist (C u_max).val (C v_max).val
  set bdry : Finset (Grid3D l) :=
    A.filter fun u ↦ ∃ v : Grid3D l, gridL1Dist u v = 1 ∧ v ∈ B
  have hbdry_le_M : bdry.card ≤ M := by
    have hsub : bdry.image (fun u ↦ (C u).val) ⊆ Finset.Ico (t - M) t := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨u, hu, rfl⟩ := hc
      simp only [bdry, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨huA, v, hadj, hvB⟩ := hu
      have hgap : Nat.dist (C u).val (C v).val ≤ M :=
        hmax_ge (u, v) (by simp [AdjPairs, hadj])
      rw [Nat.dist_eq_sub_of_le (by omega)] at hgap
      simp only [Finset.mem_Ico]
      omega
    have hinj : Set.InjOn (fun u : Grid3D l ↦ (C u).val) (bdry : Set (Grid3D l)) :=
      fun u₁ _ u₂ _ h ↦ C.injective (Fin.ext h)
    calc bdry.card = (bdry.image (fun u ↦ (C u).val)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico (t - M) t).card := Finset.card_le_card hsub
      _ = t - (t - M) := Nat.card_Ico _ _
      _ ≤ M := by omega
  set P := A ×ˢ B
  set P0 := P.filter fun p ↦ ![p.2 0, p.1 1, p.1 2] ∈ B
  set P1 := P.filter fun p ↦ ![p.2 0, p.1 1, p.1 2] ∈ A ∧ ![p.2 0, p.2 1, p.1 2] ∈ B
  set P2 := P.filter fun p ↦ ![p.2 0, p.2 1, p.1 2] ∈ A
  have hPcover : P ⊆ P0 ∪ (P1 ∪ P2) := by
    intro ⟨u, v⟩ huv
    simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : ![v 0, u 1, u 2] ∈ B
    · exact Or.inl ⟨huv, h1⟩
    · have h1A : ![v 0, u 1, u 2] ∈ A := by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢; omega
      by_cases h2 : ![v 0, v 1, u 2] ∈ B
      · exact Or.inr (Or.inl ⟨huv, h1A, h2⟩)
      · have h2A : ![v 0, v 1, u 2] ∈ A := by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢; omega
        exact Or.inr (Or.inr ⟨huv, h2A⟩)
  have hP0_le : P0.card ≤ bdry.card * N ^ 4 := by
    let proj : Grid3D l × Grid3D l → Fin N × Fin N := fun p ↦ (p.1 1, p.1 2)
    have himg : P0.image proj ⊆ bdry.image (fun w ↦ (w 1, w 2)) := by
      intro yz hyz
      rw [Finset.mem_image] at hyz ⊢
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := hyz
      simp only [P0, P, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨huA, _⟩, hvB⟩ := hp
      let line : Fin N → Grid3D l := fun x ↦ ![x, u 1, u 2]
      have hu_eq : line (u 0) = u := by funext j; fin_cases j <;> rfl
      have hv_notA : line (v 0) ∉ A := by
        intro hmem
        dsimp only [line] at hmem
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hmem hvB
        omega
      obtain ⟨x₁, x₂, hxd, hx₁, hx₂⟩ :=
        exists_adj_transition_fin (fun x ↦ line x ∈ A) (hu_eq ▸ huA) hv_notA
      have hx₂B : line x₂ ∈ B := by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂ ⊢; omega
      have hadj : gridL1Dist (line x₁) (line x₂) = 1 := by
        rw [gridL1Dist_eq]; simp [line, Nat.dist_self, hxd]
      exact ⟨line x₁, by simp only [bdry, Finset.mem_filter]; exact ⟨hx₁, line x₂, hadj, hx₂B⟩, rfl⟩
    have hfib : ∀ yz ∈ P0.image proj, (P0.filter fun p ↦ proj p = yz).card ≤ N ^ 4 := by
      intro ⟨y, z⟩ _
      have hinj : Set.InjOn (fun p : Grid3D l × Grid3D l ↦ (p.1 0, p.2))
          (P0.filter fun p ↦ proj p = (y, z) : Set (Grid3D l × Grid3D l)) := by
        intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, proj, Prod.mk.injEq] at h₁ h₂ heq
        refine Prod.ext ?_ heq.2
        funext j; fin_cases j
        · exact heq.1
        · exact h₁.2.1.trans h₂.2.1.symm
        · exact h₁.2.2.trans h₂.2.2.symm
      calc (P0.filter fun p ↦ proj p = (y, z)).card
          = ((P0.filter fun p ↦ proj p = (y, z)).image (fun p ↦ (p.1 0, p.2))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin N × Grid3D l) := Finset.card_le_univ _
        _ = N ^ 4 := by rw [Fintype.card_prod, Fintype.card_fin, card_grid3D, hN3]; ring
    calc P0.card = ∑ yz ∈ P0.image proj, (P0.filter fun p ↦ proj p = yz).card :=
          (Finset.card_eq_sum_card_fiberwise fun _ hp ↦ Finset.mem_image_of_mem proj hp)
      _ ≤ ∑ _yz ∈ P0.image proj, N ^ 4 := Finset.sum_le_sum hfib
      _ = (P0.image proj).card * N ^ 4 := by simp
      _ ≤ (bdry.image (fun w ↦ (w 1, w 2))).card * N ^ 4 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card himg)
      _ ≤ bdry.card * N ^ 4 := Nat.mul_le_mul_right _ Finset.card_image_le
  have hP1_le : P1.card ≤ bdry.card * N ^ 4 := by
    let proj : Grid3D l × Grid3D l → Fin N × Fin N := fun p ↦ (p.2 0, p.1 2)
    have himg : P1.image proj ⊆ bdry.image (fun w ↦ (w 0, w 2)) := by
      intro xz hxz
      rw [Finset.mem_image] at hxz ⊢
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := hxz
      simp only [P1, P, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨_, huA, hvB⟩ := hp
      let line : Fin N → Grid3D l := fun y ↦ ![v 0, y, u 2]
      have hv_notA : line (v 1) ∉ A := by
        intro hmem
        dsimp only [line] at hmem
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hmem hvB
        omega
      obtain ⟨y₁, y₂, hyd, hy₁, hy₂⟩ :=
        exists_adj_transition_fin (fun y ↦ line y ∈ A) huA hv_notA
      have hy₂B : line y₂ ∈ B := by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy₂ ⊢; omega
      have hadj : gridL1Dist (line y₁) (line y₂) = 1 := by
        rw [gridL1Dist_eq]; simp [line, Nat.dist_self, hyd]
      exact ⟨line y₁, by simp only [bdry, Finset.mem_filter]; exact ⟨hy₁, line y₂, hadj, hy₂B⟩, rfl⟩
    have hfib : ∀ xz ∈ P1.image proj, (P1.filter fun p ↦ proj p = xz).card ≤ N ^ 4 := by
      intro ⟨x, z⟩ _
      have hinj : Set.InjOn (fun p : Grid3D l × Grid3D l ↦ ((p.1 0, p.1 1), (p.2 1, p.2 2)))
          (P1.filter fun p ↦ proj p = (x, z) : Set (Grid3D l × Grid3D l)) := by
        intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, proj, Prod.mk.injEq] at h₁ h₂ heq
        refine Prod.ext ?_ ?_
        · funext j; fin_cases j
          · exact heq.1.1
          · exact heq.1.2
          · exact h₁.2.2.trans h₂.2.2.symm
        · funext j; fin_cases j
          · exact h₁.2.1.trans h₂.2.1.symm
          · exact heq.2.1
          · exact heq.2.2
      calc (P1.filter fun p ↦ proj p = (x, z)).card
          = ((P1.filter fun p ↦ proj p = (x, z)).image
              (fun p ↦ ((p.1 0, p.1 1), (p.2 1, p.2 2)))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card ((Fin N × Fin N) × (Fin N × Fin N)) := Finset.card_le_univ _
        _ = N ^ 4 := by simp only [Fintype.card_prod, Fintype.card_fin]; ring
    calc P1.card = ∑ xz ∈ P1.image proj, (P1.filter fun p ↦ proj p = xz).card :=
          (Finset.card_eq_sum_card_fiberwise fun _ hp ↦ Finset.mem_image_of_mem proj hp)
      _ ≤ ∑ _xz ∈ P1.image proj, N ^ 4 := Finset.sum_le_sum hfib
      _ = (P1.image proj).card * N ^ 4 := by simp
      _ ≤ (bdry.image (fun w ↦ (w 0, w 2))).card * N ^ 4 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card himg)
      _ ≤ bdry.card * N ^ 4 := Nat.mul_le_mul_right _ Finset.card_image_le
  have hP2_le : P2.card ≤ bdry.card * N ^ 4 := by
    let proj : Grid3D l × Grid3D l → Fin N × Fin N := fun p ↦ (p.2 0, p.2 1)
    have himg : P2.image proj ⊆ bdry.image (fun w ↦ (w 0, w 1)) := by
      intro xy hxy
      rw [Finset.mem_image] at hxy ⊢
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := hxy
      simp only [P2, P, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨_, hvB⟩, huA⟩ := hp
      let line : Fin N → Grid3D l := fun z ↦ ![v 0, v 1, z]
      have hv_eq : line (v 2) = v := by funext j; fin_cases j <;> rfl
      have hv_notA : line (v 2) ∉ A := by
        rw [hv_eq]
        intro hmem
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hmem hvB
        omega
      obtain ⟨z₁, z₂, hzd, hz₁, hz₂⟩ :=
        exists_adj_transition_fin (fun z ↦ line z ∈ A) huA hv_notA
      have hz₂B : line z₂ ∈ B := by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hz₂ ⊢; omega
      have hadj : gridL1Dist (line z₁) (line z₂) = 1 := by
        rw [gridL1Dist_eq]; simp [line, Nat.dist_self, hzd]
      exact ⟨line z₁, by simp only [bdry, Finset.mem_filter]; exact ⟨hz₁, line z₂, hadj, hz₂B⟩, rfl⟩
    have hfib : ∀ xy ∈ P2.image proj, (P2.filter fun p ↦ proj p = xy).card ≤ N ^ 4 := by
      intro ⟨x, y⟩ _
      have hinj : Set.InjOn (fun p : Grid3D l × Grid3D l ↦ (p.1, p.2 2))
          (P2.filter fun p ↦ proj p = (x, y) : Set (Grid3D l × Grid3D l)) := by
        intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, proj, Prod.mk.injEq] at h₁ h₂ heq
        refine Prod.ext heq.1 ?_
        funext j; fin_cases j
        · exact h₁.2.1.trans h₂.2.1.symm
        · exact h₁.2.2.trans h₂.2.2.symm
        · exact heq.2
      calc (P2.filter fun p ↦ proj p = (x, y)).card
          = ((P2.filter fun p ↦ proj p = (x, y)).image (fun p ↦ (p.1, p.2 2))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Grid3D l × Fin N) := Finset.card_le_univ _
        _ = N ^ 4 := by rw [Fintype.card_prod, card_grid3D, hN3, Fintype.card_fin]; ring
    calc P2.card = ∑ xy ∈ P2.image proj, (P2.filter fun p ↦ proj p = xy).card :=
          (Finset.card_eq_sum_card_fiberwise fun _ hp ↦ Finset.mem_image_of_mem proj hp)
      _ ≤ ∑ _xy ∈ P2.image proj, N ^ 4 := Finset.sum_le_sum hfib
      _ = (P2.image proj).card * N ^ 4 := by simp
      _ ≤ (bdry.image (fun w ↦ (w 0, w 1))).card * N ^ 4 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card himg)
      _ ≤ bdry.card * N ^ 4 := Nat.mul_le_mul_right _ Finset.card_image_le
  have hPcard : t * t ≤ 3 * bdry.card * N ^ 4 := by
    have h1 : P.card ≤ P0.card + (P1.card + P2.card) := by
      calc P.card ≤ (P0 ∪ (P1 ∪ P2)).card := Finset.card_le_card hPcover
        _ ≤ P0.card + (P1 ∪ P2).card := Finset.card_union_le _ _
        _ ≤ P0.card + (P1.card + P2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    have hPeq : P.card = t * t := by rw [Finset.card_product, hAcard, hBcard]
    linarith
  have hmul : N ^ 2 * N ^ 4 ≤ (12 * M) * N ^ 4 := by
    have hN6 : N ^ 2 * N ^ 4 = 4 * (t * t) := by
      have : (2 * t) ^ 2 = (N ^ 3) ^ 2 := by rw [h2t]
      linarith
    have hbdryM : 12 * bdry.card * N ^ 4 ≤ 12 * M * N ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hbdry_le_M)
    linarith
  have hN4pos : 0 < N ^ 4 := pow_pos hNpos 4
  have hfinal : N ^ 2 ≤ 12 * M := Nat.le_of_mul_le_mul_right hmul hN4pos
  have hN2eq : 2 ^ (2 * l) = N ^ 2 := by
    dsimp only [N]; rw [← pow_mul, Nat.mul_comm]
  simp only [AdjPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmax_mem
  exact ⟨u_max, v_max, hmax_mem, hN2eq ▸ hfinal⟩

/-- No level-`l ≥ 1` 3D SFC bijection has a unit-step (continuous) reverse map `S_l → [0, 2^(3l))`
(`main.tex:609`): every bijection maps some orthogonally adjacent pair to codes differing by at
least `2`. -/
theorem no_unit_step_reverse_sfc {l : ℕ} (hl : 1 ≤ l) (C : Grid3D l ≃ Fin (2 ^ (3 * l))) :
    ∃ u v : Grid3D l, gridL1Dist u v = 1 ∧ 2 ≤ Nat.dist (C u).val (C v).val := by
  have hN2 : 2 ≤ 2 ^ l := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    simpa using this
  let u := C.symm ⟨0, pow_pos (by decide) (3 * l)⟩
  have hu0 : (C u).val = 0 := by simp [u]
  let flipCoord : Fin (2 ^ l) → Fin (2 ^ l) :=
    fun x ↦ if x.val = 0 then ⟨1, by omega⟩ else ⟨x.val - 1, by omega⟩
  have hflip_dist : ∀ x : Fin (2 ^ l), Nat.dist x.val (flipCoord x).val = 1 := by
    intro x
    dsimp only [flipCoord]
    by_cases h : x.val = 0
    · simp [h, Nat.dist]
    · simp only [h, ↓reduceIte]
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
  have hflip_ne : ∀ x : Fin (2 ^ l), flipCoord x ≠ x := by
    intro x heq
    have := hflip_dist x
    rw [heq, Nat.dist_self] at this
    omega
  let v₁ : Grid3D l := ![flipCoord (u 0), u 1, u 2]
  let v₂ : Grid3D l := ![u 0, flipCoord (u 1), u 2]
  have hadj₁ : gridL1Dist u v₁ = 1 := by
    rw [gridL1Dist_eq]; simp [v₁, Nat.dist_self, hflip_dist]
  have hadj₂ : gridL1Dist u v₂ = 1 := by
    rw [gridL1Dist_eq]; simp [v₂, Nat.dist_self, hflip_dist]
  have hv₁_ne_u : v₁ ≠ u := fun h ↦ hflip_ne (u 0) (congrFun h 0)
  have hv₂_ne_u : v₂ ≠ u := fun h ↦ hflip_ne (u 1) (congrFun h 1)
  have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h ↦ hflip_ne (u 0) (congrFun h 0)
  have hc1 : (C v₁).val ≠ 0 := by
    intro h; exact hv₁_ne_u (C.injective (Fin.ext (by omega)))
  have hc2 : (C v₂).val ≠ 0 := by
    intro h; exact hv₂_ne_u (C.injective (Fin.ext (by omega)))
  have hc12 : (C v₁).val ≠ (C v₂).val := by
    intro h; exact hv₁_ne_v₂ (C.injective (Fin.ext h))
  by_cases h1 : 2 ≤ (C v₁).val
  · refine ⟨u, v₁, hadj₁, ?_⟩
    rw [hu0, Nat.dist_zero_left]
    exact h1
  · refine ⟨u, v₂, hadj₂, ?_⟩
    rw [hu0, Nat.dist_zero_left]
    omega

/-- Unbounded reverse-SFC discontinuity (`main.tex:609`): for every gap bound `K`, at
sufficiently high level `l`, EVERY 3D SFC bijection has orthogonally adjacent cells whose codes
differ by strictly more than `K`. -/
theorem sfc_reverse_gap_unbounded (K : ℕ) :
    ∃ l : ℕ, ∀ C : Grid3D l ≃ Fin (2 ^ (3 * l)),
      ∃ u v : Grid3D l, gridL1Dist u v = 1 ∧ K < Nat.dist (C u).val (C v).val := by
  refine ⟨12 * (K + 1) + 1, fun C ↦ ?_⟩
  obtain ⟨u, v, hadj, hgap⟩ := exists_adj_code_gap_ge (by omega : 1 ≤ 12 * (K + 1) + 1) C
  refine ⟨u, v, hadj, ?_⟩
  have hpow : 12 * (K + 1) < 2 ^ (2 * (12 * (K + 1) + 1)) := by
    have hlin : 2 * (12 * (K + 1) + 1) < 2 ^ (2 * (12 * (K + 1) + 1)) := Nat.lt_two_pow_self
    omega
  omega

end Papers.arxiv_2603_06771

end
