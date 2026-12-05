module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20750.Defs
public import Papers.arxiv_2607_20750.ClassicalAvoidance
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rotational 2-Chain Avoidance: Linear and Exponential Non-Matching Pairs

Formalization under standard Lean axioms of the linear (`2 * n - 2`) and exponential
(`(n + 2) * 2 ^ (n - 3)`) rotational 2-chain enumerations whose counts differ from classical
simultaneous pair avoidance (`|S_n^{(2)}(q₁ : q₂)| ≠ |S_n(q₁, q₂)|`), from Section 5 of
Ömer Eğecioğlu, Collier Gaiser, and Mei Yin, *Pattern avoidance in permutations and their
rotations* (`arXiv:2607.20750v1`, lines 586–629 and 678–697), together with all dihedral orbit
corollaries and classical-avoidance separation theorems:

1. **Linear 2-chain `(123 : 213)` (`2 * n - 2`)**: base enumerations for `n = 2, 3` (including the
   explicit four-element set `{231, 312, 213, 132}` at `n = 3`) and, for `n ≥ 4`, bounding the
   first entry `p 0` by `2` (1-indexed `ℓ ≤ 3`) and partitioning into three explicit families of
   sizes `1`, `n - 1`, and `n - 2` gives `|S_n^{(2)}(123 : 213)| = 2 * n - 2` for all `2 ≤ n`,
   its four-element dihedral orbit (`321 : 231`, `312 : 321`, `132 : 123`), and strict separation
   from `|S_n(123, 213)| = 2 ^ (n - 1)` for `4 ≤ n`.
2. **Linear 2-chain `(132 : 213)` (`2 * n - 2`)**: fixing `p 0 = ℓ`, values above `ℓ` and values
   below `ℓ` form contiguous ascending blocks in `p`, yielding `posRot 1 (ℓ + 1)` (`n` choices)
   plus `n - 2` swapped-block permutations `(ℓ, 0, ..., ℓ - 1, ℓ + 1, ..., n - 1)` for
   `1 ≤ ℓ ≤ n - 2`, hence `|S_n^{(2)}(132 : 213)| = 2 * n - 2` for all `2 ≤ n`, its complement
   partner `(312 : 231)`, and separation from `|S_n(132, 213)| = 2 ^ (n - 1)` for `4 ≤ n`.
3. **Self-shifted exponential 2-chain `(213 : 132)` (`(n + 2) * 2 ^ (n - 3)`)**: fixing `p 0 = ℓ`
   splits `p = ℓ α β` into an arbitrary `(213, 132)`-avoiding permutation `α` on `{ℓ + 1, ..., n}`
   followed by an arbitrary `(213, 132)`-avoiding permutation `β` on `{1, ..., ℓ - 1}`. Guarding
   against `ℕ` subtraction truncation at `n = 2`, we establish the exact `ℕ` identity
   `2 * |S_n^{(2)}(213 : 132)| = (n + 2) * 2 ^ (n - 2)` for `2 ≤ n`, the exact `ℚ` formula
   `(n + 2) * 2 ^ ((n : ℤ) - 3)` for `2 ≤ n`, and the `ℕ` formula `(n + 2) * 2 ^ (n - 3)` for
   `3 ≤ n`, together with its complement partner `(231 : 312)` and separation from
   `|S_n(213, 132)| = 2 ^ (n - 1)` for `3 ≤ n`.

## Main declarations

- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm213`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm321_perm231`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm312_perm321`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm132_perm123`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm213_ne_avoidsPair`: `2 * n - 2`
  enumeration, dihedral orbit, and classical separation for `(123 : 213)`.
- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm132_perm213`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm312_perm231`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm132_perm213_ne_avoidsPair`: `2 * n - 2`
  enumeration, complement partner, and classical separation for `(132 : 213)`.
- `Papers.arxiv_2607_20750.two_mul_card_posRot2ChainFinset_perm213_perm132`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm213_perm132_rat`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm213_perm132`,
  `Papers.arxiv_2607_20750.two_mul_card_posRot2ChainFinset_perm231_perm312`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm231_perm312_rat`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm231_perm312`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm213_perm132_ne_avoidsPair`: exact
  cleared-denominator `ℕ`, `ℚ`, and `3 ≤ n` `ℕ` enumerations for `(213 : 132)` and `(231 : 312)`,
  plus classical separation.
- `Papers.arxiv_2607_20750.benchmark_twoChainDistinct_fin4`: concrete `Fin 4` sanity check
  confirming counts `6, 6, 12`.

## Source correspondence

Section 5 of `Rotations_7-22-2026.tex` (`arXiv:2607.20750v1`):
- Dihedral orbit bullets 2, 6, and 9 (lines 508, 512, 515) and classical inequality note
  (line 586).
- Proposition 5.6 (`\label{Prop:123;213}`, lines 588–614):
  `posRot2ChainFinset_three_perm123_perm213`, `card_posRot2ChainFinset_perm123_perm213`, orbit
  corollaries (`321:231`, `312:321`, `132:123`), and
  `card_posRot2ChainFinset_perm123_perm213_ne_avoidsPair`.
- Proposition 5.7 (lines 617–628): `card_posRot2ChainFinset_perm132_perm213`, orbit corollary
  (`312:231`), and `card_posRot2ChainFinset_perm132_perm213_ne_avoidsPair`.
- Proposition 5.10 (`\label{Prop:213;132}`, lines 678–692) and Remark 5.11 (lines 694–696):
  `two_mul_card_posRot2ChainFinset_perm213_perm132`,
  `card_posRot2ChainFinset_perm213_perm132_rat`, `card_posRot2ChainFinset_perm213_perm132`, orbit
  corollaries (`231:312`), and `card_posRot2ChainFinset_perm213_perm132_ne_avoidsPair`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20750

/-! ### 1. Second-rotation evaluation and monotone-submap helpers -/

section StructuralHelpers

private lemma posRot_two_castSucc {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    posRot p 2 j.castSucc = p j.succ := by
  rw [posRot_apply_of_lt p (by rw [Fin.val_castSucc]; omega)]
  exact congrArg p (Fin.ext (by simp [Fin.val_castSucc]))

private lemma posRot_two_last {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) :
    posRot p 2 (Fin.last m) = p 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.ext (by omega)
  · rw [posRot_apply_of_ge p (by omega : 2 ≤ m + 1) (by simp)]
    exact congrArg p (Fin.ext (by simp))

private lemma strictAnti_fin_eq {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) (i : Fin k) :
    (g i).val = k - 1 - i.val := by
  have hm : StrictMono (fun x : Fin k ↦ (g x).rev) :=
    fun a b hab ↦ Fin.rev_lt_rev.mpr (hg hab)
  have hid : (g i).rev = i := congrFun hm.eq_id i
  have hgi : g i = i.rev := by simpa only [Fin.rev_rev] using congrArg Fin.rev hid
  rw [hgi, Fin.val_rev]
  omega

private lemma card_avoidsPairFinset_zero (q₁ q₂ : PatternPerm) :
    (avoidsPairFinset 0 q₁ q₂).card = 1 := by
  have huniv : avoidsPairFinset 0 q₁ q₂ = Finset.univ := Finset.ext_iff.mpr fun p ↦ by
    rw [mem_avoidsPairFinset]
    exact ⟨fun _ ↦ Finset.mem_univ p,
      fun _ ↦ ⟨Equiv.Perm.avoidsPattern_zero p q₁, Equiv.Perm.avoidsPattern_zero p q₂⟩⟩
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]

private lemma two_mul_sub_two_lt_two_pow {n : ℕ} (hn : 4 ≤ n) :
    2 * n - 2 < 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : 4 ≤ k + 4 := by omega
    have ih' := ih hk
    have hpow : 2 ^ (k + 1 + 4 - 1) = 2 * 2 ^ (k + 4 - 1) := by
      rw [show k + 1 + 4 - 1 = (k + 4 - 1) + 1 by omega, pow_succ']
    omega

private lemma prefix_pigeonhole {N c : ℕ} (p : Equiv.Perm (Fin (N + 1)))
    (valOf : Fin c → Fin (N + 1)) (hval_inj : Function.Injective valOf)
    (hval_ne0 : ∀ s, valOf s ≠ p 0) {x : Fin (N + 1)} (hx0 : 0 < x.val) (hxle : x.val ≤ c)
    (hbefore : ∀ s : Fin c, (p.symm (valOf s)).val < x.val) : False := by
  let f : Fin c → Fin (x.val - 1) := fun s ↦
    have hy0 : 0 < (p.symm (valOf s)).val := Fin.pos_iff_ne_zero.mpr fun hy ↦
      hval_ne0 s ((p.apply_symm_apply _).symm.trans (congrArg p hy))
    have hyx := hbefore s
    ⟨(p.symm (valOf s)).val - 1, by omega⟩
  have hf : Function.Injective f := fun s₁ s₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [f] at hv
    have hy₁0 : 0 < (p.symm (valOf s₁)).val := Fin.pos_iff_ne_zero.mpr fun hy ↦
      hval_ne0 s₁ ((p.apply_symm_apply _).symm.trans (congrArg p hy))
    have hy₂0 : 0 < (p.symm (valOf s₂)).val := Fin.pos_iff_ne_zero.mpr fun hy ↦
      hval_ne0 s₂ ((p.apply_symm_apply _).symm.trans (congrArg p hy))
    exact hval_inj (p.symm.injective (Fin.ext (by omega)))
  have hcard : c ≤ x.val - 1 := by simpa using Fintype.card_le_of_injective f hf
  omega

private lemma strictMono_slice_eq {N a v k : ℕ} (p : Equiv.Perm (Fin N)) (ha : a + k ≤ N)
    (hlow : ∀ s : Fin k, v ≤ (p ⟨a + s.val, by omega⟩).val)
    (hhigh : ∀ s : Fin k, (p ⟨a + s.val, by omega⟩).val < v + k)
    (hmono : ∀ s₁ s₂ : Fin k, s₁ < s₂ → p ⟨a + s₁.val, by omega⟩ < p ⟨a + s₂.val, by omega⟩)
    {x : Fin N} (hxa : a ≤ x.val) (hxk : x.val < a + k) :
    (p x).val = v + (x.val - a) := by
  let g : Fin k → Fin k := fun s ↦
    ⟨(p ⟨a + s.val, by omega⟩).val - v, by have := hlow s; have := hhigh s; omega⟩
  have hg : StrictMono g := fun s₁ s₂ hs ↦ by
    have hlt : (p ⟨a + s₁.val, by omega⟩).val < (p ⟨a + s₂.val, by omega⟩).val := hmono s₁ s₂ hs
    have := hlow s₁; have := hlow s₂
    exact Fin.lt_def.mpr (by dsimp [g]; omega)
  let s : Fin k := ⟨x.val - a, by omega⟩
  have hsx : (⟨a + s.val, by omega⟩ : Fin N) = x := Fin.ext (by dsimp [s]; omega)
  have hval := congrArg Fin.val (congrFun hg.eq_id s)
  have hlow_s := hlow s
  have hpx : (p ⟨a + s.val, by omega⟩).val = (p x).val := congrArg (fun z ↦ (p z).val) hsx
  dsimp only [g] at hval
  rw [hpx] at hval hlow_s
  dsimp [s] at hval
  omega

private lemma lt_p0_mono_of_posRot_avoids_perm213 {k : ℕ} {p : Equiv.Perm (Fin (k + 1))}
    (h213 : (posRot p 2).AvoidsPattern PatternPerm.perm213)
    {a b : Fin (k + 1)} (hab : a < b) (ha : p a < p 0) : p a < p b := by
  have ha0 : 0 < a.val := Fin.pos_iff_ne_zero.mpr fun h ↦ by rw [h] at ha; exact ha.false
  have hb0 : 0 < b.val := ha0.trans hab
  let a' : Fin k := ⟨a.val - 1, by have := a.isLt; omega⟩
  let b' : Fin k := ⟨b.val - 1, by have := b.isLt; omega⟩
  have ha_eq : a'.succ = a := Fin.ext (by dsimp [a']; omega)
  have hb_eq : b'.succ = b := Fin.ext (by dsimp [b']; omega)
  have hab' : a'.castSucc < b'.castSucc :=
    Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp (ha_eq.symm ▸ hb_eq.symm ▸ hab))
  by_contra hnge
  have hba : p b < p a := lt_of_le_of_ne (not_lt.mp hnge) fun heq ↦ hab.ne (p.injective heq.symm)
  refine (Equiv.Perm.avoidsPattern_perm213_iff (posRot p 2)).mp h213
    a'.castSucc b'.castSucc (Fin.last k) hab' (Fin.castSucc_lt_last b') ?_
  rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_last, ha_eq, hb_eq]
  exact ⟨hba, ha⟩

end StructuralHelpers

/-! ### 2. Linear 2-chain `(123 : 213)` (`2 * n - 2`) and dihedral orbit -/

section Prop123And213

/-- Explicit four-element enumeration `S_3^{(2)}(123 : 213) = {231, 312, 213, 132}`. -/
theorem posRot2ChainFinset_three_perm123_perm213 :
    posRot2ChainFinset 3 PatternPerm.perm123 PatternPerm.perm213 =
      { PatternPerm.perm231.perm, PatternPerm.perm312.perm,
        PatternPerm.perm213.perm, PatternPerm.perm132.perm } := by
  ext p; rw [mem_posRot2ChainFinset]; revert p; decide

private def case1Fun123_213 (m : ℕ) (i : Fin (m + 4)) : Fin (m + 4) :=
  if h0 : i.val = 0 then 0 else ⟨m + 4 - i.val, by omega⟩

private noncomputable def case1Perm123_213 (m : ℕ) : Equiv.Perm (Fin (m + 4)) :=
  Equiv.ofBijective (case1Fun123_213 m) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h; dsimp only [case1Fun123_213] at hv
        have := i₁.isLt; have := i₂.isLt
        by_cases h10 : i₁.val = 0 <;> by_cases h20 : i₂.val = 0 <;>
          simp only [h10, h20, ↓reduceDIte, Fin.val_zero] at hv <;> omega, rfl⟩

private lemma val_case1Perm123_213 (m : ℕ) (i : Fin (m + 4)) :
    (case1Perm123_213 m i).val = if i.val = 0 then 0 else m + 4 - i.val := by
  change (case1Fun123_213 m i).val = _; dsimp only [case1Fun123_213]; split_ifs <;> rfl

private lemma val_posRot_two_case1Perm123_213 (m : ℕ) (x : Fin (m + 4)) :
    (posRot (case1Perm123_213 m) 2 x).val = m + 3 - x.val := by
  by_cases hlt : x.val < m + 3
  · let j : Fin (m + 3) := ⟨x.val, hlt⟩
    have hxj : x = j.castSucc := Fin.ext (by simp [j])
    rw [hxj, posRot_two_castSucc, val_case1Perm123_213]; simp [j]
  · have hlast : x = Fin.last (m + 3) := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    rw [hlast, posRot_two_last, val_case1Perm123_213]; simp

private lemma case1Perm123_213_mem (m : ℕ) :
    case1Perm123_213 m ∈ posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213 := by
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm213_iff]
  refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hba', hac'⟩ ↦ ?_⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt
    rw [Fin.lt_def, val_case1Perm123_213, val_case1Perm123_213] at hab' hbc'
    split_ifs at hab' hbc' <;> omega
  · have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt
    rw [Fin.lt_def, val_posRot_two_case1Perm123_213, val_posRot_two_case1Perm123_213] at hba' hac'
    omega

private def case2Fun123_213 (m : ℕ) (r : Fin (m + 3)) (i : Fin (m + 4)) : Fin (m + 4) :=
  if h0 : i.val = 0 then ⟨1, by omega⟩
  else if hle : i.val ≤ r.val then ⟨m + 4 - i.val, by omega⟩
  else if heq : i.val = r.val + 1 then 0
  else ⟨m + 5 - i.val, by have := i.isLt; omega⟩

private noncomputable def case2Perm123_213 (m : ℕ) (r : Fin (m + 3)) :
    Equiv.Perm (Fin (m + 4)) :=
  Equiv.ofBijective (case2Fun123_213 m r) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h; dsimp only [case2Fun123_213] at hv
        have := i₁.isLt; have := i₂.isLt; have := r.isLt
        by_cases h10 : i₁.val = 0 <;> by_cases h20 : i₂.val = 0 <;>
          by_cases h1le : i₁.val ≤ r.val <;> by_cases h2le : i₂.val ≤ r.val <;>
          by_cases h1eq : i₁.val = r.val + 1 <;> by_cases h2eq : i₂.val = r.val + 1 <;>
          simp_all <;> omega,
       rfl⟩

private lemma val_case2Perm123_213 (m : ℕ) (r : Fin (m + 3)) (i : Fin (m + 4)) :
    (case2Perm123_213 m r i).val =
      if i.val = 0 then 1
      else if i.val ≤ r.val then m + 4 - i.val
      else if i.val = r.val + 1 then 0
      else m + 5 - i.val := by
  change (case2Fun123_213 m r i).val = _; dsimp only [case2Fun123_213]; split_ifs <;> rfl

private lemma val_posRot_two_case2Perm123_213 (m : ℕ) (r : Fin (m + 3)) (x : Fin (m + 4)) :
    (posRot (case2Perm123_213 m r) 2 x).val =
      if x.val < r.val then m + 3 - x.val
      else if x.val = r.val then 0
      else if x.val < m + 3 then m + 4 - x.val
      else 1 := by
  by_cases hlt : x.val < m + 3
  · let j : Fin (m + 3) := ⟨x.val, hlt⟩
    have hxj : x = j.castSucc := Fin.ext (by simp [j])
    conv_lhs => rw [hxj, posRot_two_castSucc, val_case2Perm123_213]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    dsimp only [j]
    split_ifs <;> omega
  · have hlast : x = Fin.last (m + 3) := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    conv_lhs => rw [hlast, posRot_two_last, val_case2Perm123_213]
    have := r.isLt; have := x.isLt
    split_ifs <;> simp_all <;> omega

private lemma case2Perm123_213_mem (m : ℕ) (r : Fin (m + 3)) :
    case2Perm123_213 m r ∈ posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213 := by
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm213_iff]
  refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hba', hac'⟩ ↦ ?_⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc
    have := c.isLt; have := r.isLt
    rw [Fin.lt_def, val_case2Perm123_213, val_case2Perm123_213] at hab' hbc'
    split_ifs at hab' hbc' <;> omega
  · have : a.val < b.val := hab; have : b.val < c.val := hbc
    have := c.isLt; have := r.isLt
    rw [Fin.lt_def, val_posRot_two_case2Perm123_213, val_posRot_two_case2Perm123_213] at hba' hac'
    split_ifs at hba' hac' <;> omega

private def case3Fun123_213 (m : ℕ) (r : Fin (m + 2)) (i : Fin (m + 4)) : Fin (m + 4) :=
  if h0 : i.val = 0 then ⟨2, by omega⟩
  else if hle : i.val ≤ r.val then ⟨m + 4 - i.val, by omega⟩
  else if heq : i.val = r.val + 1 then 0
  else if hm2 : i.val ≤ m + 2 then ⟨m + 5 - i.val, by omega⟩
  else ⟨1, by omega⟩

private noncomputable def case3Perm123_213 (m : ℕ) (r : Fin (m + 2)) :
    Equiv.Perm (Fin (m + 4)) :=
  Equiv.ofBijective (case3Fun123_213 m r) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h; dsimp only [case3Fun123_213] at hv
        have := i₁.isLt; have := i₂.isLt; have := r.isLt
        by_cases h10 : i₁.val = 0 <;> by_cases h20 : i₂.val = 0 <;>
          by_cases h1le : i₁.val ≤ r.val <;> by_cases h2le : i₂.val ≤ r.val <;>
          by_cases h1eq : i₁.val = r.val + 1 <;> by_cases h2eq : i₂.val = r.val + 1 <;>
          by_cases h1m : i₁.val ≤ m + 2 <;> by_cases h2m : i₂.val ≤ m + 2 <;>
          simp_all <;> omega,
       rfl⟩

private lemma val_case3Perm123_213 (m : ℕ) (r : Fin (m + 2)) (i : Fin (m + 4)) :
    (case3Perm123_213 m r i).val =
      if i.val = 0 then 2
      else if i.val ≤ r.val then m + 4 - i.val
      else if i.val = r.val + 1 then 0
      else if i.val ≤ m + 2 then m + 5 - i.val
      else 1 := by
  change (case3Fun123_213 m r i).val = _; dsimp only [case3Fun123_213]; split_ifs <;> rfl

private lemma val_posRot_two_case3Perm123_213 (m : ℕ) (r : Fin (m + 2)) (x : Fin (m + 4)) :
    (posRot (case3Perm123_213 m r) 2 x).val =
      if x.val < r.val then m + 3 - x.val
      else if x.val = r.val then 0
      else if x.val < m + 2 then m + 4 - x.val
      else if x.val = m + 2 then 1
      else 2 := by
  by_cases hlt : x.val < m + 3
  · let j : Fin (m + 3) := ⟨x.val, hlt⟩
    have hxj : x = j.castSucc := Fin.ext (by simp [j])
    conv_lhs => rw [hxj, posRot_two_castSucc, val_case3Perm123_213]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; dsimp only [j]
    have := r.isLt; split_ifs <;> omega
  · have hlast : x = Fin.last (m + 3) := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    conv_lhs => rw [hlast, posRot_two_last, val_case3Perm123_213]
    have := r.isLt; have := x.isLt; split_ifs <;> simp_all <;> omega

private lemma case3Perm123_213_mem (m : ℕ) (r : Fin (m + 2)) :
    case3Perm123_213 m r ∈ posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213 := by
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm213_iff]
  refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hba', hac'⟩ ↦ ?_⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt; have := r.isLt
    rw [Fin.lt_def, val_case3Perm123_213, val_case3Perm123_213] at hab' hbc'
    split_ifs at hab' hbc' <;> omega
  · have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt; have := r.isLt
    rw [Fin.lt_def, val_posRot_two_case3Perm123_213, val_posRot_two_case3Perm123_213] at hba' hac'
    split_ifs at hba' hac' <;> omega

private lemma lt_p0_mono_of_mem_perm123_perm213 {k : ℕ} {p : Equiv.Perm (Fin (k + 1))}
    (hp : p ∈ posRot2ChainFinset (k + 1) PatternPerm.perm123 PatternPerm.perm213)
    {a b : Fin (k + 1)} (hab : a < b) (ha : p a < p 0) : p a < p b :=
  lt_p0_mono_of_posRot_avoids_perm213 (mem_posRot2ChainFinset.mp hp).2 hab ha

private lemma gt_p0_anti_of_avoids_perm123 {k : ℕ} {p : Equiv.Perm (Fin (k + 1))}
    (h123 : p.AvoidsPattern PatternPerm.perm123) {a b : Fin (k + 1)} (hab : a < b)
    (ha : p 0 < p a) :
    p b < p a := by
  have ha0 : (0 : Fin (k + 1)) < a :=
    Fin.pos_iff_ne_zero.mpr fun h ↦ by rw [h] at ha; exact ha.false
  by_contra hnge
  have hpab : p a < p b :=
    lt_of_le_of_ne (not_lt.mp hnge) fun heq ↦ hab.ne (p.injective heq)
  exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 0 a b ha0 hab ⟨ha, hpab⟩

private lemma p0_val_le_two_of_mem_perm123_perm213 {m : ℕ} {p : Equiv.Perm (Fin (m + 4))}
    (hp : p ∈ posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213) :
    (p 0).val ≤ 2 := by
  obtain ⟨h123, _⟩ := mem_posRot2ChainFinset.mp hp
  by_contra hgt
  have hge3 : 3 ≤ (p 0).val := by omega
  let i₀ := p.symm ⟨0, by omega⟩
  let i₁ := p.symm ⟨1, by omega⟩
  let i₂ := p.symm ⟨2, by omega⟩
  have hp₀ : (p i₀).val = 0 := by simp [i₀]
  have hp₁ : (p i₁).val = 1 := by simp [i₁]
  have hp₂ : (p i₂).val = 2 := by simp [i₂]
  have hi₀₁ : i₀ < i₁ := by
    rcases lt_trichotomy i₀ i₁ with h | h | h
    · exact h
    · exfalso; have := congrArg (fun x ↦ (p x).val) h; omega
    · exfalso
      have := lt_p0_mono_of_mem_perm123_perm213 hp h (Fin.lt_def.mpr (by omega))
      rw [Fin.lt_def] at this; omega
  have hi₁₂ : i₁ < i₂ := by
    rcases lt_trichotomy i₁ i₂ with h | h | h
    · exact h
    · exfalso; have := congrArg (fun x ↦ (p x).val) h; omega
    · exfalso
      have := lt_p0_mono_of_mem_perm123_perm213 hp h (Fin.lt_def.mpr (by omega))
      rw [Fin.lt_def] at this; omega
  exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 i₀ i₁ i₂ hi₀₁ hi₁₂
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma eq_case1_of_p0_eq_zero {m : ℕ} {p : Equiv.Perm (Fin (m + 4))}
    (hp : p ∈ posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213)
    (hp0 : (p 0).val = 0) :
    p = case1Perm123_213 m := by
  obtain ⟨h123, _⟩ := mem_posRot2ChainFinset.mp hp
  have hgt : ∀ t : Fin (m + 3), 0 < (p t.succ).val := fun t ↦
    Nat.pos_of_ne_zero fun hz ↦ Fin.succ_ne_zero t (p.injective (Fin.ext (hz.trans hp0.symm)))
  let g : Fin (m + 3) → Fin (m + 3) := fun t ↦
    ⟨(p t.succ).val - 1, by have := (p t.succ).isLt; have := hgt t; omega⟩
  have hg : StrictAnti g := fun a b hab ↦ by
    have hba := gt_p0_anti_of_avoids_perm123 h123 (Fin.succ_lt_succ_iff.mpr hab)
      (Fin.lt_def.mpr (by have := hgt a; omega))
    have : (p b.succ).val < (p a.succ).val := hba
    have := hgt b
    exact Fin.lt_def.mpr (by dsimp [g]; omega)
  ext i
  rw [val_case1Perm123_213]
  split_ifs with hi0
  · exact (congrArg (fun x ↦ (p x).val) (Fin.ext hi0)).trans hp0
  · let t : Fin (m + 3) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hit : t.succ = i := Fin.ext (by dsimp [t]; omega)
    have hval := strictAnti_fin_eq hg t
    have hgt_t := hgt t
    dsimp [g, t] at hval hgt_t
    have hpi : (p ⟨i.val - 1 + 1, by have := i.isLt; omega⟩).val = (p i).val :=
      congrArg (fun x ↦ (p x).val) hit
    omega

private lemma eq_case2_of_p0_eq_one {m : ℕ} {p : Equiv.Perm (Fin (m + 4))}
    (hp : p ∈ posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213)
    (hp0 : (p 0).val = 1) :
    ∃ r : Fin (m + 3), p = case2Perm123_213 m r := by
  obtain ⟨h123, _⟩ := mem_posRot2ChainFinset.mp hp
  let k₀ := p.symm 0
  have hpk₀ : (p k₀).val = 0 := by simp [k₀]
  have hk₀_pos : 0 < k₀.val := Nat.pos_of_ne_zero fun hz ↦ by
    have := congrArg (fun x ↦ (p x).val) (Fin.ext hz : k₀ = 0); omega
  let r : Fin (m + 3) := ⟨k₀.val - 1, by have := k₀.isLt; omega⟩
  have hr_succ : r.succ = k₀ := Fin.ext (by dsimp [r]; omega)
  have hge2 : ∀ u : Fin (m + 2), 2 ≤ (p (r.succAbove u).succ).val := fun u ↦ by
    have hne0 : (r.succAbove u).succ ≠ 0 := Fin.succ_ne_zero _
    have hnek₀ : (r.succAbove u).succ ≠ k₀ := fun h ↦
      Fin.succAbove_ne r u (Fin.succ_inj.mp (h.trans hr_succ.symm))
    have hv1 : (p (r.succAbove u).succ).val ≠ 1 := fun h ↦
      hne0 (p.injective (Fin.ext (h.trans hp0.symm)))
    have hv0 : (p (r.succAbove u).succ).val ≠ 0 := fun h ↦
      hnek₀ (p.injective (Fin.ext (h.trans hpk₀.symm)))
    omega
  let g : Fin (m + 2) → Fin (m + 2) := fun u ↦
    ⟨(p (r.succAbove u).succ).val - 2,
      by have := (p (r.succAbove u).succ).isLt; have := hge2 u; omega⟩
  have hg : StrictAnti g := fun a b hab ↦ by
    have idx_lt : (r.succAbove a).succ < (r.succAbove b).succ :=
      Fin.succ_lt_succ_iff.mpr ((Fin.strictMono_succAbove r) hab)
    have hba := gt_p0_anti_of_avoids_perm123 h123 idx_lt
      (Fin.lt_def.mpr (by have := hge2 a; omega))
    have : (p (r.succAbove b).succ).val < (p (r.succAbove a).succ).val := hba
    have := hge2 b
    exact Fin.lt_def.mpr (by dsimp [g]; omega)
  refine ⟨r, ?_⟩
  ext i
  rw [val_case2Perm123_213]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    exact (congrArg (fun x ↦ (p x).val) (Fin.ext hi0)).trans hp0
  · by_cases hir : i.val ≤ r.val
    · simp only [hi0, hir, ↓reduceIte]
      let u : Fin (m + 2) := ⟨i.val - 1, by have := r.isLt; omega⟩
      have hru : r.succAbove u = ⟨i.val - 1, by have := r.isLt; omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt r u (Fin.lt_def.mpr (by dsimp [u]; omega))]
        rfl
      have hsu : (r.succAbove u).succ = i := Fin.ext (by rw [Fin.val_succ, hru]; dsimp; omega)
      have hval := strictAnti_fin_eq hg u
      have hge_u := hge2 u
      dsimp only [g] at hval
      rw [hsu] at hval hge_u
      dsimp [u] at hval
      omega
    · by_cases hir1 : i.val = r.val + 1
      · have hik₀ : i = k₀ := Fin.ext (by dsimp [r] at hir1; omega)
        rw [hik₀, hpk₀]
        split_ifs <;> omega
      · simp only [hi0, hir, hir1, ↓reduceIte]
        let u : Fin (m + 2) := ⟨i.val - 2, by have := i.isLt; omega⟩
        have hru : r.succAbove u = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc r u (Fin.le_def.mpr (by dsimp [u]; omega))]
          exact Fin.ext (by dsimp [u]; omega)
        have hsu : (r.succAbove u).succ = i := Fin.ext (by rw [Fin.val_succ, hru]; dsimp; omega)
        have hval := strictAnti_fin_eq hg u
        have hge_u := hge2 u
        dsimp only [g] at hval
        rw [hsu] at hval hge_u
        dsimp [u] at hval
        omega

private lemma eq_case3_of_p0_eq_two {m : ℕ} {p : Equiv.Perm (Fin (m + 4))}
    (hp : p ∈ posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213)
    (hp0 : (p 0).val = 2) :
    ∃ r : Fin (m + 2), p = case3Perm123_213 m r := by
  obtain ⟨h123, _⟩ := mem_posRot2ChainFinset.mp hp
  let k₀ := p.symm 0
  let k₁ := p.symm ⟨1, by omega⟩
  have hpk₀ : (p k₀).val = 0 := by simp [k₀]
  have hpk₁ : (p k₁).val = 1 := by simp [k₁]
  have hk₀₁ : k₀ < k₁ := by
    rcases lt_trichotomy k₀ k₁ with h | h | h
    · exact h
    · exfalso; have := congrArg (fun x ↦ (p x).val) h; omega
    · exfalso
      have := lt_p0_mono_of_mem_perm123_perm213 hp h (Fin.lt_def.mpr (by omega))
      rw [Fin.lt_def] at this; omega
  have hlast_eq_one : (p (Fin.last (m + 3))).val = 1 := by
    by_contra hne1
    have hne2 : (p (Fin.last (m + 3))).val ≠ 2 := fun h ↦ by
      have := congrArg Fin.val (p.injective (Fin.ext (h.trans hp0.symm)))
      simp at this
    have hne0 : (p (Fin.last (m + 3))).val ≠ 0 := fun h ↦ by
      have hk₀_last : k₀ = Fin.last (m + 3) := p.injective (Fin.ext (hpk₀.trans h.symm))
      exact (Fin.le_last k₁).not_gt (hk₀_last ▸ hk₀₁)
    have hge3 : 3 ≤ (p (Fin.last (m + 3))).val := by omega
    have hk₁_lt : k₁ < Fin.last (m + 3) :=
      lt_of_le_of_ne (Fin.le_last k₁) fun h ↦ hne1 (congrArg (fun x ↦ (p x).val) h.symm ▸ hpk₁)
    exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 k₀ k₁ (Fin.last (m + 3)) hk₀₁ hk₁_lt
      ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  have hk₁_last : k₁ = Fin.last (m + 3) :=
    p.injective (Fin.ext (hpk₁.trans hlast_eq_one.symm))
  have hk₀_pos : 0 < k₀.val := Nat.pos_of_ne_zero fun hz ↦ by
    have := congrArg (fun x ↦ (p x).val) (Fin.ext hz : k₀ = 0); omega
  have hk₀_le : k₀.val ≤ m + 2 := by
    have : k₀.val < k₁.val := hk₀₁
    rw [hk₁_last, Fin.val_last] at this; omega
  let r : Fin (m + 2) := ⟨k₀.val - 1, by omega⟩
  have hge3 : ∀ u : Fin (m + 1), 3 ≤ (p (r.succAbove u).castSucc.succ).val := fun u ↦ by
    let idx := (r.succAbove u).castSucc.succ
    have hidx_pos : 0 < idx.val := Fin.succ_pos _
    have hidx_le : idx.val ≤ m + 2 := by
      dsimp only [idx]
      rw [Fin.val_succ, Fin.val_castSucc]; have := (r.succAbove u).isLt; omega
    have hnek₀ : idx ≠ k₀ := fun h ↦ by
      have hk₀_eq : k₀ = r.castSucc.succ :=
        Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc]; dsimp [r]; omega)
      exact Fin.succAbove_ne r u (Fin.castSucc_inj.mp (Fin.succ_inj.mp (h.trans hk₀_eq)))
    have hv2 : (p idx).val ≠ 2 := fun h ↦
      hidx_pos.ne' (congrArg Fin.val (p.injective (Fin.ext (h.trans hp0.symm))))
    have hv0 : (p idx).val ≠ 0 := fun h ↦
      hnek₀ (p.injective (Fin.ext (h.trans hpk₀.symm)))
    have hv1 : (p idx).val ≠ 1 := fun h ↦ by
      have := congrArg Fin.val (p.injective (Fin.ext (h.trans hlast_eq_one.symm)))
      rw [Fin.val_last] at this; omega
    dsimp only [idx] at hv2 hv0 hv1
    omega
  let g : Fin (m + 1) → Fin (m + 1) := fun u ↦
    ⟨(p (r.succAbove u).castSucc.succ).val - 3,
      by have := (p (r.succAbove u).castSucc.succ).isLt; have := hge3 u; omega⟩
  have hg : StrictAnti g := fun a b hab ↦ by
    have idx_lt : (r.succAbove a).castSucc.succ < (r.succAbove b).castSucc.succ :=
      Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr ((Fin.strictMono_succAbove r) hab))
    have hba := gt_p0_anti_of_avoids_perm123 h123 idx_lt
      (Fin.lt_def.mpr (by have := hge3 a; omega))
    have : (p (r.succAbove b).castSucc.succ).val < (p (r.succAbove a).castSucc.succ).val := hba
    have := hge3 b
    exact Fin.lt_def.mpr (by dsimp [g]; omega)
  refine ⟨r, ?_⟩
  ext i
  rw [val_case3Perm123_213]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    exact (congrArg (fun x ↦ (p x).val) (Fin.ext hi0)).trans hp0
  · by_cases hir : i.val ≤ r.val
    · simp only [hi0, hir, ↓reduceIte]
      let u : Fin (m + 1) := ⟨i.val - 1, by have := r.isLt; omega⟩
      have hru : r.succAbove u = ⟨i.val - 1, by have := r.isLt; omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt r u (Fin.lt_def.mpr (by dsimp [u]; omega))]
        rfl
      have hsu : (r.succAbove u).castSucc.succ = i :=
        Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, hru]; dsimp; omega)
      have hval := strictAnti_fin_eq hg u
      have hge_u := hge3 u
      dsimp only [g] at hval
      rw [hsu] at hval hge_u
      dsimp [u] at hval
      omega
    · by_cases hir1 : i.val = r.val + 1
      · have hik₀ : i = k₀ := Fin.ext (by dsimp [r] at hir1; omega)
        rw [hik₀, hpk₀]
        split_ifs <;> omega
      · by_cases him2 : i.val ≤ m + 2
        · simp only [hi0, hir, hir1, him2, ↓reduceIte]
          let u : Fin (m + 1) := ⟨i.val - 2, by omega⟩
          have hru : r.succAbove u = ⟨i.val - 1, by omega⟩ := by
            rw [Fin.succAbove_of_le_castSucc r u (Fin.le_def.mpr (by dsimp [u]; omega))]
            exact Fin.ext (by dsimp [u]; omega)
          have hsu : (r.succAbove u).castSucc.succ = i :=
            Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, hru]; dsimp; omega)
          have hval := strictAnti_fin_eq hg u
          have hge_u := hge3 u
          dsimp only [g] at hval
          rw [hsu] at hval hge_u
          dsimp [u] at hval
          omega
        · simp only [hi0, hir, hir1, him2, ↓reduceIte]
          have hilast : i = Fin.last (m + 3) :=
            Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
          exact (congrArg (fun x ↦ (p x).val) hilast).trans hlast_eq_one

private noncomputable def posRot2Chain123And213Equiv (m : ℕ) :
    Unit ⊕ Fin (m + 3) ⊕ Fin (m + 2) ≃
      posRot2ChainFinset (m + 4) PatternPerm.perm123 PatternPerm.perm213 :=
  Equiv.ofBijective
    (fun x ↦ match x with
      | Sum.inl () => ⟨case1Perm123_213 m, case1Perm123_213_mem m⟩
      | Sum.inr (Sum.inl r) => ⟨case2Perm123_213 m r, case2Perm123_213_mem m r⟩
      | Sum.inr (Sum.inr r) => ⟨case3Perm123_213 m r, case3Perm123_213_mem m r⟩)
    ⟨fun x₁ x₂ h ↦ by
      have hp : _ = _ := congrArg Subtype.val h
      have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 4)) ↦ (p 0).val) hp
      rcases x₁ with ⟨⟩ | r₁ | r₁ <;> rcases x₂ with ⟨⟩ | r₂ | r₂ <;> dsimp only at hp h0
      · rfl
      · simp [val_case1Perm123_213, val_case2Perm123_213] at h0
      · simp [val_case1Perm123_213, val_case3Perm123_213] at h0
      · simp [val_case2Perm123_213, val_case1Perm123_213] at h0
      · congr 2; refine Fin.ext ?_
        have hr2 := congrArg (fun p : Equiv.Perm (Fin (m + 4)) ↦ (p r₁.succ).val) hp
        rw [val_case2Perm123_213, val_case2Perm123_213] at hr2
        have := r₁.isLt; have := r₂.isLt
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte] at hr2
        split_ifs at hr2 <;> omega
      · simp [val_case2Perm123_213, val_case3Perm123_213] at h0
      · simp [val_case3Perm123_213, val_case1Perm123_213] at h0
      · simp [val_case3Perm123_213, val_case2Perm123_213] at h0
      · congr 2; refine Fin.ext ?_
        have hr2 := congrArg (fun p : Equiv.Perm (Fin (m + 4)) ↦ (p r₁.castSucc.succ).val) hp
        rw [val_case3Perm123_213, val_case3Perm123_213] at hr2
        have := r₁.isLt; have := r₂.isLt
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte] at hr2
        split_ifs at hr2 <;> omega,
     fun y ↦ by
      have hle := p0_val_le_two_of_mem_perm123_perm213 y.2
      rcases (show (y.1 0).val = 0 ∨ (y.1 0).val = 1 ∨ (y.1 0).val = 2 by omega) with
        h0 | h1 | h2
      · exact ⟨Sum.inl (), Subtype.ext (eq_case1_of_p0_eq_zero y.2 h0).symm⟩
      · obtain ⟨r, hr⟩ := eq_case2_of_p0_eq_one y.2 h1
        exact ⟨Sum.inr (Sum.inl r), Subtype.ext hr.symm⟩
      · obtain ⟨r, hr⟩ := eq_case3_of_p0_eq_two y.2 h2
        exact ⟨Sum.inr (Sum.inr r), Subtype.ext hr.symm⟩⟩

/-- For `2 ≤ n`, `|S_n^{(2)}(123 : 213)| = 2 * n - 2`. -/
theorem card_posRot2ChainFinset_perm123_perm213 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm213).card = 2 * n - 2 := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
  · decide
  · decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn4
    have heq := Fintype.card_congr (posRot2Chain123And213Equiv m)
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_coe] at heq
    omega

/-- For `2 ≤ n`, `|S_n^{(2)}(321 : 231)| = 2 * n - 2`. -/
theorem card_posRot2ChainFinset_perm321_perm231 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm231).card = 2 * n - 2 := by
  rw [← PatternPerm.complement_perm123, ← PatternPerm.complement_perm213,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm123_perm213 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(312 : 321)| = 2 * n - 2`. -/
theorem card_posRot2ChainFinset_perm312_perm321 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm321).card = 2 * n - 2 := by
  rw [← PatternPerm.reverse_perm213, ← PatternPerm.reverse_perm123,
    card_posRot2ChainFinset_reverse, card_posRot2ChainFinset_perm123_perm213 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(132 : 123)| = 2 * n - 2`. -/
theorem card_posRot2ChainFinset_perm132_perm123 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm123).card = 2 * n - 2 := by
  rw [← PatternPerm.revComplement_perm213, ← PatternPerm.revComplement_perm123,
    card_posRot2ChainFinset_revComplement, card_posRot2ChainFinset_perm123_perm213 hn]

/-- For `4 ≤ n`, `|S_n^{(2)}(123 : 213)|` (`2 * n - 2`) is strictly smaller than, and hence not
equal to, `|S_n(123, 213)|` (`2 ^ (n - 1)`). -/
theorem card_posRot2ChainFinset_perm123_perm213_ne_avoidsPair {n : ℕ} (hn : 4 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm213).card ≠
      (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm213).card := by
  rw [card_posRot2ChainFinset_perm123_perm213 (by omega),
    card_avoidsPairFinset_perm123_perm213 (by omega)]
  exact (two_mul_sub_two_lt_two_pow hn).ne

end Prop123And213

/-! ### 3. Linear 2-chain `(132 : 213)` (`2 * n - 2`) and complement partner -/

section Prop132And213

private def typeAPerm132_213 (m : ℕ) (l : Fin (m + 2)) : Equiv.Perm (Fin (m + 2)) :=
  posRot 1 (l.val + 1)

private lemma val_typeAPerm132_213 (m : ℕ) (l i : Fin (m + 2)) :
    (typeAPerm132_213 m l i).val =
      if i.val < m + 2 - l.val then i.val + l.val else i.val - (m + 2 - l.val) := by
  have hl := l.isLt; have hi := i.isLt
  dsimp only [typeAPerm132_213]
  split_ifs with hlt
  · rw [posRot_apply_of_lt 1 (by omega)]
    simp
  · rw [posRot_apply_of_ge 1 (by omega : l.val + 1 ≤ m + 2) (by omega)]
    simp

private lemma typeAPerm132_213_mem (m : ℕ) (l : Fin (m + 2)) :
    typeAPerm132_213 m l ∈ posRot2ChainFinset (m + 2) PatternPerm.perm132 PatternPerm.perm213 := by
  rw [mem_posRot2ChainFinset]
  dsimp only [typeAPerm132_213]
  rw [posRot_add_shift 1 (by omega) (by omega)]
  exact ⟨posRot_one_avoidsPattern_perm132 _ _, posRot_one_avoidsPattern_perm213 _ _⟩

private def typeBFun132_213 (m : ℕ) (t : Fin m) (i : Fin (m + 2)) : Fin (m + 2) :=
  if h0 : i.val = 0 then ⟨t.val + 1, by have := t.isLt; omega⟩
  else if hle : i.val ≤ t.val + 1 then ⟨i.val - 1, by have := t.isLt; omega⟩
  else i

private lemma val_typeBFun132_213 (m : ℕ) (t : Fin m) (i : Fin (m + 2)) :
    (typeBFun132_213 m t i).val =
      if i.val = 0 then t.val + 1
      else if i.val ≤ t.val + 1 then i.val - 1
      else i.val := by
  dsimp only [typeBFun132_213]; split_ifs <;> rfl

private noncomputable def typeBPerm132_213 (m : ℕ) (t : Fin m) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (typeBFun132_213 m t) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h
        rw [val_typeBFun132_213, val_typeBFun132_213] at hv
        have := i₁.isLt; have := i₂.isLt; have := t.isLt
        split_ifs at hv <;> omega,
       rfl⟩

private lemma val_typeBPerm132_213 (m : ℕ) (t : Fin m) (i : Fin (m + 2)) :
    (typeBPerm132_213 m t i).val =
      if i.val = 0 then t.val + 1
      else if i.val ≤ t.val + 1 then i.val - 1
      else i.val :=
  val_typeBFun132_213 m t i

private lemma val_posRot_two_typeBPerm132_213 (m : ℕ) (t : Fin m) (x : Fin (m + 2)) :
    (posRot (typeBPerm132_213 m t) 2 x).val =
      if x.val ≤ t.val then x.val
      else if x.val < m + 1 then x.val + 1
      else t.val + 1 := by
  by_cases hlt : x.val < m + 1
  · let j : Fin (m + 1) := ⟨x.val, hlt⟩
    have hxj : x = j.castSucc := Fin.ext (by simp [j])
    conv_lhs => rw [hxj, posRot_two_castSucc, val_typeBPerm132_213]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    dsimp only [j]
    have := t.isLt
    split_ifs <;> omega
  · have hlast : x = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    conv_lhs => rw [hlast, posRot_two_last, val_typeBPerm132_213]
    have := t.isLt; have := x.isLt; have : x.val = m + 1 := by omega
    simp only [this, Fin.val_zero, ↓reduceIte]
    split_ifs <;> omega

private lemma typeBPerm132_213_mem (m : ℕ) (t : Fin m) :
    typeBPerm132_213 m t ∈ posRot2ChainFinset (m + 2) PatternPerm.perm132 PatternPerm.perm213 := by
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm132_iff,
    Equiv.Perm.avoidsPattern_perm213_iff]
  refine ⟨fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_, fun a b c hab hbc ⟨hba', hac'⟩ ↦ ?_⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc
    have := c.isLt; have := t.isLt
    rw [Fin.lt_def, val_typeBPerm132_213, val_typeBPerm132_213] at hac' hcb'
    split_ifs at hac' hcb' <;> omega
  · have : a.val < b.val := hab; have : b.val < c.val := hbc
    have := c.isLt; have := t.isLt
    rw [Fin.lt_def, val_posRot_two_typeBPerm132_213, val_posRot_two_typeBPerm132_213] at hba' hac'
    split_ifs at hba' hac' <;> omega

private lemma structure_of_mem_perm132_perm213 {m : ℕ} {p : Equiv.Perm (Fin (m + 2))}
    (hp : p ∈ posRot2ChainFinset (m + 2) PatternPerm.perm132 PatternPerm.perm213) :
    p = typeAPerm132_213 m (p 0) ∨ ∃ t : Fin m, p = typeBPerm132_213 m t := by
  obtain ⟨h132, h213⟩ := mem_posRot2ChainFinset.mp hp
  let l := p 0
  have hl_lt := l.isLt
  have hlt_mono : ∀ {a b : Fin (m + 2)}, a < b → p a < l → p a < p b :=
    fun hab ha ↦ lt_p0_mono_of_posRot_avoids_perm213 h213 hab ha
  have hgt_mono : ∀ {a b : Fin (m + 2)}, 0 < a.val → a < b → l < p b → p a < p b := by
    intro a b ha0 hab hb; by_contra hnge
    have hba : p b < p a := lt_of_le_of_ne (not_lt.mp hnge) fun heq ↦ hab.ne (p.injective heq.symm)
    exact (Equiv.Perm.avoidsPattern_perm132_iff p).mp h132 0 a b
      (Fin.lt_def.mpr ha0) hab ⟨hb, hba⟩
  by_cases hbranch : l.val = 0 ∨ l.val = m + 1 ∨ l < p 1
  · left
    have hprefix_gt : ∀ {x : Fin (m + 2)}, 0 < x.val → x.val ≤ m + 1 - l.val → l < p x := by
      intro x hx0 hxle
      rcases hbranch with hl0 | hlm1 | hp1
      · have hne : p x ≠ l := fun h ↦ hx0.ne' (congrArg Fin.val (p.injective h))
        exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne.symm
      · omega
      · by_contra hnge
        have hxl : p x < l := lt_of_le_of_ne (not_lt.mp hnge) fun h ↦
          hx0.ne' (congrArg Fin.val (p.injective h))
        have hx1 : 1 < x.val := by
          by_contra hle1
          have hx_eq1 : x = 1 := Fin.ext (by rw [Fin.val_one]; omega)
          exact (hx_eq1 ▸ hxl).asymm hp1
        have hno_after : ∀ {y : Fin (m + 2)}, x < y → ¬ l < p y := by
          intro y hxy hly
          have h1x : (1 : Fin (m + 2)) < x := Fin.lt_def.mpr (by rw [Fin.val_one]; exact hx1)
          have hp1y : p 1 < p y := hgt_mono (by rw [Fin.val_one]; omega) (h1x.trans hxy) hly
          let u1 : Fin (m + 1) := ⟨0, by omega⟩
          let ux : Fin (m + 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
          let uy : Fin (m + 1) := ⟨y.val - 1, by have := y.isLt; omega⟩
          have hu1 : u1.succ = 1 := Fin.ext (by simp [u1])
          have hux : ux.succ = x := Fin.ext (by dsimp [ux]; omega)
          have huy : uy.succ = y := Fin.ext (by dsimp [uy]; omega)
          refine (Equiv.Perm.avoidsPattern_perm213_iff (posRot p 2)).mp h213
            u1.castSucc ux.castSucc uy.castSucc
            (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr (by dsimp [u1, ux]; omega)))
            (Fin.castSucc_lt_castSucc_iff.mpr
              (Fin.lt_def.mpr (by dsimp [ux, uy]; have : x.val < y.val := hxy; omega))) ?_
          rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc, hu1, hux, huy]
          exact ⟨hxl.trans hp1, hp1y⟩
        refine prefix_pigeonhole p
          (fun s : Fin (m + 1 - l.val) ↦ ⟨l.val + 1 + s.val, by have := s.isLt; omega⟩)
          (fun s₁ s₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun s h ↦ by have := congrArg Fin.val h; dsimp [l] at this; omega) hx0 hxle fun s ↦ ?_
        set y := p.symm ⟨l.val + 1 + s.val, by have := s.isLt; omega⟩
        have hpy : l < p y := Fin.lt_def.mpr (by simp [y]; omega)
        by_contra hge
        have hlt_xy : x < y := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hge)) fun h ↦
          hxl.asymm (h ▸ hpy)
        exact hno_after hlt_xy hpy
    have hprefix_val : ∀ {x : Fin (m + 2)}, 0 < x.val → x.val ≤ m + 1 - l.val →
        (p x).val = x.val + l.val := fun {x} hx0 hxle ↦ by
      have h := strictMono_slice_eq p (a := 1) (v := l.val + 1) (k := m + 1 - l.val) (by omega)
        (fun s ↦ hprefix_gt (by dsimp; omega) (by dsimp; have := s.isLt; omega))
        (fun s ↦ by have := (p ⟨1 + s.val, by omega⟩).isLt; omega)
        (fun s₁ s₂ hs ↦ hgt_mono (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; have : s₁.val < s₂.val := hs; omega))
          (hprefix_gt (by dsimp; omega) (by dsimp; have := s₂.isLt; omega)))
        (by omega : 1 ≤ x.val) (by omega)
      omega
    have hsuffix_lt : ∀ {x : Fin (m + 2)}, m + 2 - l.val ≤ x.val → p x < l := by
      intro x hxge; by_contra hnge
      rcases eq_or_lt_of_le (not_lt.mp hnge) with heq | hgt
      · have : x.val = 0 := congrArg Fin.val (p.injective heq.symm); omega
      · let y : Fin (m + 2) := ⟨(p x).val - l.val, by have := (p x).isLt; omega⟩
        have hy_val : (p y).val = (p x).val := by
          rw [hprefix_val (by dsimp [y]; have : l.val < (p x).val := hgt; omega)
            (by dsimp [y]; have := (p x).isLt; omega)]
          dsimp [y]; have : l.val < (p x).val := hgt; omega
        have : y.val = x.val := congrArg Fin.val (p.injective (Fin.ext hy_val))
        dsimp [y] at this; have := (p x).isLt; omega
    have hsuffix_val : ∀ {x : Fin (m + 2)}, m + 2 - l.val ≤ x.val →
        (p x).val = x.val - (m + 2 - l.val) := fun {x} hxge ↦ by
      have h := strictMono_slice_eq p (a := m + 2 - l.val) (v := 0) (k := l.val) (by omega)
        (fun _ ↦ Nat.zero_le _)
        (fun s ↦ by
          have : (p ⟨m + 2 - l.val + s.val, by omega⟩).val < l.val := hsuffix_lt (by dsimp; omega)
          omega)
        (fun s₁ s₂ hs ↦ hlt_mono (Fin.lt_def.mpr (by dsimp; have : s₁.val < s₂.val := hs; omega))
          (hsuffix_lt (by dsimp; omega))) hxge (by have := x.isLt; omega)
      omega
    ext i
    rw [val_typeAPerm132_213]
    split_ifs with hlt
    · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq]; simp
      · exact hprefix_val hipos (by omega)
    · exact hsuffix_val (by omega)
  · right
    push Not at hbranch
    obtain ⟨hl_ne0, hl_nem1, hp1_le⟩ := hbranch
    have hl_pos : 0 < l.val := Nat.pos_of_ne_zero hl_ne0
    have hl_le_m : l.val ≤ m := by omega
    have hp1_lt : p 1 < l :=
      lt_of_le_of_ne hp1_le fun h ↦ by
        have := congrArg Fin.val (p.injective h); simp at this
    let t : Fin m := ⟨l.val - 1, by omega⟩
    have ht_val : t.val + 1 = l.val := by dsimp [t]; omega
    have hprefix_lt : ∀ {x : Fin (m + 2)}, 0 < x.val → x.val ≤ l.val → p x < l := by
      intro x hx0 hxle; by_contra hnge
      have hlx : l < p x := lt_of_le_of_ne (not_lt.mp hnge) fun h ↦
        hx0.ne' (congrArg Fin.val (p.injective h.symm))
      have hx1 : 1 < x.val := by
        by_contra hle1
        have hx_eq1 : x = 1 := Fin.ext (by rw [Fin.val_one]; omega)
        exact hp1_lt.asymm (hx_eq1 ▸ hlx)
      have hno_after : ∀ {y : Fin (m + 2)}, x < y → ¬ p y < l := by
        intro y hxy hyl
        have h1x : (1 : Fin (m + 2)) < x := Fin.lt_def.mpr (by rw [Fin.val_one]; exact hx1)
        have hp1y : p 1 < p y := hlt_mono (h1x.trans hxy) hp1_lt
        exact (Equiv.Perm.avoidsPattern_perm132_iff p).mp h132 1 x y h1x hxy
          ⟨hp1y, hyl.trans hlx⟩
      refine prefix_pigeonhole p (fun s : Fin l.val ↦ ⟨s.val, by have := s.isLt; omega⟩)
        (fun s₁ s₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun s h ↦ by have := congrArg Fin.val h; dsimp [l] at this; have := s.isLt; omega)
        hx0 hxle fun s ↦ ?_
      set y := p.symm ⟨s.val, by have := s.isLt; omega⟩
      have hpy : p y < l := Fin.lt_def.mpr (by simp [y])
      by_contra hge
      have hlt_xy : x < y := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hge)) fun h ↦
        (h ▸ hpy).asymm hlx
      exact hno_after hlt_xy hpy
    have hprefix_val : ∀ {x : Fin (m + 2)}, 0 < x.val → x.val ≤ l.val →
        (p x).val = x.val - 1 := fun {x} hx0 hxle ↦ by
      have h := strictMono_slice_eq p (a := 1) (v := 0) (k := l.val) (by omega)
        (fun _ ↦ Nat.zero_le _)
        (fun s ↦ by
          have : (p ⟨1 + s.val, by omega⟩).val < l.val :=
            hprefix_lt (by dsimp; omega) (by dsimp; have := s.isLt; omega)
          omega)
        (fun s₁ s₂ hs ↦ hlt_mono (Fin.lt_def.mpr (by dsimp; have : s₁.val < s₂.val := hs; omega))
          (hprefix_lt (by dsimp; omega) (by dsimp; have := s₁.isLt; omega)))
        (by omega : 1 ≤ x.val) (by omega)
      omega
    have hsuffix_gt : ∀ {x : Fin (m + 2)}, l.val < x.val → l < p x := by
      intro x hxgt; by_contra hnge
      rcases eq_or_lt_of_le (not_lt.mp hnge) with heq | hlt
      · have : x.val = 0 := congrArg Fin.val (p.injective heq); omega
      · let y : Fin (m + 2) := ⟨(p x).val + 1, by have : (p x).val < l.val := hlt; omega⟩
        have hy_val : (p y).val = (p x).val := by
          rw [hprefix_val (by dsimp [y]; omega)
            (by dsimp [y]; have : (p x).val < l.val := hlt; omega)]
          dsimp [y]
        have : y.val = x.val := congrArg Fin.val (p.injective (Fin.ext hy_val))
        dsimp [y] at this; have : (p x).val < l.val := hlt; omega
    have hsuffix_val : ∀ {x : Fin (m + 2)}, l.val < x.val → (p x).val = x.val := fun {x} hxgt ↦ by
      have h := strictMono_slice_eq p (a := l.val + 1) (v := l.val + 1) (k := m + 1 - l.val)
        (by omega) (fun s ↦ hsuffix_gt (by dsimp; omega))
        (fun s ↦ by have := (p ⟨l.val + 1 + s.val, by omega⟩).isLt; omega)
        (fun s₁ s₂ hs ↦ hgt_mono (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; have : s₁.val < s₂.val := hs; omega))
          (hsuffix_gt (by dsimp; omega))) (by omega : l.val + 1 ≤ x.val)
        (by have := x.isLt; omega)
      omega
    refine ⟨t, ?_⟩
    ext i
    rw [val_typeBPerm132_213, ht_val]
    split_ifs with hi0 hile
    · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq]
    · exact hprefix_val (Nat.pos_of_ne_zero hi0) hile
    · exact hsuffix_val (by omega)

private lemma val_typeAPerm132_213_zero (m : ℕ) (l : Fin (m + 2)) :
    (typeAPerm132_213 m l 0).val = l.val := by
  rw [val_typeAPerm132_213, Fin.val_zero, ite_eq_left (by have := l.isLt; omega)]
  omega

private lemma val_typeAPerm132_213_one (m : ℕ) {l : Fin (m + 2)} (hl : l.val ≤ m) :
    (typeAPerm132_213 m l 1).val = l.val + 1 := by
  rw [val_typeAPerm132_213, Fin.val_one, ite_eq_left (by omega)]
  omega

private lemma val_typeBPerm132_213_zero (m : ℕ) (t : Fin m) :
    (typeBPerm132_213 m t 0).val = t.val + 1 := by
  rw [val_typeBPerm132_213, Fin.val_zero]; simp

private lemma val_typeBPerm132_213_one (m : ℕ) (t : Fin m) :
    (typeBPerm132_213 m t 1).val = 0 := by
  rw [val_typeBPerm132_213, Fin.val_one]; simp

private noncomputable def posRot2Chain132And213Equiv (m : ℕ) :
    Fin (m + 2) ⊕ Fin m ≃
      posRot2ChainFinset (m + 2) PatternPerm.perm132 PatternPerm.perm213 :=
  Equiv.ofBijective
    (fun x ↦ match x with
      | Sum.inl l => ⟨typeAPerm132_213 m l, typeAPerm132_213_mem m l⟩
      | Sum.inr t => ⟨typeBPerm132_213 m t, typeBPerm132_213_mem m t⟩)
    ⟨fun x₁ x₂ h ↦ by
      have hp : _ = _ := congrArg Subtype.val h
      rcases x₁ with l₁ | t₁ <;> rcases x₂ with l₂ | t₂ <;> dsimp only at hp
      · congr 1
        refine Fin.ext ?_
        have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) ↦ (p 0).val) hp
        rwa [val_typeAPerm132_213_zero, val_typeAPerm132_213_zero] at h0
      · exfalso
        have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) ↦ (p 0).val) hp
        have h1 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) ↦ (p 1).val) hp
        rw [val_typeAPerm132_213_zero, val_typeBPerm132_213_zero] at h0
        have hl₁ : l₁.val ≤ m := by have := t₂.isLt; omega
        rw [val_typeAPerm132_213_one m hl₁, val_typeBPerm132_213_one] at h1
        omega
      · exfalso
        have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) ↦ (p 0).val) hp
        have h1 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) ↦ (p 1).val) hp
        rw [val_typeBPerm132_213_zero, val_typeAPerm132_213_zero] at h0
        have hl₂ : l₂.val ≤ m := by have := t₁.isLt; omega
        rw [val_typeBPerm132_213_one, val_typeAPerm132_213_one m hl₂] at h1
        omega
      · congr 1
        refine Fin.ext ?_
        have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) ↦ (p 0).val) hp
        rw [val_typeBPerm132_213_zero, val_typeBPerm132_213_zero] at h0
        omega,
     fun y ↦ by
      rcases structure_of_mem_perm132_perm213 y.2 with hA | ⟨t, hB⟩
      · exact ⟨Sum.inl (y.1 0), Subtype.ext hA.symm⟩
      · exact ⟨Sum.inr t, Subtype.ext hB.symm⟩⟩

/-- For `2 ≤ n`, `|S_n^{(2)}(132 : 213)| = 2 * n - 2`. -/
theorem card_posRot2ChainFinset_perm132_perm213 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm213).card = 2 * n - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq := Fintype.card_congr (posRot2Chain132And213Equiv m)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at heq
  omega

/-- For `2 ≤ n`, `|S_n^{(2)}(312 : 231)| = 2 * n - 2`. -/
theorem card_posRot2ChainFinset_perm312_perm231 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm231).card = 2 * n - 2 := by
  rw [← PatternPerm.complement_perm132, ← PatternPerm.complement_perm213,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm132_perm213 hn]

/-- For `4 ≤ n`, `|S_n^{(2)}(132 : 213)|` (`2 * n - 2`) is strictly smaller than, and hence not
equal to, `|S_n(132, 213)|` (`2 ^ (n - 1)`). -/
theorem card_posRot2ChainFinset_perm132_perm213_ne_avoidsPair {n : ℕ} (hn : 4 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm213).card ≠
      (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm213).card := by
  rw [card_posRot2ChainFinset_perm132_perm213 (by omega),
    card_avoidsPairFinset_perm132_perm213 (by omega)]
  exact (two_mul_sub_two_lt_two_pow hn).ne

end Prop132And213

/-! ### 4. Self-shifted exponential 2-chain `(213 : 132)` (`(n + 2) * 2 ^ (n - 3)`) -/

section Prop213And132

private def build213_132Fun {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin (m - l.val)))
    (β : Equiv.Perm (Fin l.val)) (i : Fin (m + 1)) : Fin (m + 1) :=
  if h0 : i.val = 0 then l
  else if hle : i.val ≤ m - l.val then
    ⟨l.val + 1 + (α ⟨i.val - 1, by omega⟩).val,
      by have := (α ⟨i.val - 1, by omega⟩).isLt; omega⟩
  else
    ⟨(β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).val,
      by have := (β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).isLt
         have := l.isLt; omega⟩

private lemma val_build213_132Fun {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin (m - l.val)))
    (β : Equiv.Perm (Fin l.val)) (i : Fin (m + 1)) :
    (build213_132Fun l α β i).val =
      if h0 : i.val = 0 then l.val
      else if hle : i.val ≤ m - l.val then l.val + 1 + (α ⟨i.val - 1, by omega⟩).val
      else (β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).val := by
  dsimp only [build213_132Fun]; split_ifs <;> rfl

private noncomputable def build213_132 {m : ℕ} (l : Fin (m + 1))
    (α : Equiv.Perm (Fin (m - l.val))) (β : Equiv.Perm (Fin l.val)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (build213_132Fun l α β) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h
        rw [val_build213_132Fun, val_build213_132Fun] at hv
        have := i₁.isLt; have := i₂.isLt; have := l.isLt
        by_cases h10 : i₁.val = 0 <;> by_cases h20 : i₂.val = 0
        · omega
        · by_cases h2le : i₂.val ≤ m - l.val
          · simp only [h10, h20, h2le, ↓reduceDIte] at hv; omega
          · simp only [h10, h20, h2le, ↓reduceDIte] at hv
            have := (β ⟨i₂.val - (m - l.val + 1), by omega⟩).isLt; omega
        · by_cases h1le : i₁.val ≤ m - l.val
          · simp only [h10, h1le, h20, ↓reduceDIte] at hv; omega
          · simp only [h10, h1le, h20, ↓reduceDIte] at hv
            have := (β ⟨i₁.val - (m - l.val + 1), by omega⟩).isLt; omega
        · by_cases h1le : i₁.val ≤ m - l.val <;> by_cases h2le : i₂.val ≤ m - l.val
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have ha_eq : (⟨i₁.val - 1, by omega⟩ : Fin (m - l.val)) = ⟨i₂.val - 1, by omega⟩ :=
              α.injective (Fin.ext (by omega))
            have hinj := congrArg Fin.val ha_eq
            dsimp only at hinj; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have := (β ⟨i₂.val - (m - l.val + 1), by omega⟩).isLt; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have := (β ⟨i₁.val - (m - l.val + 1), by omega⟩).isLt; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have hinj := congrArg Fin.val (β.injective (Fin.ext hv))
            dsimp only at hinj; omega,
       rfl⟩

private lemma val_build213_132 {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin (m - l.val)))
    (β : Equiv.Perm (Fin l.val)) (i : Fin (m + 1)) :
    (build213_132 l α β i).val =
      if h0 : i.val = 0 then l.val
      else if hle : i.val ≤ m - l.val then l.val + 1 + (α ⟨i.val - 1, by omega⟩).val
      else (β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).val :=
  val_build213_132Fun l α β i

private lemma val_posRot_two_build213_132 {m : ℕ} (l : Fin (m + 1))
    (α : Equiv.Perm (Fin (m - l.val))) (β : Equiv.Perm (Fin l.val)) (x : Fin (m + 1)) :
    (posRot (build213_132 l α β) 2 x).val =
      if h1 : x.val < m - l.val then l.val + 1 + (α ⟨x.val, h1⟩).val
      else if h2 : x.val < m then (β ⟨x.val - (m - l.val), by omega⟩).val
      else l.val := by
  by_cases hxm : x.val < m
  · let j : Fin m := ⟨x.val, hxm⟩
    have hxj : x = j.castSucc := Fin.ext (by simp [j])
    conv_lhs => rw [hxj, posRot_two_castSucc, val_build213_132]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    by_cases hlt : x.val < m - l.val
    · have hle : j.val + 1 ≤ m - l.val := by dsimp [j]; omega
      simp only [hle, hlt, ↓reduceDIte]
      exact congrArg (l.val + 1 + ·) (congrArg Fin.val (congrArg α (Fin.ext (by dsimp [j]))))
    · have hnle : ¬ j.val + 1 ≤ m - l.val := by dsimp [j]; omega
      simp only [hnle, hlt, hxm, ↓reduceDIte]
      exact congrArg Fin.val (congrArg β (Fin.ext (by dsimp [j]; omega)))
  · have hlast : x = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    conv_lhs => rw [hlast, posRot_two_last, val_build213_132]
    have hn1 : ¬ x.val < m - l.val := by omega
    simp [hn1, hxm]

private lemma build213_132_mem {m : ℕ} (l : Fin (m + 1))
    {α : Equiv.Perm (Fin (m - l.val))} {β : Equiv.Perm (Fin l.val)}
    (hα : α ∈ avoidsPairFinset (m - l.val) PatternPerm.perm213 PatternPerm.perm132)
    (hβ : β ∈ avoidsPairFinset l.val PatternPerm.perm213 PatternPerm.perm132) :
    build213_132 l α β ∈ posRot2ChainFinset (m + 1) PatternPerm.perm213 PatternPerm.perm132 := by
  obtain ⟨hα213, hα132⟩ := mem_avoidsPairFinset.mp hα
  obtain ⟨hβ213, hβ132⟩ := mem_avoidsPairFinset.mp hβ
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm213_iff,
    Equiv.Perm.avoidsPattern_perm132_iff]
  refine ⟨fun a b c hab hbc ⟨hba', hac'⟩ ↦ ?_, fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc
    have := c.isLt; have := l.isLt
    rw [Fin.lt_def, val_build213_132, val_build213_132] at hba' hac'
    have hb0 : b.val ≠ 0 := by omega
    have hc0 : c.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · simp only [ha0, hb0, hc0, ↓reduceDIte] at hba' hac'
      by_cases hble : b.val ≤ m - l.val
      · simp only [hble, ↓reduceDIte] at hba'; omega
      · have hcle : ¬ c.val ≤ m - l.val := by omega
        simp only [hcle, ↓reduceDIte] at hac'
        have := (β ⟨c.val - (m - l.val + 1), by omega⟩).isLt; omega
    · by_cases hale : a.val ≤ m - l.val
      · simp only [ha0, hb0, hc0, hale, ↓reduceDIte] at hba' hac'
        by_cases hcle : c.val ≤ m - l.val
        · have hble : b.val ≤ m - l.val := by omega
          simp only [hble, hcle, ↓reduceDIte] at hba' hac'
          exact (Equiv.Perm.avoidsPattern_perm213_iff α).mp hα213
            ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
            ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
        · simp only [hcle, ↓reduceDIte] at hac'
          have := (β ⟨c.val - (m - l.val + 1), by omega⟩).isLt; omega
      · have hble : ¬ b.val ≤ m - l.val := by omega
        have hcle : ¬ c.val ≤ m - l.val := by omega
        simp only [ha0, hb0, hc0, hale, hble, hcle, ↓reduceDIte] at hba' hac'
        exact (Equiv.Perm.avoidsPattern_perm213_iff β).mp hβ213
          ⟨a.val - (m - l.val + 1), by omega⟩ ⟨b.val - (m - l.val + 1), by omega⟩
          ⟨c.val - (m - l.val + 1), by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          ⟨Fin.lt_def.mpr hba', Fin.lt_def.mpr hac'⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc
    have := c.isLt; have := l.isLt
    rw [Fin.lt_def, val_posRot_two_build213_132, val_posRot_two_build213_132] at hac' hcb'
    by_cases ha1 : a.val < m - l.val
    · simp only [ha1, ↓reduceDIte] at hac'
      by_cases hc1 : c.val < m - l.val
      · have hb1 : b.val < m - l.val := by omega
        simp only [hb1, hc1, ↓reduceDIte] at hac' hcb'
        exact (Equiv.Perm.avoidsPattern_perm132_iff α).mp hα132
          ⟨a.val, ha1⟩ ⟨b.val, hb1⟩ ⟨c.val, hc1⟩
          (Fin.lt_def.mpr hab) (Fin.lt_def.mpr hbc)
          ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
      · simp only [hc1, ↓reduceDIte] at hac'
        split_ifs at hac' with hc2
        · have := (β ⟨c.val - (m - l.val), by omega⟩).isLt; omega
        · omega
    · have ha2 : a.val < m := by omega
      have hb1 : ¬ b.val < m - l.val := by omega
      have hb2 : b.val < m := by omega
      have hc1 : ¬ c.val < m - l.val := by omega
      simp only [ha1, ha2, hb1, hb2, hc1, ↓reduceDIte] at hac' hcb'
      by_cases hc2 : c.val < m
      · simp only [hc2, ↓reduceDIte] at hac' hcb'
        exact (Equiv.Perm.avoidsPattern_perm132_iff β).mp hβ132
          ⟨a.val - (m - l.val), by omega⟩ ⟨b.val - (m - l.val), by omega⟩
          ⟨c.val - (m - l.val), by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          ⟨Fin.lt_def.mpr hac', Fin.lt_def.mpr hcb'⟩
      · simp only [hc2, ↓reduceDIte] at hcb'
        have := (β ⟨b.val - (m - l.val), by omega⟩).isLt; omega

private lemma structure_of_mem_perm213_perm132 {m : ℕ} {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ posRot2ChainFinset (m + 1) PatternPerm.perm213 PatternPerm.perm132) :
    ∃ (α : avoidsPairFinset (m - (p 0).val) PatternPerm.perm213 PatternPerm.perm132)
      (β : avoidsPairFinset (p 0).val PatternPerm.perm213 PatternPerm.perm132),
      build213_132 (p 0) α.1 β.1 = p := by
  obtain ⟨h213, h132⟩ := mem_posRot2ChainFinset.mp hp
  let l := p 0
  have hl_lt := l.isLt
  have hprefix_gt : ∀ {x : Fin (m + 1)}, 0 < x.val → x.val ≤ m - l.val → l < p x := by
    intro x hx0 hxle
    by_contra hnge
    have hxl : p x < l := lt_of_le_of_ne (not_lt.mp hnge) fun heq ↦
      hx0.ne' (congrArg Fin.val (p.injective heq))
    refine prefix_pigeonhole p
      (fun t : Fin (m - l.val) ↦ ⟨l.val + 1 + t.val, by have := t.isLt; omega⟩)
      (fun t₁ t₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun t h ↦ by have := congrArg Fin.val h; dsimp [l] at this; omega) hx0 hxle fun t ↦ ?_
    set y := p.symm ⟨l.val + 1 + t.val, by have := t.isLt; omega⟩
    have hpy : l < p y := Fin.lt_def.mpr (by simp [y]; omega)
    by_contra hge
    have hlt_xy : x < y := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hge)) fun h ↦
      hxl.asymm (h ▸ hpy)
    exact (Equiv.Perm.avoidsPattern_perm213_iff p).mp h213 0 x y
      (Fin.lt_def.mpr hx0) hlt_xy ⟨hxl, hpy⟩
  let fα : Fin (m - l.val) → Fin (m - l.val) := fun t ↦
    let x : Fin (m + 1) := ⟨t.val + 1, by have := t.isLt; omega⟩
    ⟨(p x).val - (l.val + 1),
      by have := (p x).isLt
         have : l.val < (p x).val := hprefix_gt (x := x) (by dsimp [x]; omega) (by dsimp [x]; omega)
         omega⟩
  have hfα_inj : Function.Injective fα := fun t₁ t₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [fα] at hv
    have h1 : l.val < (p ⟨t₁.val + 1, by have := t₁.isLt; omega⟩).val :=
      hprefix_gt (by dsimp; omega) (by dsimp; have := t₁.isLt; omega)
    have h2 : l.val < (p ⟨t₂.val + 1, by have := t₂.isLt; omega⟩).val :=
      hprefix_gt (by dsimp; omega) (by dsimp; have := t₂.isLt; omega)
    have hp_eq : (⟨t₁.val + 1, by have := t₁.isLt; omega⟩ : Fin (m + 1)) =
        ⟨t₂.val + 1, by have := t₂.isLt; omega⟩ :=
      p.injective (Fin.ext (by omega))
    have hinj := congrArg Fin.val hp_eq
    exact Fin.ext (by dsimp only at hinj; omega)
  let α : Equiv.Perm (Fin (m - l.val)) :=
    Equiv.ofBijective fα ((Fintype.bijective_iff_injective_and_card fα).mpr ⟨hfα_inj, rfl⟩)
  have hα_apply : ∀ t : Fin (m - l.val),
      l.val + 1 + (α t).val = (p ⟨t.val + 1, by have := t.isLt; omega⟩).val := fun t ↦ by
    have : (α t).val = (p ⟨t.val + 1, by have := t.isLt; omega⟩).val - (l.val + 1) := rfl
    have hgt : l.val < (p ⟨t.val + 1, by have := t.isLt; omega⟩).val :=
      hprefix_gt (by dsimp; omega) (by dsimp; have := t.isLt; omega)
    omega
  have hsuffix_lt : ∀ {x : Fin (m + 1)}, m - l.val < x.val → (p x).val < l.val := by
    intro x hxgt; by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · have : x.val = 0 := congrArg Fin.val (p.injective (Fin.ext heq.symm)); omega
    · let t := α.symm ⟨(p x).val - (l.val + 1), by have := (p x).isLt; omega⟩
      have hval : (p ⟨t.val + 1, by have := t.isLt; omega⟩).val = (p x).val := by
        rw [← hα_apply t]; simp [t]; omega
      have hx_eq := congrArg Fin.val (p.injective (Fin.ext hval))
      dsimp at hx_eq; have := t.isLt; omega
  let fβ : Fin l.val → Fin l.val := fun t ↦
    let x : Fin (m + 1) := ⟨m - l.val + 1 + t.val, by have := t.isLt; omega⟩
    ⟨(p x).val, hsuffix_lt (x := x) (by dsimp [x]; omega)⟩
  have hfβ_inj : Function.Injective fβ := fun t₁ t₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [fβ] at hv
    have hinj := congrArg Fin.val (p.injective (Fin.ext hv))
    exact Fin.ext (by dsimp at hinj; omega)
  let β : Equiv.Perm (Fin l.val) :=
    Equiv.ofBijective fβ ((Fintype.bijective_iff_injective_and_card fβ).mpr ⟨hfβ_inj, rfl⟩)
  have hβ_apply : ∀ t : Fin l.val,
      (β t).val = (p ⟨m - l.val + 1 + t.val, by have := t.isLt; omega⟩).val := fun _ ↦ rfl
  have hα_mem : α ∈ avoidsPairFinset (m - l.val) PatternPerm.perm213 PatternPerm.perm132 := by
    rw [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm213_iff,
      Equiv.Perm.avoidsPattern_perm132_iff]
    refine ⟨fun a b c hab hbc ⟨hba', hac'⟩ ↦ ?_, fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_⟩
    · let xa : Fin (m + 1) := ⟨a.val + 1, by have := a.isLt; omega⟩
      let xb : Fin (m + 1) := ⟨b.val + 1, by have := b.isLt; omega⟩
      let xc : Fin (m + 1) := ⟨c.val + 1, by have := c.isLt; omega⟩
      have : (α b).val < (α a).val := hba'; have : (α a).val < (α c).val := hac'
      have ha' := hα_apply a; have hb' := hα_apply b; have hc' := hα_apply c
      exact (Equiv.Perm.avoidsPattern_perm213_iff p).mp h213 xa xb xc
        (Fin.lt_def.mpr (Nat.succ_lt_succ hab)) (Fin.lt_def.mpr (Nat.succ_lt_succ hbc))
        ⟨Fin.lt_def.mpr (by dsimp [xa, xb]; omega), Fin.lt_def.mpr (by dsimp [xa, xc]; omega)⟩
    · let ya : Fin m := ⟨a.val, by have := a.isLt; omega⟩
      let yb : Fin m := ⟨b.val, by have := b.isLt; omega⟩
      let yc : Fin m := ⟨c.val, by have := c.isLt; omega⟩
      refine (Equiv.Perm.avoidsPattern_perm132_iff (posRot p 2)).mp h132
        ya.castSucc yb.castSucc yc.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr hab))
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr hbc)) ?_
      rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc]
      have : (α a).val < (α c).val := hac'; have : (α c).val < (α b).val := hcb'
      have ha' := hα_apply a; have hb' := hα_apply b; have hc' := hα_apply c
      have hya : ya.succ = ⟨a.val + 1, by have := a.isLt; omega⟩ := Fin.ext (by simp [ya])
      have hyb : yb.succ = ⟨b.val + 1, by have := b.isLt; omega⟩ := Fin.ext (by simp [yb])
      have hyc : yc.succ = ⟨c.val + 1, by have := c.isLt; omega⟩ := Fin.ext (by simp [yc])
      rw [hya, hyb, hyc]
      exact ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  have hβ_mem : β ∈ avoidsPairFinset l.val PatternPerm.perm213 PatternPerm.perm132 := by
    rw [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm213_iff,
      Equiv.Perm.avoidsPattern_perm132_iff]
    refine ⟨fun a b c hab hbc ⟨hba', hac'⟩ ↦ ?_, fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_⟩
    · let xa : Fin (m + 1) := ⟨m - l.val + 1 + a.val, by have := a.isLt; omega⟩
      let xb : Fin (m + 1) := ⟨m - l.val + 1 + b.val, by have := b.isLt; omega⟩
      let xc : Fin (m + 1) := ⟨m - l.val + 1 + c.val, by have := c.isLt; omega⟩
      exact (Equiv.Perm.avoidsPattern_perm213_iff p).mp h213 xa xb xc
        (Fin.lt_def.mpr (by dsimp [xa, xb]; have : a.val < b.val := hab; omega))
        (Fin.lt_def.mpr (by dsimp [xb, xc]; have : b.val < c.val := hbc; omega))
        ⟨Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hba'),
         Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hac')⟩
    · let ya : Fin m := ⟨m - l.val + a.val, by have := a.isLt; omega⟩
      let yb : Fin m := ⟨m - l.val + b.val, by have := b.isLt; omega⟩
      let yc : Fin m := ⟨m - l.val + c.val, by have := c.isLt; omega⟩
      refine (Equiv.Perm.avoidsPattern_perm132_iff (posRot p 2)).mp h132
        ya.castSucc yb.castSucc yc.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr
          (Fin.lt_def.mpr (by dsimp [ya, yb]; have : a.val < b.val := hab; omega)))
        (Fin.castSucc_lt_castSucc_iff.mpr
          (Fin.lt_def.mpr (by dsimp [yb, yc]; have : b.val < c.val := hbc; omega))) ?_
      rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc]
      have hya : ya.succ = ⟨m - l.val + 1 + a.val, by have := a.isLt; omega⟩ :=
        Fin.ext (by dsimp [ya]; omega)
      have hyb : yb.succ = ⟨m - l.val + 1 + b.val, by have := b.isLt; omega⟩ :=
        Fin.ext (by dsimp [yb]; omega)
      have hyc : yc.succ = ⟨m - l.val + 1 + c.val, by have := c.isLt; omega⟩ :=
        Fin.ext (by dsimp [yc]; omega)
      rw [hya, hyb, hyc]
      exact ⟨Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hac'),
             Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hcb')⟩
  refine ⟨⟨α, hα_mem⟩, ⟨β, hβ_mem⟩, ?_⟩
  ext i
  rw [val_build213_132]
  split_ifs with hi0 hle
  · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq]
  · rw [hα_apply]
    exact congrArg (fun x ↦ (p x).val) (Fin.ext (by dsimp; omega))
  · rw [hβ_apply]
    exact congrArg (fun x ↦ (p x).val) (Fin.ext (by have := i.isLt; dsimp; omega))

private noncomputable def posRot2Chain213And132Equiv (m : ℕ) :
    ((l : Fin (m + 1)) ×
      (avoidsPairFinset (m - l.val) PatternPerm.perm213 PatternPerm.perm132 ×
       avoidsPairFinset l.val PatternPerm.perm213 PatternPerm.perm132)) ≃
      posRot2ChainFinset (m + 1) PatternPerm.perm213 PatternPerm.perm132 :=
  Equiv.ofBijective
    (fun x ↦ ⟨build213_132 x.1 x.2.1.1 x.2.2.1, build213_132_mem x.1 x.2.1.2 x.2.2.2⟩)
    ⟨fun x₁ x₂ h ↦ by
      rcases x₁ with ⟨l₁, α₁, β₁⟩; rcases x₂ with ⟨l₂, α₂, β₂⟩
      have hp : build213_132 l₁ α₁.1 β₁.1 = build213_132 l₂ α₂.1 β₂.1 := congrArg Subtype.val h
      have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ (p 0).val) hp
      simp only [val_build213_132, Fin.val_zero, ↓reduceDIte] at h0
      have hl : l₁ = l₂ := Fin.ext h0; subst hl
      refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
      · refine Subtype.ext (Equiv.ext fun (t : Fin (m - l₁.val)) ↦ Fin.ext ?_)
        let idx : Fin (m + 1) := ⟨t.val + 1, by have := t.isLt; omega⟩
        have ht := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ (p idx).val) hp
        have hn0 : idx.val ≠ 0 := by dsimp [idx]; omega
        have hle : idx.val ≤ m - l₁.val := by dsimp [idx]; have := t.isLt; omega
        simp only [val_build213_132, hn0, hle, ↓reduceDIte] at ht
        have hidx : (⟨idx.val - 1, by omega⟩ : Fin (m - l₁.val)) = t := Fin.ext (by dsimp [idx])
        rw [hidx] at ht
        exact Nat.add_left_cancel ht
      · refine Subtype.ext (Equiv.ext fun (t : Fin l₁.val) ↦ Fin.ext ?_)
        have hl_lt := l₁.isLt
        let idx : Fin (m + 1) := ⟨m - l₁.val + 1 + t.val, by have := t.isLt; omega⟩
        have ht := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ (p idx).val) hp
        have hn0 : idx.val ≠ 0 := by dsimp [idx]; omega
        have hnle : ¬ idx.val ≤ m - l₁.val := by dsimp [idx]; omega
        simp only [val_build213_132, hn0, hnle, ↓reduceDIte] at ht
        have hidx : (⟨idx.val - (m - l₁.val + 1), by have := idx.isLt; omega⟩ : Fin l₁.val) = t :=
          Fin.ext (by dsimp [idx]; omega)
        simpa only [hidx] using ht,
     fun y ↦ by
      obtain ⟨α, β, hαβ⟩ := structure_of_mem_perm213_perm132 y.2
      exact ⟨⟨y.1 0, α, β⟩, Subtype.ext hαβ⟩⟩

private lemma card_avoidsPairFinset_perm213_perm132 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm213 PatternPerm.perm132).card = 2 ^ (n - 1) := by
  rw [card_avoidsPairFinset_comm, card_avoidsPairFinset_perm132_perm213 hn]

/-- Cleared-denominator `ℕ` form for `(213 : 132)`: for all `2 ≤ n`,
`2 * |S_n^{(2)}(213 : 132)| = (n + 2) * 2 ^ (n - 2)`. -/
theorem two_mul_card_posRot2ChainFinset_perm213_perm132 {n : ℕ} (hn : 2 ≤ n) :
    2 * (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm132).card =
      (n + 2) * 2 ^ (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq := Fintype.card_congr (posRot2Chain213And132Equiv (k + 1))
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe] at heq
  rw [← heq, Finset.mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
    card_avoidsPairFinset_zero, card_avoidsPairFinset_perm213_perm132 (by omega : 1 ≤ k + 1),
    Nat.add_sub_cancel, mul_one]
  rw [Nat.sub_self, card_avoidsPairFinset_zero, one_mul]
  have hmid : ∀ x : Fin k,
      2 * ((avoidsPairFinset (k + 1 - (x.val + 1)) PatternPerm.perm213 PatternPerm.perm132).card *
        (avoidsPairFinset (x.val + 1) PatternPerm.perm213 PatternPerm.perm132).card) = 2 ^ k := by
    intro x
    have hx := x.isLt
    rw [card_avoidsPairFinset_perm213_perm132 (by omega),
      card_avoidsPairFinset_perm213_perm132 (by omega), Nat.add_sub_cancel]
    calc 2 * (2 ^ (k + 1 - (x.val + 1) - 1) * 2 ^ x.val)
        = 2 ^ 1 * (2 ^ (k - 1 - x.val) * 2 ^ x.val) := by
          rw [pow_one, show k + 1 - (x.val + 1) - 1 = k - 1 - x.val by omega]
      _ = 2 ^ (1 + (k - 1 - x.val) + x.val) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
      _ = 2 ^ k := by congr 1; omega
  rw [Finset.sum_congr rfl (fun x _ ↦ hmid x), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  calc 2 * 2 ^ k + k * 2 ^ k + 2 * 2 ^ k
      = (2 + k + 2) * 2 ^ k := by rw [← Nat.add_mul, ← Nat.add_mul]
    _ = (k + 2 + 2) * 2 ^ (k + 2 - 2) := by simp [Nat.add_comm, Nat.add_left_comm]

/-- Exact `ℚ` enumeration for `(213 : 132)`: for all `2 ≤ n`,
`(|S_n^{(2)}(213 : 132)| : ℚ) = (n + 2) * 2 ^ (n - 3)`. -/
theorem card_posRot2ChainFinset_perm213_perm132_rat {n : ℕ} (hn : 2 ≤ n) :
    ((posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm132).card : ℚ) =
      (n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
  have hnat := two_mul_card_posRot2ChainFinset_perm213_perm132 hn
  have hq : (2 : ℚ) * ((posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm132).card : ℚ) =
      ((n : ℚ) + 2) * (2 : ℚ) ^ (n - 2) := by exact_mod_cast hnat
  apply mul_left_cancel₀ (by decide : (2 : ℚ) ≠ 0)
  rw [hq]
  calc ((n : ℚ) + 2) * (2 : ℚ) ^ (n - 2)
      = ((n : ℚ) + 2) * (2 : ℚ) ^ (((n - 2 : ℕ) : ℤ)) := by rw [zpow_natCast]
    _ = ((n : ℚ) + 2) * (2 : ℚ) ^ ((1 : ℤ) + ((n : ℤ) - 3)) := by congr 2; omega
    _ = ((n : ℚ) + 2) * ((2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3)) := by
          rw [zpow_one_add₀ (by decide : (2 : ℚ) ≠ 0)]
    _ = (2 : ℚ) * (((n : ℚ) + 2) * (2 : ℚ) ^ ((n : ℤ) - 3)) := by
          rw [← mul_assoc, mul_comm ((n : ℚ) + 2) 2, mul_assoc]

/-- Exact `ℕ` enumeration for `(213 : 132)` when `3 ≤ n`:
`|S_n^{(2)}(213 : 132)| = (n + 2) * 2 ^ (n - 3)`. -/
theorem card_posRot2ChainFinset_perm213_perm132 {n : ℕ} (hn : 3 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm132).card =
      (n + 2) * 2 ^ (n - 3) := by
  have h := two_mul_card_posRot2ChainFinset_perm213_perm132 (by omega : 2 ≤ n)
  rw [show n - 2 = (n - 3) + 1 by omega, pow_succ', ← mul_assoc, mul_comm (n + 2) 2,
    mul_assoc] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h

/-- Cleared-denominator `ℕ` form for `(231 : 312)` (`2 ≤ n`). -/
theorem two_mul_card_posRot2ChainFinset_perm231_perm312 {n : ℕ} (hn : 2 ≤ n) :
    2 * (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm312).card =
      (n + 2) * 2 ^ (n - 2) := by
  rw [← PatternPerm.complement_perm213, ← PatternPerm.complement_perm132,
    card_posRot2ChainFinset_complement, two_mul_card_posRot2ChainFinset_perm213_perm132 hn]

/-- Exact `ℚ` enumeration for `(231 : 312)` (`2 ≤ n`). -/
theorem card_posRot2ChainFinset_perm231_perm312_rat {n : ℕ} (hn : 2 ≤ n) :
    ((posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm312).card : ℚ) =
      (n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
  rw [← PatternPerm.complement_perm213, ← PatternPerm.complement_perm132,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm213_perm132_rat hn]

/-- Exact `ℕ` enumeration for `(231 : 312)` (`3 ≤ n`). -/
theorem card_posRot2ChainFinset_perm231_perm312 {n : ℕ} (hn : 3 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm312).card =
      (n + 2) * 2 ^ (n - 3) := by
  rw [← PatternPerm.complement_perm213, ← PatternPerm.complement_perm132,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm213_perm132 hn]

/-- For `3 ≤ n`, `|S_n^{(2)}(213 : 132)|` (`(n + 2) * 2 ^ (n - 3)`) is strictly larger than, and
hence not equal to, `|S_n(213, 132)|` (`2 ^ (n - 1) = 4 * 2 ^ (n - 3)`). -/
theorem card_posRot2ChainFinset_perm213_perm132_ne_avoidsPair {n : ℕ} (hn : 3 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm132).card ≠
      (avoidsPairFinset n PatternPerm.perm213 PatternPerm.perm132).card := by
  rw [card_posRot2ChainFinset_perm213_perm132 hn,
    card_avoidsPairFinset_perm213_perm132 (by omega)]
  have hpow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add, mul_comm]; rfl
  have hpos : 0 < 2 ^ (n - 3) := Nat.pos_of_ne_zero (by positivity)
  rw [hpow]
  intro heq
  have : (n + 2) * 2 ^ (n - 3) > 4 * 2 ^ (n - 3) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  omega

end Prop213And132

/-! ### 5. Concrete `Fin 4` benchmark sanity check -/

section Benchmarks

/-- Concrete `Fin 4` benchmark verification confirming counts `6, 6, 12` for the non-matching
rotational 2-chains `(123 : 213)`, `(132 : 213)`, and `(213 : 132)`. -/
theorem benchmark_twoChainDistinct_fin4 :
    (posRot2ChainFinset 4 PatternPerm.perm123 PatternPerm.perm213).card = 6 ∧
      (posRot2ChainFinset 4 PatternPerm.perm132 PatternPerm.perm213).card = 6 ∧
      (posRot2ChainFinset 4 PatternPerm.perm213 PatternPerm.perm132).card = 12 :=
  ⟨by decide, by decide, by decide⟩

end Benchmarks

end Papers.arxiv_2607_20750

end
