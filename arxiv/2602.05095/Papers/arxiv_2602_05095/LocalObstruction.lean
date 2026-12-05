module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Chris Cummins, Ben Eltschig,
   Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather,
   Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex
   Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang, "Dead ends
   in square-free digit walks", arXiv:2602.05095 (v2), https://arxiv.org/abs/2602.05095. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Obstructions and Chinese Remainder Residue Counting

Formalizes the Chinese Remainder Theorem residue-class product counting lemma, base-$b$ and
decimal digit sets, local modular obstruction sets $B_{p,b}(S) \subseteq \mathbb{Z}/p^2\mathbb{Z}$,
local obstruction counts $\nu_{p,b}(S)$ and $\nu_p(S)$, and the explicit prime-by-prime formulas
for $p \ge 7$, $p = 3$, $p = 2$, and $p = 5$ from Evan Chen et al., *Dead ends in square-free digit
walks* (`arXiv:2602.05095v2`, `main.tex`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `crtResidueFinset`, `mem_crtResidueFinset`, `card_crtResidueFinset`, `card_crtResidueFinset_fin`:
  residue classes modulo $\prod_{i \in I} M_i$ reducing into prescribed sets
  $A_i \subseteq \mathbb{Z}/M_i\mathbb{Z}$ and the pairwise-coprime product cardinality formula.
- `baseDigits`, `decimalDigits`, `badResidueZMod`, `mem_badResidueZMod`,
  `natCast_mem_badResidueZMod`, `localObstructionCount`, `decimalObstructionCount`,
  `localObstructionCount_eq_card_badResidueZMod`, `card_compl_badResidueZMod`,
  `isUnit_natCast_zmod_sq_of_prime_of_not_dvd`, `localObstructionCount_le_one_add_card`:
  digit sets, bad residue sets, and local obstruction counts with general prime bounds.
- `localObstructionCount_of_not_dvd_of_le_sq`, `decimalObstructionCount_of_seven_le`,
  `badResidueZMod_three_ten`, `decimalObstructionCount_three`,
  `not_four_dvd_ten_mul_add_of_odd`, `four_dvd_ten_mul_add_iff_of_mod_four_eq_zero`,
  `four_dvd_ten_mul_add_iff_of_mod_four_eq_two`, `badResidueZMod_two_ten`,
  `decimalObstructionCount_two`, `decimalObstructionCount_two_eq`,
  `twentyFive_dvd_ten_mul_iff`, `card_filter_zmod_twentyFive_ten_mul_eq_zero`,
  `twentyFive_dvd_ten_mul_add_five_iff`,
  `card_filter_zmod_twentyFive_ten_mul_add_five_eq_zero`,
  `not_twentyFive_dvd_ten_mul_add_of_not_five_dvd`, `badResidueZMod_five_ten`,
  `decimalObstructionCount_five`, `decimalObstructionCount_five_eq`:
  explicit local obstruction formulas for $p \ge 7$, $p = 3$, $p = 2$, and $p = 5$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.05095v2`):
- **Section 1**: `baseDigits`, `decimalDigits`,
  `localObstructionCount`, `decimalObstructionCount`.
- **Section 2, Lemma 2.1**: `crtResidueFinset`, `card_crtResidueFinset`,
  `card_crtResidueFinset_fin`.
- **Section 2.2**: `badResidueZMod`, `localObstructionCount_le_one_add_card`.
- **Section 2.4 & Section 4.1**: explicit formulas for $\nu_p(S)$ and
  $\nu_{p,b}(S)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_05095

open Finset

/-! ### Chinese Remainder Theorem Residue-Set Counting -/


private def ringEquivOfEq {m n : ℕ} (h : m = n) : ZMod m ≃+* ZMod n :=
  h ▸ RingEquiv.refl (ZMod m)

/-- The finite set of residue classes `x : ZMod (∏ i ∈ I, M i)` whose canonical reduction modulo
`M i` lies in `A i` for every `i ∈ I`. -/
def crtResidueFinset {ι : Type*} (I : Finset ι) (M : ι → ℕ) [∀ i, NeZero (M i)]
    (A : ∀ i, Finset (ZMod (M i))) : Finset (ZMod (∏ i ∈ I, M i)) :=
  let _ : NeZero (∏ i ∈ I, M i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (M i)⟩
  Finset.univ.filter fun x ↦ ∀ i (hi : i ∈ I),
    ZMod.castHom (Finset.dvd_prod_of_mem M hi) (ZMod (M i)) x ∈ A i

theorem crtResidueFinset_def {ι : Type*} (I : Finset ι) (M : ι → ℕ) [∀ i, NeZero (M i)]
    (A : ∀ i, Finset (ZMod (M i))) :
    crtResidueFinset I M A =
      (let _ : NeZero (∏ i ∈ I, M i) :=
        ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (M i)⟩
      Finset.univ.filter fun x ↦ ∀ i (hi : i ∈ I),
        ZMod.castHom (Finset.dvd_prod_of_mem M hi) (ZMod (M i)) x ∈ A i) := rfl

@[simp, grind =]
theorem mem_crtResidueFinset {ι : Type*} {I : Finset ι} {M : ι → ℕ} [∀ i, NeZero (M i)]
    {A : ∀ i, Finset (ZMod (M i))} {x : ZMod (∏ i ∈ I, M i)} :
    x ∈ crtResidueFinset I M A ↔
      ∀ i (hi : i ∈ I), ZMod.castHom (Finset.dvd_prod_of_mem M hi) (ZMod (M i)) x ∈ A i := by
  let _ : NeZero (∏ i ∈ I, M i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (M i)⟩
  simp only [crtResidueFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For pairwise coprime nonzero moduli `M i` indexed by `i ∈ I`, the number of residue classes
modulo `∏ i ∈ I, M i` reducing into `A i` for every `i ∈ I` equals `∏ i ∈ I, (A i).card`. -/
theorem card_crtResidueFinset {ι : Type*} {I : Finset ι} {M : ι → ℕ} [∀ i, NeZero (M i)]
    (hM : (I : Set ι).Pairwise fun i j ↦ (M i).Coprime (M j)) (A : ∀ i, Finset (ZMod (M i))) :
    (crtResidueFinset I M A).card = ∏ i ∈ I, (A i).card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    let _ : NeZero (∏ i ∈ (∅ : Finset ι), M i) := ⟨by simp⟩
    have huniv : crtResidueFinset (∅ : Finset ι) M A = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x ↦
        mem_crtResidueFinset.mpr fun i hi ↦ absurd hi (Finset.notMem_empty i)
    rw [huniv, Finset.card_univ, ZMod.card, Finset.prod_empty, Finset.prod_empty]
  | insert a s ha ih =>
    have hs_pair : (s : Set ι).Pairwise fun i j ↦ (M i).Coprime (M j) :=
      hM.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hcop : (M a).Coprime (∏ i ∈ s, M i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hM (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (by rintro rfl; exact ha hi)
    let e : ZMod (∏ i ∈ insert a s, M i) ≃+* ZMod (M a) × ZMod (∏ i ∈ s, M i) :=
      (ringEquivOfEq (Finset.prod_insert ha)).trans (ZMod.chineseRemainder hcop)
    have hfst : ∀ x : ZMod (∏ i ∈ insert a s, M i),
        (e x).1 =
          ZMod.castHom (Finset.dvd_prod_of_mem M (Finset.mem_insert_self a s)) (ZMod (M a)) x := by
      have hhom : (RingHom.fst (ZMod (M a)) (ZMod (∏ i ∈ s, M i))).comp e.toRingHom =
          ZMod.castHom (Finset.dvd_prod_of_mem M (Finset.mem_insert_self a s)) (ZMod (M a)) :=
        RingHom.ext_zmod _ _
      exact fun x ↦ DFunLike.congr_fun hhom x
    have hsnd : ∀ (i : ι) (hi : i ∈ s) (x : ZMod (∏ j ∈ insert a s, M j)),
        ZMod.castHom (Finset.dvd_prod_of_mem M hi) (ZMod (M i)) (e x).2 =
          ZMod.castHom (Finset.dvd_prod_of_mem M (Finset.mem_insert_of_mem hi))
            (ZMod (M i)) x := by
      intro i hi
      have hhom :
          (ZMod.castHom (Finset.dvd_prod_of_mem M hi) (ZMod (M i))).comp
              ((RingHom.snd (ZMod (M a)) (ZMod (∏ j ∈ s, M j))).comp e.toRingHom) =
            ZMod.castHom (Finset.dvd_prod_of_mem M (Finset.mem_insert_of_mem hi)) (ZMod (M i)) :=
        RingHom.ext_zmod _ _
      exact fun x ↦ DFunLike.congr_fun hhom x
    have hmap : Finset.map e.toEquiv.toEmbedding (crtResidueFinset (insert a s) M A) =
        A a ×ˢ crtResidueFinset s M A := by
      ext ⟨y, z⟩
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product,
        mem_crtResidueFinset]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hy : (e x).1 = y := congrArg Prod.fst hxy
        have hz : (e x).2 = z := congrArg Prod.snd hxy
        refine ⟨hy ▸ (hfst x).symm ▸ hx a (Finset.mem_insert_self a s), fun i hi ↦ ?_⟩
        rw [← hz, hsnd i hi x]
        exact hx i (Finset.mem_insert_of_mem hi)
      · rintro ⟨hy, hz⟩
        refine ⟨e.symm (y, z), fun i hi ↦ ?_, e.apply_symm_apply (y, z)⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · have h1 := hfst (e.symm (y, z))
          rw [e.apply_symm_apply] at h1
          exact h1 ▸ hy
        · have h2 := hsnd i his (e.symm (y, z))
          rw [e.apply_symm_apply] at h2
          exact h2 ▸ hz i his
    calc (crtResidueFinset (insert a s) M A).card
        = (Finset.map e.toEquiv.toEmbedding (crtResidueFinset (insert a s) M A)).card :=
          (Finset.card_map _).symm
      _ = (A a ×ˢ crtResidueFinset s M A).card := congrArg Finset.card hmap
      _ = (A a).card * (crtResidueFinset s M A).card := Finset.card_product _ _
      _ = (A a).card * ∏ i ∈ s, (A i).card := by rw [ih hs_pair]
      _ = ∏ i ∈ insert a s, (A i).card := by rw [Finset.prod_insert ha]

/-- Specialization of `card_crtResidueFinset` to `Fin k`-indexed pairwise coprime moduli
`M 0, ..., M (k - 1)`. -/
theorem card_crtResidueFinset_fin {k : ℕ} (M : Fin k → ℕ) [∀ i, NeZero (M i)]
    (hM : Pairwise fun i j ↦ (M i).Coprime (M j)) (A : ∀ i, Finset (ZMod (M i))) :
    (crtResidueFinset Finset.univ M A).card = ∏ i : Fin k, (A i).card :=
  card_crtResidueFinset (fun _ _ _ _ hij ↦ hM hij) A


/-! ### Digit Sets, Bad Residue Sets, and Local Obstruction Counts -/


section DigitsAndObstructions

/-- The finite set `{0, 1, ..., b - 1}` of base-`b` digits. -/
def baseDigits (b : ℕ) : Finset ℕ :=
  Finset.range b

theorem baseDigits_def (b : ℕ) : baseDigits b = Finset.range b := rfl

@[simp, grind =]
theorem mem_baseDigits {b d : ℕ} : d ∈ baseDigits b ↔ d < b :=
  Finset.mem_range

@[simp, grind =]
theorem card_baseDigits (b : ℕ) : (baseDigits b).card = b :=
  Finset.card_range b

@[simp]
theorem baseDigits_zero : baseDigits 0 = ∅ :=
  Finset.range_zero

theorem zero_mem_baseDigits {b : ℕ} (hb : 0 < b) : 0 ∈ baseDigits b :=
  mem_baseDigits.mpr hb

/-- The finite set `{0, 1, ..., 9}` of decimal digits. -/
abbrev decimalDigits : Finset ℕ :=
  baseDigits 10

/-- The finite set $B_{p,b}(S) \subseteq \mathbb{Z}/p^2\mathbb{Z}$ of bad residue classes `x`
modulo `p ^ 2` satisfying `p ^ 2 ∣ x.val` or `p ^ 2 ∣ b * x.val + d` for some `d ∈ S`. -/
def badResidueZMod (p b : ℕ) [NeZero (p ^ 2)] (S : Finset ℕ) : Finset (ZMod (p ^ 2)) :=
  Finset.univ.filter fun x : ZMod (p ^ 2) ↦
    p ^ 2 ∣ x.val ∨ ∃ d ∈ S, p ^ 2 ∣ b * x.val + d

theorem badResidueZMod_def (p b : ℕ) [NeZero (p ^ 2)] (S : Finset ℕ) :
    badResidueZMod p b S =
      Finset.univ.filter fun x : ZMod (p ^ 2) ↦
        p ^ 2 ∣ x.val ∨ ∃ d ∈ S, p ^ 2 ∣ b * x.val + d := rfl

@[simp, grind =]
theorem mem_badResidueZMod {p b : ℕ} [NeZero (p ^ 2)] {S : Finset ℕ} {x : ZMod (p ^ 2)} :
    x ∈ badResidueZMod p b S ↔
      x = 0 ∨ ∃ d ∈ S, (b : ZMod (p ^ 2)) * x + (d : ZMod (p ^ 2)) = 0 := by
  simp only [badResidueZMod, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx0 : p ^ 2 ∣ x.val ↔ x = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  have hxd : ∀ d : ℕ, p ^ 2 ∣ b * x.val + d ↔
      (b : ZMod (p ^ 2)) * x + (d : ZMod (p ^ 2)) = 0 := by
    intro d
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [hx0, hxd]

/-- For any natural number `n`, its residue class `(n : ZMod (p ^ 2))` belongs to
`badResidueZMod p b S` if and only if `p ^ 2 ∣ n` or `p ^ 2 ∣ b * n + d` for some `d ∈ S`. -/
theorem natCast_mem_badResidueZMod {p b : ℕ} [NeZero (p ^ 2)] {S : Finset ℕ} (n : ℕ) :
    (n : ZMod (p ^ 2)) ∈ badResidueZMod p b S ↔
      p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d := by
  rw [mem_badResidueZMod, ZMod.natCast_eq_zero_iff]
  refine or_congr Iff.rfl (exists_congr fun d ↦ and_congr_right fun _ ↦ ?_)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

theorem zero_mem_badResidueZMod (p b : ℕ) [NeZero (p ^ 2)] (S : Finset ℕ) :
    (0 : ZMod (p ^ 2)) ∈ badResidueZMod p b S :=
  mem_badResidueZMod.mpr (Or.inl rfl)

@[simp]
theorem badResidueZMod_empty (p b : ℕ) [NeZero (p ^ 2)] :
    badResidueZMod p b ∅ = {0} := by
  ext x
  simp

@[gcongr]
theorem badResidueZMod_mono {p b : ℕ} [NeZero (p ^ 2)] {S T : Finset ℕ} (hST : S ⊆ T) :
    badResidueZMod p b S ⊆ badResidueZMod p b T := by
  intro x hx
  rw [mem_badResidueZMod] at hx ⊢
  exact hx.imp id fun ⟨d, hdS, hxd⟩ ↦ ⟨d, hST hdS, hxd⟩

/-- The local obstruction count $\nu_{p,b}(S)$: the number of integers `0 ≤ n < p ^ 2` such that
`p ^ 2 ∣ n` or `p ^ 2 ∣ b * n + d` for some `d ∈ S`. -/
def localObstructionCount (p b : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.range (p ^ 2)).filter fun n ↦ p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d).card

theorem localObstructionCount_def (p b : ℕ) (S : Finset ℕ) :
    localObstructionCount p b S =
      ((Finset.range (p ^ 2)).filter fun n ↦ p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d).card := rfl

@[simp]
theorem localObstructionCount_zero_left (b : ℕ) (S : Finset ℕ) :
    localObstructionCount 0 b S = 0 := by
  simp [localObstructionCount]

/-- When `p ^ 2 ≠ 0`, `localObstructionCount p b S` equals the cardinality of
`badResidueZMod p b S`. -/
theorem localObstructionCount_eq_card_badResidueZMod (p b : ℕ) [NeZero (p ^ 2)] (S : Finset ℕ) :
    localObstructionCount p b S = (badResidueZMod p b S).card := by
  rw [localObstructionCount_def]
  refine Finset.card_bij (fun n _ ↦ (n : ZMod (p ^ 2))) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact (natCast_mem_badResidueZMod n).mpr hn.2
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hn₁.1, ZMod.val_natCast_of_lt hn₂.1] at hv
  · intro x hx
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
      ZMod.natCast_zmod_val x⟩
    exact (natCast_mem_badResidueZMod x.val).mp ((ZMod.natCast_zmod_val x).symm ▸ hx)

/-- The complement of `badResidueZMod p b S` in `ZMod (p ^ 2)` has cardinality
`p ^ 2 - localObstructionCount p b S`. -/
theorem card_compl_badResidueZMod (p b : ℕ) [NeZero (p ^ 2)] (S : Finset ℕ) :
    (badResidueZMod p b S)ᶜ.card = p ^ 2 - localObstructionCount p b S := by
  rw [Finset.card_compl, ZMod.card, localObstructionCount_eq_card_badResidueZMod]

/-- For `0 < p`, at least the residue class `0` is obstructed, so
`1 ≤ localObstructionCount p b S`. -/
theorem one_le_localObstructionCount {p : ℕ} (hp : 0 < p) (b : ℕ) (S : Finset ℕ) :
    1 ≤ localObstructionCount p b S := by
  rw [localObstructionCount_def, Finset.one_le_card]
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pow_pos hp 2), Or.inl (dvd_zero _)⟩⟩

theorem localObstructionCount_pos {p : ℕ} (hp : 0 < p) (b : ℕ) (S : Finset ℕ) :
    0 < localObstructionCount p b S :=
  one_le_localObstructionCount hp b S

/-- For every `p`, `b`, and `S`, `localObstructionCount p b S ≤ p ^ 2`. -/
theorem localObstructionCount_le_sq (p b : ℕ) (S : Finset ℕ) :
    localObstructionCount p b S ≤ p ^ 2 :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

@[simp]
theorem localObstructionCount_empty {p : ℕ} (hp : 0 < p) (b : ℕ) :
    localObstructionCount p b ∅ = 1 := by
  let _ : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
  rw [localObstructionCount_eq_card_badResidueZMod, badResidueZMod_empty, Finset.card_singleton]

@[gcongr]
theorem localObstructionCount_mono {p b : ℕ} {S T : Finset ℕ} (hST : S ⊆ T) :
    localObstructionCount p b S ≤ localObstructionCount p b T := by
  rw [localObstructionCount_def, localObstructionCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.imp id fun ⟨d, hdS, hnd⟩ ↦ ⟨d, hST hdS, hnd⟩⟩

/-- Base-`10` local obstruction count $\nu_p(S) = \nu_{p,10}(S)$. -/
abbrev decimalObstructionCount (p : ℕ) (S : Finset ℕ) : ℕ :=
  localObstructionCount p 10 S

/-- If `p` is prime and `¬ p ∣ b`, then `(b : ZMod (p ^ 2))` is a unit in `ZMod (p ^ 2)`. -/
theorem isUnit_natCast_zmod_sq_of_prime_of_not_dvd {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    IsUnit (b : ZMod (p ^ 2)) :=
  (ZMod.unitOfCoprime b ((hp.coprime_iff_not_dvd.mpr hpb).pow_left 2).symm).isUnit

/-- When `(b : ZMod (p ^ 2))` is a unit `hu`, `badResidueZMod p b S` consists precisely of `0`
together with the residue classes `-(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹` for `d ∈ S`. -/
theorem badResidueZMod_eq_insert_image_of_isUnit {p b : ℕ} [NeZero (p ^ 2)]
    (hu : IsUnit (b : ZMod (p ^ 2))) (S : Finset ℕ) :
    badResidueZMod p b S =
      insert (0 : ZMod (p ^ 2)) (S.image fun d : ℕ ↦ -(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹) := by
  ext x
  simp only [mem_badResidueZMod, Finset.mem_insert, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨d, hdS, hbx⟩
    refine ⟨d, hdS, ?_⟩
    have hmul : (hu.unit : ZMod (p ^ 2)) * x = -(d : ZMod (p ^ 2)) := by
      rw [IsUnit.unit_spec]
      exact eq_neg_of_add_eq_zero_left hbx
    calc -(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹
        = ((hu.unit : ZMod (p ^ 2)) * x) * ↑hu.unit⁻¹ := by rw [hmul]
      _ = x * ((hu.unit : ZMod (p ^ 2)) * ↑hu.unit⁻¹) := by ring
      _ = x := by simp
  · rintro ⟨d, hdS, rfl⟩
    refine ⟨d, hdS, ?_⟩
    calc (b : ZMod (p ^ 2)) * (-(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹) + (d : ZMod (p ^ 2))
        = -(d : ZMod (p ^ 2)) * ((hu.unit : ZMod (p ^ 2)) * ↑hu.unit⁻¹) + (d : ZMod (p ^ 2)) := by
          rw [IsUnit.unit_spec]; ring
      _ = 0 := by simp

/-- If `p` is prime and `¬ p ∣ b`, then `localObstructionCount p b S ≤ 1 + S.card`. -/
theorem localObstructionCount_le_one_add_card {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b)
    (S : Finset ℕ) :
    localObstructionCount p b S ≤ 1 + S.card := by
  let _ : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hu := isUnit_natCast_zmod_sq_of_prime_of_not_dvd hp hpb
  rw [localObstructionCount_eq_card_badResidueZMod, badResidueZMod_eq_insert_image_of_isUnit hu]
  calc (insert (0 : ZMod (p ^ 2)) (S.image fun d : ℕ ↦ -(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹)).card
      ≤ (S.image fun d : ℕ ↦ -(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = 1 + S.card := Nat.add_comm _ _

end DigitsAndObstructions

/-! ### Explicit Formulas for Local Obstruction Counts -/

section ExplicitObstructionFormulas

/-- For any prime `p` with `¬ p ∣ b` and `b ≤ p ^ 2`, and any subset `S ⊆ baseDigits b`, the base
`b` is invertible modulo `p ^ 2` and `localObstructionCount p b S = 1 + S.card - [0 ∈ S]`. -/
theorem localObstructionCount_of_not_dvd_of_le_sq {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hb : b ≤ p ^ 2) {S : Finset ℕ} (hS : S ⊆ baseDigits b) :
    IsUnit (b : ZMod (p ^ 2)) ∧
      localObstructionCount p b S = 1 + S.card - if 0 ∈ S then 1 else 0 := by
  let _ : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hu := isUnit_natCast_zmod_sq_of_prime_of_not_dvd hp hpb
  refine ⟨hu, ?_⟩
  let f : ℕ → ZMod (p ^ 2) := fun d ↦ -(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹
  rw [localObstructionCount_eq_card_badResidueZMod, badResidueZMod_eq_insert_image_of_isUnit hu]
  have hinj : Set.InjOn f S := by
    intro d₁ hd₁ d₂ hd₂ hfd
    have hmul : f d₁ * (hu.unit : ZMod (p ^ 2)) = f d₂ * (hu.unit : ZMod (p ^ 2)) :=
      congrArg (· * (hu.unit : ZMod (p ^ 2))) hfd
    have hneg : -(d₁ : ZMod (p ^ 2)) = -(d₂ : ZMod (p ^ 2)) := by
      simpa [f, mul_assoc] using hmul
    have hcast : (d₁ : ZMod (p ^ 2)) = (d₂ : ZMod (p ^ 2)) := neg_inj.mp hneg
    have hlt₁ : d₁ < p ^ 2 := (mem_baseDigits.mp (hS hd₁)).trans_le hb
    have hlt₂ : d₂ < p ^ 2 := (mem_baseDigits.mp (hS hd₂)).trans_le hb
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
  have hzero_mem : (0 : ZMod (p ^ 2)) ∈ S.image f ↔ 0 ∈ S := by
    simp only [Finset.mem_image, f]
    constructor
    · rintro ⟨d, hdS, hd0⟩
      have hmul : (-(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹) * (hu.unit : ZMod (p ^ 2)) = 0 := by
        rw [hd0, zero_mul]
      have hneg : -(d : ZMod (p ^ 2)) = 0 := by simpa [mul_assoc] using hmul
      have hcast : (d : ZMod (p ^ 2)) = 0 := neg_eq_zero.mp hneg
      have hlt : d < p ^ 2 := (mem_baseDigits.mp (hS hdS)).trans_le hb
      have hval : d = 0 := by
        simpa [ZMod.val_natCast_of_lt hlt] using congrArg ZMod.val hcast
      exact hval ▸ hdS
    · intro h0S
      exact ⟨0, h0S, by simp⟩
  by_cases h0 : 0 ∈ S
  · simp only [h0, ↓reduceIte]
    rw [Finset.insert_eq_of_mem (hzero_mem.mpr h0), Finset.card_image_of_injOn hinj]
    omega
  · simp only [h0, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (mt hzero_mem.mp h0), Finset.card_image_of_injOn hinj]
    omega

/-- For any prime `p ≥ 7` and any decimal digit subset `S ⊆ decimalDigits`, `10` is invertible
modulo `p ^ 2` and `decimalObstructionCount p S = 1 + S.card - [0 ∈ S]`. -/
theorem decimalObstructionCount_of_seven_le {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {S : Finset ℕ} (hS : S ⊆ decimalDigits) :
    IsUnit (10 : ZMod (p ^ 2)) ∧
      decimalObstructionCount p S = 1 + S.card - if 0 ∈ S then 1 else 0 := by
  have hp10 : ¬ p ∣ 10 := by
    intro hdvd
    have hle : p ≤ 10 := Nat.le_of_dvd (by omega) hdvd
    interval_cases p <;> revert hp hdvd <;> decide
  have hsq : 10 ≤ p ^ 2 := by nlinarith
  exact localObstructionCount_of_not_dvd_of_le_sq hp hp10 hsq hS

/-- At `p = 3` and `b = 10`, since `10 ≡ 1 (mod 9)`, `badResidueZMod 3 10 S` equals
`{0} ∪ {-d mod 9 : d ∈ S}`. -/
theorem badResidueZMod_three_ten (S : Finset ℕ) :
    badResidueZMod 3 10 S = insert (0 : ZMod 9) (S.image fun d : ℕ ↦ -(d : ZMod 9)) := by
  ext x
  have h10 : ((10 : ℕ) : ZMod 9) = 1 := by decide
  simp only [mem_badResidueZMod, Finset.mem_insert, Finset.mem_image]
  refine or_congr Iff.rfl (exists_congr fun d ↦ and_congr_right fun _ ↦ ?_)
  change ((10 : ℕ) : ZMod 9) * x + (d : ZMod 9) = 0 ↔ -(d : ZMod 9) = x
  rw [h10, one_mul]
  exact ⟨fun h ↦ (eq_neg_of_add_eq_zero_left h).symm, fun h ↦ by rw [← h, neg_add_cancel]⟩

/-- For every finite set `S : Finset ℕ`, the base-`10` local obstruction count at `p = 3` equals
`({0} ∪ {-d mod 9 : d ∈ S}).card` in `ZMod 9`. -/
theorem decimalObstructionCount_three (S : Finset ℕ) :
    decimalObstructionCount 3 S =
      (insert (0 : ZMod 9) (S.image fun d : ℕ ↦ -(d : ZMod 9))).card := by
  rw [decimalObstructionCount, localObstructionCount_eq_card_badResidueZMod,
    badResidueZMod_three_ten]

/-- If `d` is odd, then `4` never divides `10 * n + d`. -/
theorem not_four_dvd_ten_mul_add_of_odd {d : ℕ} (hd : Odd d) (n : ℕ) :
    ¬ (4 ∣ 10 * n + d) := by
  rcases hd with ⟨k, rfl⟩
  omega

/-- If `d % 4 = 0`, then `4 ∣ 10 * n + d` if and only if `n % 4 = 0` or `n % 4 = 2`. -/
theorem four_dvd_ten_mul_add_iff_of_mod_four_eq_zero {d : ℕ} (hd : d % 4 = 0) (n : ℕ) :
    4 ∣ 10 * n + d ↔ n % 4 = 0 ∨ n % 4 = 2 := by
  omega

/-- If `d % 4 = 2`, then `4 ∣ 10 * n + d` if and only if `n % 4 = 1` or `n % 4 = 3`. -/
theorem four_dvd_ten_mul_add_iff_of_mod_four_eq_two {d : ℕ} (hd : d % 4 = 2) (n : ℕ) :
    4 ∣ 10 * n + d ↔ n % 4 = 1 ∨ n % 4 = 3 := by
  omega

/-- Explicit union decomposition of `badResidueZMod 2 10 S` in `ZMod 4`: the class `{0}` together
with `{0, 2}` when `S` contains a multiple of `4` and `{1, 3}` when `S` contains an integer
congruent to `2` modulo `4`. -/
theorem badResidueZMod_two_ten (S : Finset ℕ) :
    badResidueZMod 2 10 S =
      ({0} : Finset (ZMod 4)) ∪
        (if ∃ d ∈ S, d % 4 = 0 then ({0, 2} : Finset (ZMod 4)) else ∅) ∪
        (if ∃ d ∈ S, d % 4 = 2 then ({1, 3} : Finset (ZMod 4)) else ∅) := by
  have h02_all :
      ∀ y : ZMod 4, y ∈ ({0, 2} : Finset (ZMod 4)) ↔ y.val % 4 = 0 ∨ y.val % 4 = 2 := by
    decide
  have h13_all :
      ∀ y : ZMod 4, y ∈ ({1, 3} : Finset (ZMod 4)) ↔ y.val % 4 = 1 ∨ y.val % 4 = 3 := by
    decide
  ext x
  rw [badResidueZMod_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
  have hdvd4 : (4 : ℕ) ∣ x.val ↔ x = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  have h02 := h02_all x
  have h13 := h13_all x
  constructor
  · rintro (hx0 | ⟨d, hdS, hdvd⟩)
    · exact Or.inl (Or.inl (hdvd4.mp hx0))
    · have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
      rcases hmod with hd0 | hd1 | hd2 | hd3
      · refine Or.inl (Or.inr ?_)
        have hex : ∃ d ∈ S, d % 4 = 0 := ⟨d, hdS, hd0⟩
        simp only [hex, ↓reduceIte]
        exact h02.mpr ((four_dvd_ten_mul_add_iff_of_mod_four_eq_zero hd0 x.val).mp hdvd)
      · exact absurd hdvd (not_four_dvd_ten_mul_add_of_odd ⟨d / 2, by omega⟩ x.val)
      · refine Or.inr ?_
        have hex : ∃ d ∈ S, d % 4 = 2 := ⟨d, hdS, hd2⟩
        simp only [hex, ↓reduceIte]
        exact h13.mpr ((four_dvd_ten_mul_add_iff_of_mod_four_eq_two hd2 x.val).mp hdvd)
      · exact absurd hdvd (not_four_dvd_ten_mul_add_of_odd ⟨d / 2, by omega⟩ x.val)
  · rintro ((rfl | hA) | hB)
    · exact Or.inl (hdvd4.mpr rfl)
    · split_ifs at hA with hex
      · rcases hex with ⟨d, hdS, hd0⟩
        exact Or.inr ⟨d, hdS,
          (four_dvd_ten_mul_add_iff_of_mod_four_eq_zero hd0 x.val).mpr (h02.mp hA)⟩
      · simp at hA
    · split_ifs at hB with hex
      · rcases hex with ⟨d, hdS, hd2⟩
        exact Or.inr ⟨d, hdS,
          (four_dvd_ten_mul_add_iff_of_mod_four_eq_two hd2 x.val).mpr (h13.mp hB)⟩
      · simp at hB

/-- Union-cardinality formula for the base-`10` local obstruction count at `p = 2`. -/
theorem decimalObstructionCount_two (S : Finset ℕ) :
    decimalObstructionCount 2 S =
      (({0} : Finset (ZMod 4)) ∪
        (if ∃ d ∈ S, d % 4 = 0 then ({0, 2} : Finset (ZMod 4)) else ∅) ∪
        (if ∃ d ∈ S, d % 4 = 2 then ({1, 3} : Finset (ZMod 4)) else ∅)).card := by
  rw [decimalObstructionCount, localObstructionCount_eq_card_badResidueZMod,
    badResidueZMod_two_ten]

/-- Explicit closed-form evaluation of `decimalObstructionCount 2 S`. -/
theorem decimalObstructionCount_two_eq (S : Finset ℕ) :
    decimalObstructionCount 2 S =
      (if ∃ d ∈ S, d % 4 = 0 then 2 else 1) + (if ∃ d ∈ S, d % 4 = 2 then 2 else 0) := by
  rw [decimalObstructionCount_two]
  by_cases h0 : ∃ d ∈ S, d % 4 = 0 <;> by_cases h2 : ∃ d ∈ S, d % 4 = 2 <;>
    simp only [h0, h2, ↓reduceIte] <;> decide

/-- `25 ∣ 10 * n` holds if and only if `5 ∣ n`. -/
theorem twentyFive_dvd_ten_mul_iff (n : ℕ) : 25 ∣ 10 * n ↔ 5 ∣ n := by
  omega

/-- Exactly `5` residue classes `x : ZMod 25` satisfy `10 * x = 0` in `ZMod 25`. -/
theorem card_filter_zmod_twentyFive_ten_mul_eq_zero :
    (Finset.univ.filter fun x : ZMod 25 ↦ (10 : ZMod 25) * x = 0).card = 5 := by
  decide

/-- `25 ∣ 10 * n + 5` holds if and only if `n % 5 = 2`. -/
theorem twentyFive_dvd_ten_mul_add_five_iff (n : ℕ) : 25 ∣ 10 * n + 5 ↔ n % 5 = 2 := by
  omega

/-- Exactly `5` residue classes `x : ZMod 25` satisfy `10 * x + 5 = 0` in `ZMod 25`. -/
theorem card_filter_zmod_twentyFive_ten_mul_add_five_eq_zero :
    (Finset.univ.filter fun x : ZMod 25 ↦ (10 : ZMod 25) * x + 5 = 0).card = 5 := by
  decide

/-- If `¬ 5 ∣ d`, then `25` never divides `10 * n + d`. -/
theorem not_twentyFive_dvd_ten_mul_add_of_not_five_dvd {d : ℕ} (hd : ¬ 5 ∣ d) (n : ℕ) :
    ¬ (25 ∣ 10 * n + d) := by
  omega

/-- Explicit union decomposition of `badResidueZMod 5 10 S` in `ZMod 25` for any subset
`S ⊆ decimalDigits`: `{0}` together with the `5` multiples of `5` when `0 ∈ S` and the `5` classes
`x.val % 5 = 2` when `5 ∈ S`. -/
theorem badResidueZMod_five_ten {S : Finset ℕ} (hS : S ⊆ decimalDigits) :
    badResidueZMod 5 10 S =
      ({0} : Finset (ZMod 25)) ∪
        (if 0 ∈ S then Finset.univ.filter fun x : ZMod 25 ↦ 5 ∣ x.val else ∅) ∪
        (if 5 ∈ S then Finset.univ.filter fun x : ZMod 25 ↦ x.val % 5 = 2 else ∅) := by
  ext x
  rw [badResidueZMod_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
  have hdvd25 : (25 : ℕ) ∣ x.val ↔ x = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  constructor
  · rintro (hx0 | ⟨d, hdS, hdvd⟩)
    · exact Or.inl (Or.inl (hdvd25.mp hx0))
    · have hdlt : d < 10 := mem_baseDigits.mp (hS hdS)
      by_cases h5d : 5 ∣ d
      · have hd05 : d = 0 ∨ d = 5 := by omega
        rcases hd05 with rfl | rfl
        · refine Or.inl (Or.inr ?_)
          simp only [hdS, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (twentyFive_dvd_ten_mul_iff x.val).mp (by simpa using hdvd)
        · refine Or.inr ?_
          simp only [hdS, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (twentyFive_dvd_ten_mul_add_five_iff x.val).mp hdvd
      · exact absurd hdvd (not_twentyFive_dvd_ten_mul_add_of_not_five_dvd h5d x.val)
  · rintro ((rfl | hA) | hB)
    · exact Or.inl (hdvd25.mpr rfl)
    · split_ifs at hA with h0S
      · rw [Finset.mem_filter] at hA
        exact Or.inr ⟨0, h0S, by simpa using (twentyFive_dvd_ten_mul_iff x.val).mpr hA.2⟩
      · simp at hA
    · split_ifs at hB with h5S
      · rw [Finset.mem_filter] at hB
        exact Or.inr ⟨5, h5S, (twentyFive_dvd_ten_mul_add_five_iff x.val).mpr hB.2⟩
      · simp at hB

/-- Union-cardinality formula for the base-`10` local obstruction count at `p = 5` for
`S ⊆ decimalDigits`. -/
theorem decimalObstructionCount_five {S : Finset ℕ} (hS : S ⊆ decimalDigits) :
    decimalObstructionCount 5 S =
      (({0} : Finset (ZMod 25)) ∪
        (if 0 ∈ S then Finset.univ.filter fun x : ZMod 25 ↦ 5 ∣ x.val else ∅) ∪
        (if 5 ∈ S then Finset.univ.filter fun x : ZMod 25 ↦ x.val % 5 = 2 else ∅)).card := by
  rw [decimalObstructionCount, localObstructionCount_eq_card_badResidueZMod,
    badResidueZMod_five_ten hS]

/-- Explicit closed-form evaluation of `decimalObstructionCount 5 S` for `S ⊆ decimalDigits`. -/
theorem decimalObstructionCount_five_eq {S : Finset ℕ} (hS : S ⊆ decimalDigits) :
    decimalObstructionCount 5 S = (if 0 ∈ S then 5 else 1) + (if 5 ∈ S then 5 else 0) := by
  rw [decimalObstructionCount_five hS]
  by_cases h0 : 0 ∈ S <;> by_cases h5 : 5 ∈ S <;>
    simp only [h0, h5, ↓reduceIte] <;> decide

end ExplicitObstructionFormulas

end Papers.arxiv_2602_05095
