module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhav Dhiman, Rohan Pandey,
   "Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz
   Maps", arXiv:2602.06066 (v2), https://arxiv.org/abs/2602.06066. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06066.Defs
public import PaperLib.ModelTheory.Buchi.Definability
public import TauCeti.Computability.AutomaticSequence.Cobham

import Mathlib.Tactic.NormNum

/-!
# Büchi Arithmetic, Cobham's Theorem, and Undefinability of Powers of Two

This module formalizes the preliminaries on base-`q` Büchi arithmetic `BA_q`, `b`-recognizability,
Cobham's theorem, and the undefinability of the set `P = {2 ^ k | k ∈ ℕ}` of powers of `2` in
base-`q` Büchi arithmetic for odd `q ≥ 3` (`arXiv:2602.06066v2`, Section 3).

## Main definitions

* `Papers.«arxiv-2602.06066».IsEventuallyPeriodicSet`: eventual periodicity of a subset
  `S : Set ℕ`.

## Main results

* `Papers.«arxiv-2602.06066».isAutomatic_of_isPRecognizable`: every unary `p`-recognizable set
  (`2 ≤ p`) has a `p`-automatic characteristic indicator.
* `Papers.«arxiv-2602.06066».cobham_isPRecognizable`,
  `Papers.«arxiv-2602.06066».cobham_buchiDefinable`, and
  `Papers.«arxiv-2602.06066».cobham_buchiBaseDefinable`: Theorem 1 (Cobham's theorem) for
  `p`-recognizable and Büchi-definable subsets of `ℕ`.
* `Papers.«arxiv-2602.06066».isPRecognizable_powersOfTwo_two`: `powersOfTwo` is `2`-recognizable.
* `Papers.«arxiv-2602.06066».not_isEventuallyPeriodicSet_powersOfBase` and
  `Papers.«arxiv-2602.06066».not_isEventuallyPeriodicSet_powersOfTwo`: the powers of any base
  `b ≥ 2` (and in particular `powersOfTwo`) are not eventually periodic.
* `Papers.«arxiv-2602.06066».mulIndep_two_of_odd`: `2` and any odd `q ≥ 3` are multiplicatively
  independent.
* `Papers.«arxiv-2602.06066».not_isPRecognizable_powersOfTwo_of_mulIndep`,
  `Papers.«arxiv-2602.06066».not_definable_buchi_powersOfTwo`, and
  `Papers.«arxiv-2602.06066».not_definable_buchiBase_powersOfTwo`: `powersOfTwo` is not
  `q`-recognizable and not definable in base-`q` Büchi arithmetic for odd `q ≥ 3` (Lemma 1).

## References

* J. R. Büchi, *Weak second-order arithmetic and finite automata*, Z. Math. Logik Grundlag. Math.
  6 (1960), 66–92.
* V. Bruyère, G. Hansel, C. Michaux, R. Villemaire, *Logic and p-recognizable sets of integers*,
  Bull. Belg. Math. Soc. Simon Stevin 1 (1994), 191–238.
* A. Cobham, *On the base-dependence of sets of numbers recognizable by finite automata*,
  Math. Systems Theory 3 (1969), 186–192.
* M. Dhiman, R. Pandey, *Non-Definability of Reachability in Büchi Arithmetic for a Family of
  Generalized Collatz Maps*, `arXiv:2602.06066v2`.
-/

public section

namespace Papers.arxiv_2602_06066

open FirstOrder FirstOrder.Language FirstOrder.Buchi

/-! ### Base-`p` Recognizability and Automaticity -/

private noncomputable def dfaoOfUnaryDFA {p : ℕ} {σ : Type*}
    (M : DFA (Fin 1 → Fin p) σ) : TauCeti.DFAO (Fin p) σ Bool where
  step q d := M.step q fun _ ↦ d
  start := M.start
  output q := @decide (q ∈ M.accept) (Classical.propDecidable _)

private theorem evalFrom_dfaoOfUnaryDFA {p : ℕ} {σ : Type*} (M : DFA (Fin 1 → Fin p) σ)
    (q : σ) (w : List (Fin p)) :
    (dfaoOfUnaryDFA M).evalFrom q w = M.evalFrom q (w.map fun d _ ↦ d) := by
  induction w generalizing q with
  | nil => simp
  | cons d w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, List.map_cons, DFA.evalFrom_cons]
    exact ih (M.step q fun _ ↦ d)

private theorem eval_dfaoOfUnaryDFA {p : ℕ} {σ : Type*} (M : DFA (Fin 1 → Fin p) σ)
    (w : List (Fin p)) :
    (dfaoOfUnaryDFA M).eval w = M.eval (w.map fun d _ ↦ d) := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, DFA.eval]
  exact evalFrom_dfaoOfUnaryDFA M M.start w

/-- If a unary set `S : Set ℕ` is `p`-recognizable (`2 ≤ p`), then its characteristic Boolean
indicator `fun n ↦ decide (n ∈ S)` is a `p`-automatic sequence. -/
theorem isAutomatic_of_isPRecognizable {p : ℕ} [NeZero p] (hp : 2 ≤ p) {S : Set ℕ}
    [DecidablePred (· ∈ S)] (hrec : Nat.IsPRecognizable p {v : Fin 1 → ℕ | v 0 ∈ S}) :
    TauCeti.IsAutomatic p fun n ↦ decide (n ∈ S) := by
  rw [Nat.isPRecognizable_iff, _root_.Language.isRegular_iff.{0, 0}] at hrec
  obtain ⟨σ, _, M, hM⟩ := hrec
  let M' : TauCeti.DFAO (Fin p) σ Bool := dfaoOfUnaryDFA M
  have haut : (fun n ↦ M'.output (M'.eval ((Nat.digits p n).map (Fin.ofNat p)))) =
      (fun n ↦ decide (n ∈ S)) := by
    funext n
    let w : List (Fin p) := Nat.digitsWord p n
    let w' : List (Fin 1 → Fin p) := w.map fun d _ ↦ d
    have heval : Nat.evalTupleWord p w' 0 = n := by
      rw [Nat.evalTupleWord_def]
      have hmap : w'.map (· 0) = w := by simp [w', Function.comp_def]
      rw [hmap, Nat.evalDigitsWord_digitsWord hp n]
    have hiff : M'.eval w ∈ M.accept ↔ n ∈ S := by
      rw [show M'.eval w = M.eval w' from eval_dfaoOfUnaryDFA M w, ← DFA.mem_accepts, hM,
        Nat.mem_buchiLanguage_iff]
      change Nat.evalTupleWord p w' 0 ∈ S ↔ n ∈ S
      rw [heval]
    rw [← Nat.digitsWord_def p n]
    change @decide (M'.eval w ∈ M.accept) (Classical.propDecidable _) = decide (n ∈ S)
    by_cases hn : n ∈ S
    · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hn), decide_eq_true hn]
    · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h ↦ hn (hiff.mp h)),
        decide_eq_false hn]
  rw [← haut]
  exact M'.isAutomatic

/-- Every unary set `S : Set ℕ` definable in base-`p` Büchi arithmetic (`2 ≤ p`) has a
`p`-automatic characteristic indicator. -/
theorem isAutomatic_of_buchiDefinable {p : ℕ} [NeZero p] (hp : 2 ≤ p) (A S : Set ℕ)
    [DecidablePred (· ∈ S)]
    (hdef : @Set.Definable₁ ℕ A Language.buchi (buchiStructureNat p) S) :
    TauCeti.IsAutomatic p fun n ↦ decide (n ∈ S) :=
  isAutomatic_of_isPRecognizable hp ((definable₁_buchi_iff_isPRecognizable A hp S).mp hdef)

/-! ### Eventual Periodicity and Cobham's Theorem -/

/-- A subset `S : Set ℕ` is eventually periodic if there exist a threshold `N : ℕ` and a positive
period `p > 0` such that `t + p ∈ S ↔ t ∈ S` for all `t ≥ N`. -/
def IsEventuallyPeriodicSet (S : Set ℕ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ t : ℕ, N ≤ t → (t + p ∈ S ↔ t ∈ S)

/-- Definitional unfolding of `IsEventuallyPeriodicSet`. -/
theorem isEventuallyPeriodicSet_def (S : Set ℕ) :
    IsEventuallyPeriodicSet S =
      (∃ N p : ℕ, 0 < p ∧ ∀ t : ℕ, N ≤ t → (t + p ∈ S ↔ t ∈ S)) := by
  rfl

/-- Characterization of `IsEventuallyPeriodicSet`. -/
theorem isEventuallyPeriodicSet_iff (S : Set ℕ) :
    IsEventuallyPeriodicSet S ↔
      ∃ N p : ℕ, 0 < p ∧ ∀ t : ℕ, N ≤ t → (t + p ∈ S ↔ t ∈ S) := by
  rfl

/-- **Cobham's theorem** for recognizable sets: if `a, b ≥ 2` are multiplicatively independent and
`S : Set ℕ` is both `a`-recognizable and `b`-recognizable, then `S` is eventually periodic. -/
theorem cobham_isPRecognizable {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → a ^ m ≠ b ^ n) {S : Set ℕ}
    (hSa : Nat.IsPRecognizable a {v : Fin 1 → ℕ | v 0 ∈ S})
    (hSb : Nat.IsPRecognizable b {v : Fin 1 → ℕ | v 0 ∈ S}) :
    IsEventuallyPeriodicSet S := by
  classical
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hak := isAutomatic_of_isPRecognizable ha hSa
  have hbl := isAutomatic_of_isPRecognizable hb hSb
  obtain ⟨N, p, hp, hper⟩ := hak.exists_periodic_tail ha hb hind hbl
  refine (isEventuallyPeriodicSet_iff S).mpr ⟨N, p, hp, fun t ht ↦ ?_⟩
  exact decide_eq_decide.mp (hper t ht)

/-- **Cobham's theorem** for Büchi arithmetic `(0, S, +, V_p)`: if `a, b ≥ 2` are multiplicatively
independent and `S : Set ℕ` is definable in both `buchiStructureNat a` and `buchiStructureNat b`,
then `S` is eventually periodic. -/
theorem cobham_buchiDefinable {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → a ^ m ≠ b ^ n) {A₁ A₂ S : Set ℕ}
    (hSa : @Set.Definable₁ ℕ A₁ Language.buchi (buchiStructureNat a) S)
    (hSb : @Set.Definable₁ ℕ A₂ Language.buchi (buchiStructureNat b) S) :
    IsEventuallyPeriodicSet S :=
  cobham_isPRecognizable ha hb hind ((definable₁_buchi_iff_isPRecognizable A₁ ha S).mp hSa)
    ((definable₁_buchi_iff_isPRecognizable A₂ hb S).mp hSb)

/-- **Cobham's theorem** for the minimal Büchi signature `⟨+, V_p⟩`: if `a, b ≥ 2` are
multiplicatively independent and `S : Set ℕ` is definable in both `buchiBaseStructureNat a` and
`buchiBaseStructureNat b`, then `S` is eventually periodic. -/
theorem cobham_buchiBaseDefinable {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → a ^ m ≠ b ^ n) {A₁ A₂ S : Set ℕ}
    (hSa : @Set.Definable₁ ℕ A₁ buchiBaseLanguage (buchiBaseStructureNat a) S)
    (hSb : @Set.Definable₁ ℕ A₂ buchiBaseLanguage (buchiBaseStructureNat b) S) :
    IsEventuallyPeriodicSet S := by
  have hSa' : @Set.Definable₁ ℕ A₁ Language.buchi (buchiStructureNat a) S := by
    let _ := buchiBaseStructureNat a
    let _ := buchiStructureNat a
    have _ := isExpansionOn_buchiBaseToBuchi a
    exact Set.Definable.map_expansion (L := buchiBaseLanguage) (L' := Language.buchi) hSa
      buchiBaseToBuchi
  have hSb' : @Set.Definable₁ ℕ A₂ Language.buchi (buchiStructureNat b) S := by
    let _ := buchiBaseStructureNat b
    let _ := buchiStructureNat b
    have _ := isExpansionOn_buchiBaseToBuchi b
    exact Set.Definable.map_expansion (L := buchiBaseLanguage) (L' := Language.buchi) hSb
      buchiBaseToBuchi
  exact cobham_buchiDefinable ha hb hind hSa' hSb'

/-! ### Powers of Two and Multiplicative Independence -/

/-- Zero does not belong to `powersOfTwo`. -/
theorem zero_not_mem_powersOfTwo : 0 ∉ powersOfTwo := by
  rw [mem_powersOfTwo_iff]
  rintro ⟨k, hk⟩
  exact (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ k).ne' hk.symm

/-- The set `powersOfTwoVec` of powers of `2` is `2`-recognizable. -/
theorem isPRecognizable_powersOfTwo_two : Nat.IsPRecognizable 2 powersOfTwoVec := by
  have hset : powersOfTwoVec = {v : Fin 1 → ℕ | ∃ k : ℕ, v 0 = 2 ^ k} := by
    ext v
    simp only [mem_powersOfTwoVec_iff, mem_powersOfTwo_iff, Set.mem_ofPred_eq]
  rw [hset]
  exact isPRecognizable_powers_set (by decide)

/-- The set `powersOfTwo` is definable in `buchiStructureNat 2` over any parameter set `A`. -/
theorem definable_buchi_powersOfTwo_two (A : Set ℕ) :
    @Set.Definable₁ ℕ A Language.buchi (buchiStructureNat 2) powersOfTwo := by
  rw [definable₁_buchi_iff_isPRecognizable A (by decide)]
  have hset : {v : Fin 1 → ℕ | v 0 ∈ powersOfTwo} = powersOfTwoVec := by
    ext v
    simp only [Set.mem_ofPred_eq, mem_powersOfTwoVec_iff]
  rw [hset]
  exact isPRecognizable_powersOfTwo_two

/-- For any base `b ≥ 2`, the set `{n : ℕ | ∃ k : ℕ, n = b ^ k}` of powers of `b` is not
eventually periodic. -/
theorem not_isEventuallyPeriodicSet_powersOfBase {b : ℕ} (hb : 2 ≤ b) :
    ¬ IsEventuallyPeriodicSet {n : ℕ | ∃ k : ℕ, n = b ^ k} := by
  rw [isEventuallyPeriodicSet_iff]
  rintro ⟨N, p, hp, h⟩
  have hb1 : 1 < b := by omega
  let k : ℕ := N + p + 1
  have hlt : k < b ^ k := Nat.lt_pow_self hb1
  have hN : N ≤ b ^ k := by omega
  have hp_lt : p < b ^ k := by omega
  obtain ⟨j, hj⟩ := (h (b ^ k) hN).mpr ⟨k, rfl⟩
  have hkj : k < j := (Nat.pow_lt_pow_iff_right hb1).mp (by omega)
  have hle : b ^ (k + 1) ≤ b ^ j := Nat.pow_le_pow_right (by omega) hkj
  have h2pow : 2 * b ^ k ≤ b ^ (k + 1) := by
    calc
      2 * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hb
      _ = b ^ (k + 1) := (pow_succ' b k).symm
  omega

/-- The set `powersOfTwo` is not eventually periodic. -/
theorem not_isEventuallyPeriodicSet_powersOfTwo : ¬ IsEventuallyPeriodicSet powersOfTwo := by
  rw [powersOfTwo_def]
  exact not_isEventuallyPeriodicSet_powersOfBase (by decide)

/-- The base `2` and any odd integer `q ≥ 3` are multiplicatively independent:
`2 ^ m ≠ q ^ n` for all `m, n > 0`. -/
theorem mulIndep_two_of_odd {q : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q) :
    ∀ m n : ℕ, 0 < m → 0 < n → 2 ^ m ≠ q ^ n := by
  intro m n _ hn heq
  have hq1 : 1 < q := by omega
  have hcop : Nat.Coprime 2 q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hle : Nat.gcd 2 q ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 q)
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left 2 q
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right 2 q
    obtain ⟨k, rfl⟩ := hq_odd
    rcases Nat.lt_or_eq_of_le hle with hlt | h2
    · rcases Nat.eq_zero_or_pos (Nat.gcd 2 (2 * k + 1)) with h0 | hpos
      · rw [h0] at ha; omega
      · omega
    · rw [h2] at hb; omega
  have h1 : Nat.Coprime (2 ^ m) (q ^ n) := Nat.Coprime.pow m n hcop
  rw [heq, Nat.coprime_self] at h1
  exact (Nat.one_lt_pow hn.ne' hq1).ne' h1

/-! ### Undefinability of Powers of Two in Odd Base-`q` Büchi Arithmetic -/

/-- For any base `b ≥ 2` multiplicatively independent of `2`, `powersOfTwoVec` is not
`b`-recognizable. -/
theorem not_isPRecognizable_powersOfTwo_of_mulIndep {b : ℕ} (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) :
    ¬ Nat.IsPRecognizable b powersOfTwoVec := by
  intro hrec
  have hset : powersOfTwoVec = {v : Fin 1 → ℕ | v 0 ∈ powersOfTwo} := by
    ext v
    exact mem_powersOfTwoVec_iff
  have h2 : Nat.IsPRecognizable 2 {v : Fin 1 → ℕ | v 0 ∈ powersOfTwo} := by
    rw [← hset]
    exact isPRecognizable_powersOfTwo_two
  rw [hset] at hrec
  exact not_isEventuallyPeriodicSet_powersOfTwo
    (cobham_isPRecognizable (by decide) hb hind h2 hrec)

/-- For any base `b ≥ 2` multiplicatively independent of `2` and any parameter set `A : Set ℕ`,
`powersOfTwo` is not definable in `buchiStructureNat b`. -/
theorem not_definable_buchi_powersOfTwo_of_mulIndep (A : Set ℕ) {b : ℕ} (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) :
    ¬ @Set.Definable₁ ℕ A Language.buchi (buchiStructureNat b) powersOfTwo := by
  rw [definable₁_buchi_iff_isPRecognizable A hb]
  have hset : {v : Fin 1 → ℕ | v 0 ∈ powersOfTwo} = powersOfTwoVec := by
    ext v
    exact mem_powersOfTwoVec_iff.symm
  rw [hset]
  exact not_isPRecognizable_powersOfTwo_of_mulIndep hb hind

/-- For any odd integer `q ≥ 3` and any parameter set `A : Set ℕ`, `powersOfTwo` is not
first-order definable in `buchiStructureNat q`. -/
theorem not_definable_buchi_powersOfTwo (A : Set ℕ) {q : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q) :
    ¬ @Set.Definable₁ ℕ A Language.buchi (buchiStructureNat q) powersOfTwo :=
  not_definable_buchi_powersOfTwo_of_mulIndep A (by omega) (mulIndep_two_of_odd hq hq_odd)

/-- For any base `b ≥ 2` multiplicatively independent of `2` and any parameter set `A : Set ℕ`,
`powersOfTwo` is not definable in the minimal Büchi structure `buchiBaseStructureNat b`. -/
theorem not_definable_buchiBase_powersOfTwo_of_mulIndep (A : Set ℕ) {b : ℕ} (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) :
    ¬ @Set.Definable₁ ℕ A buchiBaseLanguage (buchiBaseStructureNat b) powersOfTwo := by
  intro hdef
  let _ := buchiBaseStructureNat b
  let _ := buchiStructureNat b
  have _ := isExpansionOn_buchiBaseToBuchi b
  exact not_definable_buchi_powersOfTwo_of_mulIndep A hb hind
    (Set.Definable.map_expansion (L := buchiBaseLanguage) (L' := Language.buchi) hdef
      buchiBaseToBuchi)

/-- For any odd integer `q ≥ 3` and any parameter set `A : Set ℕ`, `powersOfTwo` is not
first-order definable in `buchiBaseStructureNat q` (`BA_q`). -/
theorem not_definable_buchiBase_powersOfTwo (A : Set ℕ) {q : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q) :
    ¬ @Set.Definable₁ ℕ A buchiBaseLanguage (buchiBaseStructureNat q) powersOfTwo :=
  not_definable_buchiBase_powersOfTwo_of_mulIndep A (by omega) (mulIndep_two_of_odd hq hq_odd)

/-! ### Concrete Witnesses -/

/-- Positive witness: `{n : ℕ | Even n}` is eventually periodic with threshold `0` and period `2`.
-/
theorem isEventuallyPeriodicSet_even : IsEventuallyPeriodicSet {n : ℕ | Even n} := by
  refine (isEventuallyPeriodicSet_iff _).mpr ⟨0, 2, by decide, fun t _ ↦ ?_⟩
  simp [Nat.even_add]

/-- Negative witness: `powersOfTwo` is not definable without parameters in `BA_3`. -/
theorem not_definable_buchiBase_powersOfTwo_three :
    ¬ @Set.Definable₁ ℕ ∅ buchiBaseLanguage (buchiBaseStructureNat 3) powersOfTwo :=
  not_definable_buchiBase_powersOfTwo ∅ (by decide) (by decide)

end Papers.arxiv_2602_06066
