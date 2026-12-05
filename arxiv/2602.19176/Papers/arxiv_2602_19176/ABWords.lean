module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2602_19176.ClassDefs

/-!
# `(AB)`-Words, Cyclic Sign Sequences, Minimal Periods, and Conjugacy Power Maps

Binary `±1` exponent sequences indexed by `ZMod N`, cyclic shifts `δ^k`, sequence reversal, block
repetition via `ZMod.castHom`, minimal period divisibility on `ZMod N`, the `(AB)`-word and
`(BA)`-word maps into `PSL(2, ℤ)` together with their transformation laws under `φ_w` and `φ_Amb`,
and the power operation on `ConjClasses PSL(2, ℤ)` for `arXiv:2602.19176v1` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_19176.signSeqs`, `Papers.arxiv_2602_19176.card_signSeqs`: the set `X_N`
  of `±1`-valued sequences on `ZMod N` and its cardinality `2 ^ N` (`1 ≤ N`).
* `Papers.arxiv_2602_19176.deltaShift`, `Papers.arxiv_2602_19176.revSeq`,
  `Papers.arxiv_2602_19176.repeatSeq`: cyclic shift `δ^k`, index reversal, and `k`-fold block
  repetition on `ZMod N → ℤ`.
* `Papers.arxiv_2602_19176.IsPeriodicSeq`, `Papers.arxiv_2602_19176.minPeriod`,
  `Papers.arxiv_2602_19176.minPeriod_dvd_iff`: periodicity and minimal divisor period on
  `ZMod N → ℤ`.
* `Papers.arxiv_2602_19176.abWord`, `Papers.arxiv_2602_19176.baWord`,
  `Papers.arxiv_2602_19176.phiW_abWord`, `Papers.arxiv_2602_19176.phiAmb_abWord`,
  `Papers.arxiv_2602_19176.abWord_pow`, `Papers.arxiv_2602_19176.isConj_abWord_deltaShift`:
  `(AB)`-words and `(BA)`-words in `PSL(2, ℤ)` and their symmetry and cyclic-conjugacy identities.
* `Papers.arxiv_2602_19176.conjPow`: the well-defined `k`-th power map `[γ] ↦ [γ ^ k]` on
  `ConjClasses PSL(2, ℤ)`.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`):
  - `(AB)`-words `AB^{α_1} ⋯ AB^{α_t}` and cyclic shifts (Section 1.1 lines 158–165, Section 2
    lines 311–316, 461–478).
  - Action of `φ_w` on `(AB)`-words (Section 2, lines 415–423).
  - Action of `φ_Amb` on `(AB)`-words (Section 3, lines 920–924).
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups

/-! ### Binary `±1` sequences on `ZMod N`, cyclic shifts, reversal, and repetition -/

/-- The set `X_N = {±1}^N` of `±1`-valued exponent sequences indexed by `ZMod N`. -/
def signSeqs (N : ℕ) : Set (ZMod N → ℤ) :=
  {α | ∀ i : ZMod N, α i = 1 ∨ α i = -1}

/-- Membership in `signSeqs N`. -/
@[simp, grind =]
theorem mem_signSeqs_iff {N : ℕ} {α : ZMod N → ℤ} :
    α ∈ signSeqs N ↔ ∀ i : ZMod N, α i = 1 ∨ α i = -1 := by rfl

/-- Pointwise negation preserves `signSeqs N`. -/
theorem neg_mem_signSeqs {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    -α ∈ signSeqs N := fun i ↦ by
  rcases hα i with h | h <;> simp [h]

/-- Negation invariance of `signSeqs N`. -/
theorem neg_mem_signSeqs_iff {N : ℕ} {α : ZMod N → ℤ} :
    -α ∈ signSeqs N ↔ α ∈ signSeqs N :=
  ⟨fun h ↦ neg_neg α ▸ neg_mem_signSeqs h, neg_mem_signSeqs⟩

/-- Every entry of `α ∈ signSeqs N` is nonzero. -/
theorem apply_ne_zero_of_mem_signSeqs {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N)
    (i : ZMod N) : α i ≠ 0 := by
  rcases hα i with h | h <;> omega

/-- Equivalence `(ZMod N → Bool) ≃ signSeqs N` sending `true ↦ 1` and `false ↦ -1`. -/
def boolToSignSeqEquiv (N : ℕ) : (ZMod N → Bool) ≃ signSeqs N where
  toFun b := ⟨fun i ↦ if b i then 1 else -1, fun i ↦ by cases b i <;> simp⟩
  invFun α i := decide (α.1 i = 1)
  left_inv b := by
    ext i
    cases h : b i <;> simp [h]
  right_inv α := by
    ext i
    rcases α.2 i with h | h <;> simp [h]

/-- For `1 ≤ N`, `signSeqs N` is finite of cardinality `2 ^ N`. -/
theorem card_signSeqs {N : ℕ} (hN : 1 ≤ N) : Nat.card (signSeqs N) = 2 ^ N := by
  have : NeZero N := ⟨by omega⟩
  rw [← Nat.card_congr (boolToSignSeqEquiv N)]
  simp

/-- Cyclic shift `δ^k` on `ZMod N → ℤ`, defined by `(δ^k α)(i) = α(i - k)`. -/
def deltaShift {N : ℕ} (k : ℤ) (α : ZMod N → ℤ) : ZMod N → ℤ :=
  fun i ↦ α (i - k)

/-- Explicit definition of `deltaShift`. -/
theorem deltaShift_def {N : ℕ} (k : ℤ) (α : ZMod N → ℤ) :
    deltaShift k α = fun i ↦ α (i - k) := by rfl

/-- Evaluation of `deltaShift`. -/
@[simp, grind =]
theorem deltaShift_apply {N : ℕ} (k : ℤ) (α : ZMod N → ℤ) (i : ZMod N) :
    deltaShift k α i = α (i - k) := by rfl

/-- Shifting by `0` is the identity. -/
@[simp, grind =]
theorem deltaShift_zero {N : ℕ} (α : ZMod N → ℤ) : deltaShift 0 α = α := by
  ext i; simp

/-- Composition law `δ^(k₁ + k₂) = δ^k₁ ∘ δ^k₂`. -/
theorem deltaShift_add {N : ℕ} (k₁ k₂ : ℤ) (α : ZMod N → ℤ) :
    deltaShift (k₁ + k₂) α = deltaShift k₁ (deltaShift k₂ α) := by
  ext i
  simp [sub_sub]

/-- Shifting by a multiple of `N` is the identity on `ZMod N → ℤ`. -/
@[simp]
theorem deltaShift_natCast_self {N : ℕ} (α : ZMod N → ℤ) :
    deltaShift (N : ℤ) α = α := by
  ext i
  simp

/-- `deltaShift k` preserves `signSeqs N`. -/
@[grind =]
theorem mem_signSeqs_deltaShift_iff {N : ℕ} (k : ℤ) {α : ZMod N → ℤ} :
    deltaShift k α ∈ signSeqs N ↔ α ∈ signSeqs N := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (i - k)⟩
  simpa using h (i + k)

/-- `deltaShift` commutes with pointwise negation. -/
theorem deltaShift_neg {N : ℕ} (k : ℤ) (α : ZMod N → ℤ) :
    deltaShift k (-α) = -deltaShift k α := by
  ext i; rfl

/-- Sequence reversal `(revSeq α)(i) = α(-1 - i)` corresponding to reversing `N` consecutive
blocks `(0, 1, …, N - 1) ↦ (N - 1, …, 1, 0)`. -/
def revSeq {N : ℕ} (α : ZMod N → ℤ) : ZMod N → ℤ :=
  fun i ↦ α (-1 - i)

/-- Explicit definition of `revSeq`. -/
theorem revSeq_def {N : ℕ} (α : ZMod N → ℤ) :
    revSeq α = fun i ↦ α (-1 - i) := by rfl

/-- Evaluation of `revSeq`. -/
@[simp, grind =]
theorem revSeq_apply {N : ℕ} (α : ZMod N → ℤ) (i : ZMod N) :
    revSeq α i = α (-1 - i) := by rfl

/-- `revSeq` is an involution. -/
@[simp, grind =]
theorem revSeq_revSeq {N : ℕ} (α : ZMod N → ℤ) : revSeq (revSeq α) = α := by
  ext i
  simp only [revSeq_apply]
  congr 1
  ring

/-- `revSeq` preserves `signSeqs N`. -/
@[grind =]
theorem mem_signSeqs_revSeq_iff {N : ℕ} {α : ZMod N → ℤ} :
    revSeq α ∈ signSeqs N ↔ α ∈ signSeqs N := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (-1 - i)⟩
  have hi := h (-1 - i)
  rwa [revSeq_apply, show -1 - (-1 - i) = i by ring] at hi

/-- Dihedral commutation relation `revSeq (δ^k α) = δ^(-k) (revSeq α)`. -/
theorem revSeq_deltaShift {N : ℕ} (k : ℤ) (α : ZMod N → ℤ) :
    revSeq (deltaShift k α) = deltaShift (-k) (revSeq α) := by
  ext i
  simp only [revSeq_apply, deltaShift_apply, Int.cast_neg]
  congr 1
  ring

/-- `k`-fold block repetition `ZMod (k * N) → ℤ` of `α : ZMod N → ℤ` along the canonical
projection `ZMod (k * N) →+* ZMod N`. -/
def repeatSeq (k N : ℕ) (α : ZMod N → ℤ) : ZMod (k * N) → ℤ :=
  fun i ↦ α (ZMod.castHom (dvd_mul_left N k) (ZMod N) i)

/-- Explicit definition of `repeatSeq`. -/
theorem repeatSeq_def (k N : ℕ) (α : ZMod N → ℤ) :
    repeatSeq k N α = fun i ↦ α (ZMod.castHom (dvd_mul_left N k) (ZMod N) i) := by rfl

/-- Evaluation of `repeatSeq` on a natural-number cast `(j : ZMod (k * N))`. -/
@[simp, grind =]
theorem repeatSeq_natCast (k N j : ℕ) (α : ZMod N → ℤ) :
    repeatSeq k N α (j : ZMod (k * N)) = α (j : ZMod N) := by
  simp [repeatSeq_def]

/-- `repeatSeq` commutes with `deltaShift`. -/
theorem deltaShift_repeatSeq (k N : ℕ) (r : ℤ) (α : ZMod N → ℤ) :
    deltaShift r (repeatSeq k N α) = repeatSeq k N (deltaShift r α) := by
  ext i
  simp [repeatSeq_def]

/-- `repeatSeq` commutes with `revSeq`. -/
theorem revSeq_repeatSeq (k N : ℕ) (α : ZMod N → ℤ) :
    revSeq (repeatSeq k N α) = repeatSeq k N (revSeq α) := by
  ext i
  simp [repeatSeq_def]

/-- `repeatSeq` maps `signSeqs N` into `signSeqs (k * N)`. -/
theorem repeatSeq_mem_signSeqs {k N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    repeatSeq k N α ∈ signSeqs (k * N) :=
  fun i ↦ hα (ZMod.castHom (dvd_mul_left N k) (ZMod N) i)

/-! ### Periodicity and minimal divisor period on `ZMod N` -/

/-- A sequence `α : ZMod N → ℤ` has period `d : ℕ` if `α(i + d) = α(i)` for all `i : ZMod N`. -/
def IsPeriodicSeq {N : ℕ} (d : ℕ) (α : ZMod N → ℤ) : Prop :=
  ∀ i : ZMod N, α (i + d) = α i

/-- Characterization of `IsPeriodicSeq`. -/
@[grind =]
theorem isPeriodicSeq_iff {N : ℕ} {d : ℕ} {α : ZMod N → ℤ} :
    IsPeriodicSeq d α ↔ ∀ i : ZMod N, α (i + d) = α i := by rfl

/-- Every sequence on `ZMod N` is `N`-periodic. -/
theorem isPeriodicSeq_self {N : ℕ} (α : ZMod N → ℤ) : IsPeriodicSeq N α := fun i ↦ by
  simp

/-- Integer-multiple shift invariance under `IsPeriodicSeq d α`. -/
theorem IsPeriodicSeq.add_int_mul {N d : ℕ} {α : ZMod N → ℤ} (h : IsPeriodicSeq d α)
    (b : ℤ) (i : ZMod N) : α (i + b * (d : ZMod N)) = α i := by
  have hnat : ∀ n : ℕ, ∀ j : ZMod N, α (j + n * (d : ZMod N)) = α j := fun n ↦ by
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [Nat.cast_succ, right_distrib, one_mul, ← add_assoc, h, ih]
  cases b with
  | ofNat n => simpa using hnat n i
  | negSucc n =>
    have key := hnat (n + 1) (i + Int.negSucc n * (d : ZMod N))
    have hcancel : i + Int.negSucc n * (d : ZMod N) + ↑(n + 1) * (d : ZMod N) = i := by
      have hz : (Int.negSucc n : ZMod N) + (↑(n + 1) : ZMod N) = 0 := by
        rw [← Int.cast_natCast, ← Int.cast_add]
        have : Int.negSucc n + ↑(n + 1) = 0 := by omega
        rw [this, Int.cast_zero]
      calc i + Int.negSucc n * (d : ZMod N) + ↑(n + 1) * (d : ZMod N)
          = i + ((Int.negSucc n : ZMod N) + ↑(n + 1)) * (d : ZMod N) := by ring
        _ = i := by rw [hz, zero_mul, add_zero]
    rw [hcancel] at key
    exact key.symm

/-- `repeatSeq k N α` is `N`-periodic. -/
theorem isPeriodicSeq_repeatSeq (k N : ℕ) (α : ZMod N → ℤ) :
    IsPeriodicSeq N (repeatSeq k N α) := fun i ↦ by
  simp [repeatSeq_def]

/-- Minimal positive divisor `d ∣ N` for which `α : ZMod N → ℤ` is `d`-periodic. -/
noncomputable def minPeriod {N : ℕ} (α : ZMod N → ℤ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ d ∣ N ∧ IsPeriodicSeq d α}

/-- Explicit definition of `minPeriod`. -/
theorem minPeriod_def {N : ℕ} (α : ZMod N → ℤ) :
    minPeriod α = sInf {d : ℕ | 1 ≤ d ∧ d ∣ N ∧ IsPeriodicSeq d α} := by rfl

private lemma mem_periodSet_self {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) :
    N ∈ {d : ℕ | 1 ≤ d ∧ d ∣ N ∧ IsPeriodicSeq d α} :=
  ⟨hN, dvd_refl N, isPeriodicSeq_self α⟩

/-- Basic properties of `minPeriod α` for `1 ≤ N`: positivity, divisibility into `N`, and
periodicity. -/
theorem minPeriod_spec {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) :
    1 ≤ minPeriod α ∧ minPeriod α ∣ N ∧ IsPeriodicSeq (minPeriod α) α :=
  Nat.sInf_mem ⟨N, mem_periodSet_self hN α⟩

/-- `1 ≤ minPeriod α` when `1 ≤ N`. -/
theorem minPeriod_pos {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) : 1 ≤ minPeriod α :=
  (minPeriod_spec hN α).1

/-- `minPeriod α ∣ N` when `1 ≤ N`. -/
theorem minPeriod_dvd_len {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) : minPeriod α ∣ N :=
  (minPeriod_spec hN α).2.1

/-- `α` is `minPeriod α`-periodic when `1 ≤ N`. -/
theorem isPeriodicSeq_minPeriod {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) :
    IsPeriodicSeq (minPeriod α) α :=
  (minPeriod_spec hN α).2.2

/-- Bézout period characterization: for `1 ≤ N` and any positive divisor `m ∣ N`, `α` is
`m`-periodic if and only if `minPeriod α ∣ m`. -/
theorem minPeriod_dvd_iff {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hmdvd : m ∣ N)
    {α : ZMod N → ℤ} :
    minPeriod α ∣ m ↔ IsPeriodicSeq m α := by
  refine ⟨fun hdvd i ↦ ?_, fun hper ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := hdvd
    have hp := (isPeriodicSeq_minPeriod hN α).add_int_mul q i
    simpa [mul_comm] using hp
  · set d := minPeriod α
    have hd_pos : 1 ≤ d := minPeriod_pos hN α
    have hd_dvd : d ∣ N := minPeriod_dvd_len hN α
    have hd_per : IsPeriodicSeq d α := isPeriodicSeq_minPeriod hN α
    set g := Nat.gcd d m
    have hg_pos : 1 ≤ g :=
      Nat.pos_of_ne_zero (by intro hg0; have := Nat.gcd_eq_zero_iff.mp hg0; omega)
    have hg_dvd : g ∣ N := Nat.dvd_trans (Nat.gcd_dvd_left d m) hd_dvd
    have hg_per : IsPeriodicSeq g α := fun i ↦ by
      have hbez : (g : ZMod N) = Nat.gcdA d m * (d : ZMod N) + Nat.gcdB d m * (m : ZMod N) := by
        have hz : (g : ℤ) = d * d.gcdA m + m * d.gcdB m := Nat.gcd_eq_gcd_ab d m
        have hcast := congr_arg (Int.cast : ℤ → ZMod N) hz
        simpa [mul_comm] using hcast
      rw [hbez, ← add_assoc, hper.add_int_mul, hd_per.add_int_mul]
    have hd_le_g : d ≤ g := Nat.sInf_le ⟨hg_pos, hg_dvd, hg_per⟩
    have hg_le_d : g ≤ d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d m)
    have hgd : g = d := le_antisymm hg_le_d hd_le_g
    exact hgd ▸ Nat.gcd_dvd_right d m

/-- `minPeriod` is invariant under cyclic shifts `δ^k`. -/
@[simp]
theorem minPeriod_deltaShift {N : ℕ} (k : ℤ) (α : ZMod N → ℤ) :
    minPeriod (deltaShift k α) = minPeriod α := by
  have heq : ∀ d : ℕ, IsPeriodicSeq d (deltaShift k α) ↔ IsPeriodicSeq d α := fun d ↦ by
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h (i + k)
      simpa [deltaShift_apply,
        show i + (k : ZMod N) + (d : ZMod N) - k = i + d by ring] using hi
    · have hi := h (i - k)
      simpa [deltaShift_apply,
        show i - (k : ZMod N) + (d : ZMod N) = i + d - k by ring] using hi
  simp only [minPeriod_def, heq]

/-- `minPeriod` is invariant under `revSeq`. -/
@[simp]
theorem minPeriod_revSeq {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) :
    minPeriod (revSeq α) = minPeriod α := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [minPeriod_dvd_iff hN (minPeriod_pos hN α) (minPeriod_dvd_len hN α)]
    intro i
    have h := (isPeriodicSeq_minPeriod hN α).add_int_mul (-1) (-1 - i)
    simpa [revSeq_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  · conv_lhs => rw [← revSeq_revSeq α]
    rw [minPeriod_dvd_iff hN (minPeriod_pos hN (revSeq α)) (minPeriod_dvd_len hN (revSeq α))]
    intro i
    have h := (isPeriodicSeq_minPeriod hN (revSeq α)).add_int_mul (-1) (-1 - i)
    simpa [revSeq_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h

/-! ### `(AB)`-words, `(BA)`-words, symmetry actions, and `ConjClasses` powers -/

/-- The `(AB)`-word `AB^{α(0)} AB^{α(1)} ⋯ AB^{α(N-1)}` in `PSL(2, ℤ)`. -/
def abWord (N : ℕ) (α : ZMod N → ℤ) : PSL(2, ℤ) :=
  (List.ofFn fun j : Fin N ↦ modA * modB ^ α (j.val : ZMod N)).prod

/-- Explicit definition of `abWord`. -/
theorem abWord_def (N : ℕ) (α : ZMod N → ℤ) :
    abWord N α = (List.ofFn fun j : Fin N ↦ modA * modB ^ α (j.val : ZMod N)).prod := by rfl

/-- The `(BA)`-word `B^{α(0)}A B^{α(1)}A ⋯ B^{α(N-1)}A` in `PSL(2, ℤ)`. -/
def baWord (N : ℕ) (α : ZMod N → ℤ) : PSL(2, ℤ) :=
  (List.ofFn fun j : Fin N ↦ modB ^ α (j.val : ZMod N) * modA).prod

/-- Explicit definition of `baWord`. -/
theorem baWord_def (N : ℕ) (α : ZMod N → ℤ) :
    baWord N α = (List.ofFn fun j : Fin N ↦ modB ^ α (j.val : ZMod N) * modA).prod := by rfl

/-- `abWord 0 α = 1`. -/
@[simp, grind =]
theorem abWord_zero (α : ZMod 0 → ℤ) : abWord 0 α = 1 := by simp [abWord_def]

/-- Conjugating `baWord N β` by `modA` yields `abWord N β`. -/
theorem modA_mul_baWord_mul_modA (N : ℕ) (β : ZMod N → ℤ) :
    modA * baWord N β * modA = abWord N β := by
  have hlist : ∀ L : List ℤ,
      modA * (L.map fun e ↦ modB ^ e * modA).prod * modA =
        (L.map fun e ↦ modA * modB ^ e).prod := fun L ↦ by
    induction L with
    | nil => simp
    | cons e tl ih =>
      simp only [List.map_cons, List.prod_cons]
      calc modA * (modB ^ e * modA * (tl.map fun x ↦ modB ^ x * modA).prod) * modA
          = (modA * modB ^ e) * (modA * (tl.map fun x ↦ modB ^ x * modA).prod * modA) := by
              simp [mul_assoc]
        _ = (modA * modB ^ e) * (tl.map fun x ↦ modA * modB ^ x).prod := by rw [ih]
  have hba : (List.ofFn fun j : Fin N ↦ modB ^ β (j.val : ZMod N) * modA) =
      (List.ofFn fun j : Fin N ↦ β (j.val : ZMod N)).map (fun e ↦ modB ^ e * modA) := by
    rw [List.map_ofFn]; rfl
  have hab : (List.ofFn fun j : Fin N ↦ modA * modB ^ β (j.val : ZMod N)) =
      (List.ofFn fun j : Fin N ↦ β (j.val : ZMod N)).map (fun e ↦ modA * modB ^ e) := by
    rw [List.map_ofFn]; rfl
  rw [baWord_def, abWord_def, hba, hab]
  exact hlist _

/-- Action of `phiW` on `abWord N α`: `φ_w(abWord N α) = baWord N (-α)`. -/
theorem phiW_abWord (N : ℕ) (α : ZMod N → ℤ) :
    phiW (abWord N α) = baWord N (-α) := by
  rw [abWord_def, baWord_def, map_list_prod, List.map_ofFn]
  congr 1
  ext j
  simp [Function.comp_def, phiW_modA_mul_zpow_modB]

/-- Action of `conjPhiW` on `[abWord N α]`: `conjPhiW [abWord N α] = [abWord N (-α)]`. -/
@[grind =]
theorem conjPhiW_mk_abWord (N : ℕ) (α : ZMod N → ℤ) :
    conjPhiW (ConjClasses.mk (abWord N α)) = ConjClasses.mk (abWord N (-α)) := by
  rw [conjPhiW_mk, phiW_abWord, ConjClasses.mk_eq_mk_iff_isConj]
  refine isConj_iff.mpr ⟨modA, ?_⟩
  rw [modA_inv, modA_mul_baWord_mul_modA]

private lemma prod_reverse_of_antiHom {G : Type*} [Group G] (φ : G → G)
    (h1 : φ 1 = 1) (hmul : ∀ x y, φ (x * y) = φ y * φ x) (L : List G) :
    φ L.prod = (L.reverse.map φ).prod := by
  induction L with
  | nil => simpa using h1
  | cons a tl ih => simp [hmul, ih]

/-- Action of `phiAmb` on `abWord N α`: `φ_Amb(abWord N α) = abWord N (revSeq α)`. -/
@[simp, grind =]
theorem phiAmb_abWord (N : ℕ) (α : ZMod N → ℤ) :
    phiAmb (abWord N α) = abWord N (revSeq α) := by
  cases N with
  | zero => simp
  | succ n =>
    rw [abWord_def, prod_reverse_of_antiHom phiAmb phiAmb_one phiAmb_mul, abWord_def]
    congr 1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_ofFn] at hi₂
    simp only [List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn,
      phiAmb_modA_mul_zpow_modB, revSeq_apply]
    congr 3
    have hnat : (n + 1 - 1 - i) + 1 + i = n + 1 := by omega
    have hcast := congr_arg (Nat.cast : ℕ → ZMod (n + 1)) hnat
    have hz : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := ZMod.natCast_self (n + 1)
    rw [hz, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
    linear_combination hcast

/-- Action of `conjPhiAmb` on `[abWord N α]`: `conjPhiAmb [abWord N α] = [abWord N (revSeq α)]`. -/
@[grind =]
theorem conjPhiAmb_mk_abWord (N : ℕ) (α : ZMod N → ℤ) :
    conjPhiAmb (ConjClasses.mk (abWord N α)) = ConjClasses.mk (abWord N (revSeq α)) := by
  rw [conjPhiAmb_mk, phiAmb_abWord]

/-- Power identity `(abWord N α) ^ k = abWord (k * N) (repeatSeq k N α)`. -/
theorem abWord_pow (k N : ℕ) (α : ZMod N → ℤ) :
    (abWord N α) ^ k = abWord (k * N) (repeatSeq k N α) := by
  induction k with
  | zero => simp [abWord_def]
  | succ k ih =>
    rw [pow_succ', ih, abWord_def, abWord_def, abWord_def, ← List.prod_append]
    congr 1
    refine List.ext_getElem (by simp [Nat.succ_mul, add_comm]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_ofFn] at hi₂
    by_cases hlt : i < N
    · rw [List.getElem_append_left (by simpa using hlt)]
      simp [repeatSeq_natCast]
    · have hge : N ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by simpa using hge)]
      simp only [List.length_ofFn, List.getElem_ofFn, repeatSeq_natCast]
      congr 3
      have hnat : (i - N) + N = i := Nat.sub_add_cancel hge
      have hcast := congr_arg (Nat.cast : ℕ → ZMod N) hnat
      simpa using hcast

private lemma isConj_abWord_deltaShift_one (N : ℕ) (α : ZMod N → ℤ) :
    IsConj (abWord N α) (abWord N (deltaShift 1 α)) := by
  cases N with
  | zero => exact IsConj.refl _
  | succ n =>
    set f : Fin (n + 1) → PSL(2, ℤ) := fun j ↦ modA * modB ^ α (j.val : ZMod (n + 1))
    have hsplit : (List.ofFn f).prod =
        (List.ofFn fun j : Fin n ↦ f j.castSucc).prod * f (Fin.last n) := by
      rw [List.ofFn_succ', List.prod_concat]
    have hshift : (List.ofFn fun j : Fin (n + 1) ↦
          modA * modB ^ deltaShift 1 α (j.val : ZMod (n + 1))).prod =
        f (Fin.last n) * (List.ofFn fun j : Fin n ↦ f j.castSucc).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      congr 1
      · simp only [deltaShift_apply, f, Fin.val_last]
        congr 3
        have hz : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := ZMod.natCast_self (n + 1)
        rw [Nat.cast_add, Nat.cast_one] at hz
        simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.cast_one]
        linear_combination -hz
      · congr 1
        ext j
        simp [deltaShift_apply, f]
    rw [abWord_def, abWord_def, hsplit, hshift]
    exact isConj_iff.mpr ⟨f (Fin.last n), by group⟩

/-- Cyclic shifts of `α` yield conjugate `(AB)`-words in `PSL(2, ℤ)`. -/
theorem isConj_abWord_deltaShift (N : ℕ) (k : ℤ) (α : ZMod N → ℤ) :
    IsConj (abWord N α) (abWord N (deltaShift k α)) := by
  have hnat : ∀ m : ℕ, ∀ β : ZMod N → ℤ, IsConj (abWord N β) (abWord N (deltaShift m β)) :=
    fun m ↦ by
      induction m with
      | zero =>
        intro β
        rw [Nat.cast_zero, deltaShift_zero]
      | succ m ih =>
        intro β
        rw [Nat.cast_succ, add_comm, deltaShift_add]
        exact (ih β).trans (isConj_abWord_deltaShift_one N (deltaShift m β))
  cases k with
  | ofNat m => exact hnat m α
  | negSucc m =>
    have h := hnat (m + 1) (deltaShift (Int.negSucc m) α)
    have hcancel : deltaShift (↑(m + 1)) (deltaShift (Int.negSucc m) α) = α := by
      rw [← deltaShift_add]
      have hz : (↑(m + 1) : ℤ) + Int.negSucc m = 0 := by omega
      rw [hz, deltaShift_zero]
    rw [hcancel] at h
    exact h.symm

/-- Well-defined `k`-th power operation `[γ] ↦ [γ ^ k]` on `ConjClasses PSL(2, ℤ)`. -/
def conjPow (k : ℕ) : ConjClasses PSL(2, ℤ) → ConjClasses PSL(2, ℤ) :=
  Quotient.map' (fun γ : PSL(2, ℤ) ↦ γ ^ k) fun _ _ h ↦ by
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨c, conj_pow.symm⟩

/-- Evaluation of `conjPow k` on `ConjClasses.mk γ`. -/
@[simp, grind =]
theorem conjPow_mk (k : ℕ) (γ : PSL(2, ℤ)) :
    conjPow k (ConjClasses.mk γ) = ConjClasses.mk (γ ^ k) := by rfl

/-- `conjPow 1` is the identity on `ConjClasses PSL(2, ℤ)`. -/
@[simp]
theorem conjPow_one (c : ConjClasses PSL(2, ℤ)) : conjPow 1 c = c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp

/-- Composition law `conjPow j (conjPow k c) = conjPow (k * j) c`. -/
theorem conjPow_conjPow (j k : ℕ) (c : ConjClasses PSL(2, ℤ)) :
    conjPow j (conjPow k c) = conjPow (k * j) c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp [pow_mul]

/-- `conjPhiW` commutes with `conjPow k`. -/
theorem conjPhiW_conjPow (k : ℕ) (c : ConjClasses PSL(2, ℤ)) :
    conjPhiW (conjPow k c) = conjPow k (conjPhiW c) := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp

/-- `conjPhiAmb` commutes with `conjPow k`. -/
theorem conjPhiAmb_conjPow (k : ℕ) (c : ConjClasses PSL(2, ℤ)) :
    conjPhiAmb (conjPow k c) = conjPow k (conjPhiAmb c) := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp [phiAmb_pow]

end Papers.arxiv_2602_19176
