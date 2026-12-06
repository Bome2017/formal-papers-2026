module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Bouhamidi, "An Extension of the
   Collatz Conjecture modulo $2^p+2^q$", arXiv:2601.06208 (v1),
   https://arxiv.org/abs/2601.06208. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06208.Basic

/-!
# The $(2^p + 2^{q+1})n + 2^p$ Extension Modulo $2^p + 2^q$

This module formalizes Section 2 of Abderrahman Bouhamidi, *"An Extension of the Collatz
Conjecture modulo $2^p+2^q$"* (`arXiv:2601.06208v1`):

1. **Multiplicative family $d = 2^q d'$ ($d' \ge 2$, $q \ge 0$)**: `twoPowMulTriplet`, its step
   formulas `twoPowMulTriplet_step_eq` and
   `twoPowMulTriplet_step_eq_reduced`, the trivial cycle
   `twoPowMulTrivialCycle` of length $d' + q$, Theorem 2.1 (`twoPowMulTriplet_isCycle_trivial`,
   `twoPowMulTriplet_isAdmissible`), and Example 2.1 for $(12, 14, 10)_+$.
2. **Additive two-power family $d = 2^p + 2^q$ ($p \ge q \ge 0$)**: `twoPowSumTriplet`,
   `twoPowSumStep`, `twoPowSumStep_eq_reduced`, the trivial cycle `twoPowSumTrivialCycle` of
   length $2^{p-q} + q + 1$, the exceptional set `exceptionalPQSet` and unconditional cycle proofs
   for all nine non-trivial cycles, Conjecture 2.1 (`MainConjecture2p2q`), and Example 2.2.
3. **Equal-exponent specialization $p = q \ge 0$**: `equalPowTriplet`, `equalPowStep`,
   `equalPowStep_one_cases`, Conjecture 2.2 (`MainConjecture2p`), its derivation
   `mainConjecture2p_of_mainConjecture2p2q` from Conjecture 2.1, and Example 2.3.

## Main declarations

- `Papers.arxiv_2601_06208.twoPowMulTriplet`, `twoPowMulTriplet_step_eq`,
  `twoPowMulTriplet_step_eq_reduced`, `twoPowMulTrivialCycle`,
  `twoPowMulTriplet_isCycle_trivial`, `twoPowMulTrivialCycle_card`,
  `twoPowMulTriplet_isAdmissible`.
- `triplet121410`, `triplet_12_14_10_isCycle_trivial`,
  `triplet_12_14_10_isCycle_four`, `triplet_12_14_10_isCycle_1305`.
- `twoPowSumTriplet`, `twoPowSumStep`, `twoPowSumTriplet_step_eq`,
  `twoPowSumStep_eq_reduced`, `twoPowSumTrivialCycle`, `twoPowSumTrivialCycle_card`,
  `twoPowSumTriplet_isCycle_trivial`, `exceptionalPQSet`, `MainConjecture2p2q`.
- `equalPowTriplet`, `equalPowStep`, `equalPowTriplet_step_eq`,
  `equalPowStep_one_cases`, `MainConjecture2p`, `mainConjecture2p_of_mainConjecture2p2q`.

## Source correspondence

- `Bouhamidi_ArXiv.tex` (`arXiv:2601.06208v1`, Section 2):
  - Eqs. (6)–(7) (`Bouhamidi_ArXiv.tex:225-237`): `twoPowMulTriplet_step_eq`,
    `twoPowMulTriplet_step_eq_reduced`.
  - Theorem 2.1 (`Bouhamidi_ArXiv.tex:239-250`), Eqs. (8)–(9):
    `twoPowMulTriplet_isCycle_trivial`, `twoPowMulTrivialCycle_card`,
    `twoPowMulTriplet_isAdmissible`.
  - Example 2.1 (`Bouhamidi_ArXiv.tex:264-272`): `triplet121410` and its three cycles
    $\Omega(5), \Omega(4), \Omega(1305)$.
  - Eqs. (10)–(13) (`Bouhamidi_ArXiv.tex:276-294,309-316`):
    `twoPowSumTriplet`, `twoPowSumStep`, `twoPowSumStep_eq_reduced`, `twoPowSumTrivialCycle`.
  - Conjecture 2.1 (`Bouhamidi_ArXiv.tex:301-374`): `exceptionalPQSet`, the nine exceptional
    cycles, and `MainConjecture2p2q`.
  - Example 2.2 (`Bouhamidi_ArXiv.tex:380-460`, Eqs. (14)–(15)):
    `twoPowSumTriplet_zero_zero_eq`, `twoPowSumTriplet_three_one_eq`,
    `twoPowSumStep_two_zero_iterate_95`, `twoPowSumStep_two_zero_iterate_83`, and the
    $(25, 0)$ trivial cycle facts.
  - Eq. (16) (`Bouhamidi_ArXiv.tex:471-476`), Conjecture 2.2 (`479-490`), and Example 2.3
    (`492-508`, Eq. (17)): `equalPowTriplet`, `equalPowStep`, `equalPowStep_one_cases`,
    `MainConjecture2p`, `mainConjecture2p_of_mainConjecture2p2q`.

## Formalization Notes

- Example 2.1 (`Bouhamidi_ArXiv.tex:268`) prints the second cycle of $(12, 14, 10)_+$ as
  $4 \to 8 \to 16 \to 22 \to 4$ while stating length $6$; the full $6$-cycle is
  $4 \to 8 \to 16 \to 22 \to 34 \to 48 \to 4$.
- Conjecture 2.1(2)(b) (`Bouhamidi_ArXiv.tex:324-325`) writes $(36, 40, 30)_+$ instead of
  $(36, 40, 32)_+$ for $(p, q) = (5, 2)$ and prints $\omega^{(1)}_{5,2} = 87176$ instead of
  $\omega^{(2)}_{5,2} = 87176$.
- Example 2.2(4) (`Bouhamidi_ArXiv.tex:421`) writes $(33445533, 33445534, 33445532)_+$ instead
  of $(33554433, 33554434, 33554432)_+$ for $(p, q) = (25, 0)$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_06208

/-! ### Tail-Recursive Orbit Helpers for Cycle Verification -/

private def stepTail (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => stepTail f k (f x)

private lemma stepTail_eq_iterate (f : ℕ → ℕ) (k x : ℕ) : stepTail f k x = f^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [stepTail, Function.iterate_succ_apply]; exact ih (f x)

/-- Tail-recursive accumulator helper for `iterateList`. -/
@[expose]
def orbitListAux (f : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | k + 1, x, acc => orbitListAux f k (f x) (x :: acc)

/-- Base unfolding of `orbitListAux` at `0`. -/
@[simp]
lemma orbitListAux_zero (f : ℕ → ℕ) (x : ℕ) (acc : List ℕ) :
    orbitListAux f 0 x acc = acc.reverse :=
  rfl

/-- Recursive unfolding of `orbitListAux` at `k + 1`. -/
lemma orbitListAux_succ (f : ℕ → ℕ) (k x : ℕ) (acc : List ℕ) :
    orbitListAux f (k + 1) x acc = orbitListAux f k (f x) (x :: acc) :=
  rfl

/-- Forward orbit list `[x, f x, ..., f^[k - 1] x]` computed tail-recursively in `k` steps. -/
@[expose]
def iterateList (f : ℕ → ℕ) (k x : ℕ) : List ℕ :=
  orbitListAux f k x []

/-- Definitional unfolding of `iterateList`. -/
lemma iterateList_def (f : ℕ → ℕ) (k x : ℕ) :
    iterateList f k x = orbitListAux f k x [] :=
  rfl

private lemma orbitListAux_eq (f : ℕ → ℕ) (k x : ℕ) (acc : List ℕ) :
    orbitListAux f k x acc = acc.reverse ++ (List.range k).map (fun j ↦ f^[j] x) := by
  induction k generalizing x acc with
  | zero => simp
  | succ k ih =>
    rw [orbitListAux_succ, ih (f x) (x :: acc), List.reverse_cons, List.append_assoc,
      List.singleton_append, List.range_succ_eq_map, List.map_cons, Function.iterate_zero, id_eq,
      List.map_map]
    simp only [Function.comp_def, Function.iterate_succ_apply]

/-- Characterization of `iterateList f k x` as `(List.range k).map (fun j ↦ f^[j] x)`. -/
theorem iterateList_eq_map_range (f : ℕ → ℕ) (k x : ℕ) :
    iterateList f k x = (List.range k).map (fun j ↦ f^[j] x) := by
  simp [iterateList_def, orbitListAux_eq]

private def allGeTail (ω : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (ω ≤ x) && allGeTail ω xs

private lemma forall_le_of_allGeTail {ω : ℕ} {l : List ℕ} (h : allGeTail ω l = true) :
    ∀ x ∈ l, ω ≤ x := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [allGeTail, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

private def noEarlyReturnTail (g : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, cur, ω => (cur != ω) && noEarlyReturnTail g rem (g cur) ω

private lemma ne_of_noEarlyReturnTail (g : ℕ → ℕ) :
    ∀ (rem j : ℕ) (cur ω : ℕ),
      noEarlyReturnTail g rem cur ω = true → j < rem → g^[j] cur ≠ ω
  | 0, _, _, _, _, hj => by omega
  | rem + 1, 0, cur, ω, h, _ => by
    simp only [noEarlyReturnTail, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simpa using h.1
  | rem + 1, j + 1, cur, ω, h, hj => by
    simp only [noEarlyReturnTail, Bool.and_eq_true] at h
    rw [Function.iterate_succ_apply]
    exact ne_of_noEarlyReturnTail g rem j (g cur) ω h.2 (by omega)

private lemma stepTail_add (f : ℕ → ℕ) (a b x : ℕ) :
    stepTail f (a + b) x = stepTail f b (stepTail f a x) := by
  rw [stepTail_eq_iterate, stepTail_eq_iterate, stepTail_eq_iterate, Nat.add_comm,
    Function.iterate_add_apply]

private lemma allGeTail_append (ω : ℕ) (l₁ l₂ : List ℕ) :
    allGeTail ω (l₁ ++ l₂) = (allGeTail ω l₁ && allGeTail ω l₂) := by
  induction l₁ with
  | nil => simp [allGeTail]
  | cons a xs ih => simp [allGeTail, ih, Bool.and_assoc]

private lemma iterateList_add (f : ℕ → ℕ) (a b x : ℕ) :
    iterateList f (a + b) x = iterateList f a x ++ iterateList f b (stepTail f a x) := by
  rw [iterateList_eq_map_range, iterateList_eq_map_range, iterateList_eq_map_range,
    stepTail_eq_iterate, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_def, ← Function.iterate_add_apply, Nat.add_comm]

private lemma allGeTail_iterateList_add (ω : ℕ) (f : ℕ → ℕ) (a b x : ℕ) :
    allGeTail ω (iterateList f (a + b) x) =
      (allGeTail ω (iterateList f a x) && allGeTail ω (iterateList f b (stepTail f a x))) := by
  rw [iterateList_add, allGeTail_append]

private lemma noEarlyReturnTail_add (g : ℕ → ℕ) (a b cur ω : ℕ) :
    noEarlyReturnTail g (a + b) cur ω =
      (noEarlyReturnTail g a cur ω && noEarlyReturnTail g b (stepTail g a cur) ω) := by
  induction a generalizing cur with
  | zero => simp [noEarlyReturnTail, stepTail]
  | succ a ih =>
    rw [Nat.succ_add, noEarlyReturnTail, noEarlyReturnTail, stepTail, ih (g cur), Bool.and_assoc]

private def checkChunk (g : ℕ → ℕ) (ω : ℕ) (checkNe : Bool) : ℕ → ℕ → Option ℕ
  | 0, cur => some cur
  | m + 1, cur =>
    if decide (ω ≤ cur) && (!checkNe || (cur != ω)) then
      checkChunk g ω checkNe m (g cur)
    else
      none

private lemma checkChunk_spec (g : ℕ → ℕ) (ω : ℕ) :
    ∀ (checkNe : Bool) (m cur nxt : ℕ),
      checkChunk g ω checkNe m cur = some nxt →
      stepTail g m cur = nxt ∧
        allGeTail ω (iterateList g m cur) = true ∧
        (checkNe = true → noEarlyReturnTail g m cur ω = true)
  | _, 0, cur, nxt, h => by
    simp only [checkChunk, Option.some.injEq] at h
    subst h
    simp [stepTail, iterateList, orbitListAux, allGeTail, noEarlyReturnTail]
  | checkNe, m + 1, cur, nxt, h => by
    simp only [checkChunk] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨hstep, hge, hne⟩ := checkChunk_spec g ω checkNe m (g cur) nxt h
      refine ⟨?_, ?_, ?_⟩
      · simpa [stepTail] using hstep
      · have h1 : iterateList g (m + 1) cur = iterateList g (1 + m) cur := by
          rw [Nat.add_comm]
        rw [h1, allGeTail_iterateList_add]
        have hge' : allGeTail ω (orbitListAux g m (g cur) []) = true := hge
        simp [iterateList, orbitListAux, allGeTail, stepTail, hcond.1, hge']
      · intro hchk
        subst hchk
        have hne' : cur ≠ ω := by simpa using hcond.2
        simp [noEarlyReturnTail, hne', hne rfl]
    · simp at h

private def checkChunks (g : ℕ → ℕ) (ω : ℕ) (checkNe : Bool) : List ℕ → ℕ → Option ℕ
  | [], cur => some cur
  | m :: ms, cur =>
    match checkChunk g ω checkNe m cur with
    | none => none
    | some nxt => checkChunks g ω checkNe ms nxt

private lemma checkChunks_spec (g : ℕ → ℕ) (ω : ℕ) (checkNe : Bool) :
    ∀ (ms : List ℕ) (cur nxt : ℕ),
      checkChunks g ω checkNe ms cur = some nxt →
      stepTail g ms.sum cur = nxt ∧
        allGeTail ω (iterateList g ms.sum cur) = true ∧
        (checkNe = true → noEarlyReturnTail g ms.sum cur ω = true)
  | [], cur, nxt, h => by
    simp only [checkChunks, Option.some.injEq] at h
    subst h
    simp [stepTail, iterateList, allGeTail, noEarlyReturnTail]
  | m :: ms, cur, nxt, h => by
    simp only [checkChunks] at h
    cases h1 : checkChunk g ω checkNe m cur with
    | none => simp [h1] at h
    | some mid =>
      rw [h1] at h
      obtain ⟨hs1, hg1, hn1⟩ := checkChunk_spec g ω checkNe m cur mid h1
      obtain ⟨hs2, hg2, hn2⟩ := checkChunks_spec g ω checkNe ms mid nxt h
      rw [List.sum_cons, stepTail_add, hs1, allGeTail_iterateList_add, hs1, noEarlyReturnTail_add,
        hs1]
      exact ⟨hs2, by simp [hg1, hg2], fun hchk ↦ by simp [hn1 hchk, hn2 hchk]⟩

private lemma isCycle_of_step_fn (t : CollatzTriplet) (g : ℕ → ℕ) (hg : ∀ n, t.step n = g n)
    {ω k : ℕ} (hω : 1 ≤ ω) (hk : 1 ≤ k)
    (hnoearly : noEarlyReturnTail g (k - 1) (g ω) ω = true)
    (hper : stepTail g k ω = ω)
    (hmin : allGeTail ω (iterateList g k ω) = true) :
    t.IsCycle (iterateList g k ω).toFinset ∧ (iterateList g k ω).toFinset.card = k := by
  have hstep : t.step = g := funext hg
  rw [← hstep] at hnoearly hper hmin ⊢
  have hper_it : t.step^[k] ω = ω := by rw [← stepTail_eq_iterate]; exact hper
  have hinj : Set.InjOn (fun j ↦ t.step^[j] ω) (Finset.range k) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
    · have hstep_i : t.step^[k - j] (t.step^[i] ω) = t.step^[k - j] (t.step^[j] ω) := by
        dsimp only at hij
        rw [hij]
      have h1 : k - j + i = (k - j + i - 1) + 1 := by omega
      have h2 : k - j + j = k := by omega
      rw [← Function.iterate_add_apply, h1, Function.iterate_succ_apply,
        ← Function.iterate_add_apply, h2, hper_it] at hstep_i
      exact ne_of_noEarlyReturnTail t.step (k - 1) (k - j + i - 1) (t.step ω) ω
        hnoearly (by omega) hstep_i
    · exact hne rfl
    · have hstep_j : t.step^[k - i] (t.step^[j] ω) = t.step^[k - i] (t.step^[i] ω) := by
        dsimp only at hij
        rw [hij.symm]
      have h1 : k - i + j = (k - i + j - 1) + 1 := by omega
      have h2 : k - i + i = k := by omega
      rw [← Function.iterate_add_apply, h1, Function.iterate_succ_apply,
        ← Function.iterate_add_apply, h2, hper_it] at hstep_j
      exact ne_of_noEarlyReturnTail t.step (k - 1) (k - i + j - 1) (t.step ω) ω
        hnoearly (by omega) hstep_j
  have hlist : iterateList t.step k ω = (List.range k).map (fun j ↦ t.step^[j] ω) :=
    iterateList_eq_map_range t.step k ω
  have hfin : (iterateList t.step k ω).toFinset =
      (Finset.range k).image (fun j ↦ t.step^[j] ω) := by
    rw [hlist]; ext y; simp
  have hcard : ((Finset.range k).image (fun j ↦ t.step^[j] ω)).card = k := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨?_, by rw [hfin]; exact hcard⟩
  rw [hfin]
  refine t.isCycle_of_cycle_data hω hk hcard hper_it ?_
  intro j hj
  apply forall_le_of_allGeTail hmin
  rw [hlist]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

private lemma isCycle_of_eq_iterateList (t : CollatzTriplet) {l : List ℕ} {ω k : ℕ}
    (heq : l = iterateList t.step k ω) (hω : 1 ≤ ω) (hk : 1 ≤ k)
    (hnoearly : noEarlyReturnTail t.step (k - 1) (t.step ω) ω = true)
    (hper : stepTail t.step k ω = ω)
    (hmin : allGeTail ω (iterateList t.step k ω) = true) :
    t.IsCycle l.toFinset ∧ l.toFinset.card = k :=
  heq ▸ isCycle_of_step_fn t t.step (fun _ ↦ rfl) hω hk hnoearly hper hmin

/-! ### 1. Multiplicative Two-Power Triplets $(2^q d', 2^q(d'+1), 2^q(d'-1))_+$ -/

/-- The Collatz-like triplet $(d, d + 2^q, d - 2^q)_+ = (2^q d', 2^q(d'+1), 2^q(d'-1))_+$ for
$q \ge 0$ and $d' \ge 2$ (Subsection 2.1). -/
@[expose]
def twoPowMulTriplet (q d' : ℕ) (hd' : 2 ≤ d') : CollatzTriplet where
  d := 2 ^ q * d'
  α := 2 ^ q * (d' + 1)
  β := ((2 ^ q * (d' - 1) : ℕ) : ℤ)
  κ₀ := 1
  two_le_d := by
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    nlinarith
  d_lt_α := (Nat.mul_lt_mul_left (Nat.two_pow_pos q)).mpr (Nat.lt_succ_self d')
  not_d_dvd_α := by
    rw [Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos q)]
    intro hdvd
    have h1 : d' ∣ (d' + 1 - d') := Nat.dvd_sub hdvd (dvd_refl d')
    rw [Nat.add_sub_cancel_left] at h1
    exact absurd (Nat.le_of_dvd (by decide) h1) (by omega)
  not_d_dvd_β := by
    rw [Int.ofNat_dvd, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos q)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  κ₀_eq_one_or_neg_one := Or.inl rfl
  cond_pos := by
    have hpos : (0 : ℤ) < ((2 ^ q * (d' + 1) : ℕ) : ℤ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos q) (by omega))
    have hnonneg : (0 : ℤ) ≤ ((2 ^ q * (d' - 1) : ℕ) : ℤ) := Nat.cast_nonneg _
    omega
  cond_dvd := by
    rw [one_mul, ← Nat.cast_add, Int.ofNat_dvd]
    refine ⟨2, ?_⟩
    have hsum : 2 ^ q * (d' + 1) + 2 ^ q * (d' - 1) = 2 ^ q * (d' + 1 + (d' - 1)) := by ring
    rw [hsum, show d' + 1 + (d' - 1) = d' * 2 by omega]
    ring

/-- Explicit step formula for `twoPowMulTriplet`. -/
theorem twoPowMulTriplet_step_eq (q d' : ℕ) (hd' : 2 ≤ d') (n : ℕ) :
    (twoPowMulTriplet q d' hd').step n =
      if (2 ^ q * d') ∣ n then n / (2 ^ q * d')
      else ((2 ^ q * (d' + 1)) * n + (2 ^ q * (d' - 1)) * (n % (2 ^ q * d'))) / (2 ^ q * d') := by
  by_cases hd : (2 ^ q * d') ∣ n
  · rw [(twoPowMulTriplet q d' hd').step_of_dvd hd, ite_eq_left hd]
    rfl
  · rw [(twoPowMulTriplet q d' hd').step_of_not_dvd hd, ite_eq_right hd]
    dsimp [twoPowMulTriplet]
    rw [one_mul]
    norm_cast

/-- Reduced step formula for `twoPowMulTriplet` when
$d \nmid n$, cancelling the common factor $2^q$. -/
theorem twoPowMulTriplet_step_eq_reduced (q d' : ℕ) (hd' : 2 ≤ d') {n : ℕ}
    (hnd : ¬ (2 ^ q * d') ∣ n) :
    (twoPowMulTriplet q d' hd').step n =
      ((d' + 1) * n + (d' - 1) * (n % (2 ^ q * d'))) / d' := by
  rw [twoPowMulTriplet_step_eq, ite_eq_right hnd]
  have hfac :
      (2 ^ q * (d' + 1)) * n + (2 ^ q * (d' - 1)) * (n % (2 ^ q * d')) =
        2 ^ q * ((d' + 1) * n + (d' - 1) * (n % (2 ^ q * d'))) := by ring
  rw [hfac, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos q)]

/-- The trivial cycle $\Omega(\beta / 2^q) = \Omega(d' - 1)$ of length $d' + q$ associated to
`twoPowMulTriplet q d' hd'`. -/
@[expose]
def twoPowMulTrivialCycle (q d' : ℕ) : Finset ℕ :=
  ((Finset.range (q + 1)).image (fun j ↦ 2 ^ j * (d' - 1))) ∪
    ((Finset.Icc 1 d').image (fun m ↦ m * (2 ^ q * (d' - 1))))

private lemma twoPowMulTriplet_step_pow_mul_pred (q d' : ℕ) (hd' : 2 ≤ d') {j : ℕ} (hj : j < q) :
    (twoPowMulTriplet q d' hd').step (2 ^ j * (d' - 1)) = 2 ^ (j + 1) * (d' - 1) := by
  have hpow_lt : 2 ^ j < 2 ^ q := Nat.pow_lt_pow_right (by decide) hj
  have hpos : 0 < 2 ^ j * (d' - 1) := Nat.mul_pos (Nat.two_pow_pos j) (by omega)
  have hlt : 2 ^ j * (d' - 1) < 2 ^ q * d' := Nat.mul_lt_mul'' hpow_lt (by omega)
  have hnd : ¬ (2 ^ q * d') ∣ (2 ^ j * (d' - 1)) := Nat.not_dvd_of_pos_of_lt hpos hlt
  rw [twoPowMulTriplet_step_eq_reduced q d' hd' hnd, Nat.mod_eq_of_lt hlt]
  have hnum : (d' + 1) * (2 ^ j * (d' - 1)) + (d' - 1) * (2 ^ j * (d' - 1)) =
      d' * (2 ^ (j + 1) * (d' - 1)) := by
    zify [show 1 ≤ d' by omega]; rw [pow_succ]; ring
  rw [hnum, Nat.mul_div_cancel_left _ (by omega)]

private lemma twoPowMulTriplet_iterate_le_q (q d' : ℕ) (hd' : 2 ≤ d') {j : ℕ} (hj : j ≤ q) :
    (twoPowMulTriplet q d' hd').step^[j] (d' - 1) = 2 ^ j * (d' - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      twoPowMulTriplet_step_pow_mul_pred q d' hd' (by omega)]

private lemma twoPowMulTriplet_step_mul_beta (q d' : ℕ) (hd' : 2 ≤ d') {m : ℕ}
    (hm1 : 1 ≤ m) (hmd' : m < d') :
    (twoPowMulTriplet q d' hd').step (m * (2 ^ q * (d' - 1))) =
      (m + 1) * (2 ^ q * (d' - 1)) := by
  have hnd : ¬ (2 ^ q * d') ∣ (m * (2 ^ q * (d' - 1))) := by
    have hcomm : m * (2 ^ q * (d' - 1)) = 2 ^ q * (m * (d' - 1)) := by ring
    rw [hcomm, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos q)]
    intro hdvd
    rw [Nat.mul_sub_one] at hdvd
    have hdiff : d' ∣ (m * d' - (m * d' - m)) := Nat.dvd_sub (dvd_mul_left d' m) hdvd
    rw [Nat.sub_sub_self (Nat.le_mul_of_pos_right m (by omega))] at hdiff
    exact Nat.not_dvd_of_pos_of_lt (by omega) hmd' hdiff
  have hdecomp : m * (2 ^ q * (d' - 1)) = 2 ^ q * (d' - m) + (2 ^ q * d') * (m - 1) := by
    zify [show 1 ≤ d' by omega, show m ≤ d' by omega, hm1]; ring
  have hrem_lt : 2 ^ q * (d' - m) < 2 ^ q * d' :=
    (Nat.mul_lt_mul_left (Nat.two_pow_pos q)).mpr (by omega)
  have hmod : (m * (2 ^ q * (d' - 1))) % (2 ^ q * d') = 2 ^ q * (d' - m) := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  rw [twoPowMulTriplet_step_eq_reduced q d' hd' hnd, hmod]
  have hnum : (d' + 1) * (m * (2 ^ q * (d' - 1))) + (d' - 1) * (2 ^ q * (d' - m)) =
      d' * ((m + 1) * (2 ^ q * (d' - 1))) := by
    zify [show 1 ≤ d' by omega, show m ≤ d' by omega]; ring
  rw [hnum, Nat.mul_div_cancel_left _ (by omega)]

private lemma twoPowMulTriplet_iterate_gt_q (q d' : ℕ) (hd' : 2 ≤ d') {m : ℕ}
    (hm1 : 1 ≤ m) (hmd' : m ≤ d') :
    (twoPowMulTriplet q d' hd').step^[q + (m - 1)] (d' - 1) = m * (2 ^ q * (d' - 1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simpa using twoPowMulTriplet_iterate_le_q q d' hd' (le_refl q)
    · have hidx : q + (m + 1 + 1 - 1) = (q + (m + 1 - 1)) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply', ih (by omega) (by omega),
        twoPowMulTriplet_step_mul_beta q d' hd' (by omega) (by omega)]

private lemma twoPowMulTriplet_iterate_eval (q d' : ℕ) (hd' : 2 ≤ d') {k : ℕ} (hk : k < d' + q) :
    (twoPowMulTriplet q d' hd').step^[k] (d' - 1) =
      if k ≤ q then 2 ^ k * (d' - 1) else (k - q + 1) * (2 ^ q * (d' - 1)) := by
  split_ifs with hkq
  · exact twoPowMulTriplet_iterate_le_q q d' hd' hkq
  · have hq_lt : q < k := Nat.lt_of_not_ge hkq
    have hidx : k = q + ((k - q + 1) - 1) := by omega
    have hm1 : 1 ≤ k - q + 1 := by omega
    have hmd' : k - q + 1 ≤ d' := by omega
    rw [hidx, twoPowMulTriplet_iterate_gt_q q d' hd' hm1 hmd']
    congr 1
    omega

private lemma twoPowMulTriplet_iterate_strictMono (q d' : ℕ) (hd' : 2 ≤ d') :
    StrictMonoOn (fun k ↦ (twoPowMulTriplet q d' hd').step^[k] (d' - 1))
      (Finset.range (d' + q)) := by
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  dsimp only
  rw [twoPowMulTriplet_iterate_eval q d' hd' ha, twoPowMulTriplet_iterate_eval q d' hd' hb]
  split_ifs with haq hbq hbq
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hab) (by omega)
  · have h1 : 2 ^ a * (d' - 1) ≤ 2 ^ q * (d' - 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) haq)
    have h2 : 2 * (2 ^ q * (d' - 1)) ≤ (b - q + 1) * (2 ^ q * (d' - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos : 0 < 2 ^ q * (d' - 1) := Nat.mul_pos (Nat.two_pow_pos q) (by omega)
    omega
  · omega
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.two_pow_pos q) (by omega))

private lemma twoPowMulTrivialCycle_eq_image (q d' : ℕ) (hd' : 2 ≤ d') :
    twoPowMulTrivialCycle q d' =
      (Finset.range (d' + q)).image (fun k ↦ (twoPowMulTriplet q d' hd').step^[k] (d' - 1)) := by
  ext x
  simp only [twoPowMulTrivialCycle, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨m, ⟨hm1, hmd'⟩, rfl⟩)
    · refine ⟨j, by omega, ?_⟩
      rw [twoPowMulTriplet_iterate_eval q d' hd' (by omega), ite_eq_left (by omega)]
    · rcases eq_or_lt_of_le hm1 with rfl | hm_gt
      · refine ⟨q, by omega, ?_⟩
        rw [twoPowMulTriplet_iterate_eval q d' hd' (by omega), ite_eq_left (le_refl q), one_mul]
      · refine ⟨q + m - 1, by omega, ?_⟩
        rw [twoPowMulTriplet_iterate_eval q d' hd' (by omega), ite_eq_right (by omega)]
        congr 1; omega
  · rintro ⟨k, hk, rfl⟩
    rw [twoPowMulTriplet_iterate_eval q d' hd' hk]
    split_ifs with hkq
    · exact Or.inl ⟨k, by omega, rfl⟩
    · exact Or.inr ⟨k - q + 1, ⟨by omega, by omega⟩, rfl⟩

/-- The cardinality of `twoPowMulTrivialCycle q d'` is $d' + q$ for $d' \ge 2$. -/
theorem twoPowMulTrivialCycle_card (q d' : ℕ) (hd' : 2 ≤ d') :
    (twoPowMulTrivialCycle q d').card = d' + q := by
  rw [twoPowMulTrivialCycle_eq_image q d' hd',
    Finset.card_image_of_injOn (twoPowMulTriplet_iterate_strictMono q d' hd').injOn,
    Finset.card_range]

/-- Theorem 2.1: for $d = 2^q d'$ with $d' \ge 2$ and
$q \ge 0$, `twoPowMulTrivialCycle q d'` is a cycle of length $d' + q$ starting at $d' - 1$. -/
theorem twoPowMulTriplet_isCycle_trivial (q d' : ℕ) (hd' : 2 ≤ d') :
    (twoPowMulTriplet q d' hd').IsCycle (twoPowMulTrivialCycle q d') := by
  rw [twoPowMulTrivialCycle_eq_image q d' hd']
  have hcard : ((Finset.range (d' + q)).image
      (fun k ↦ (twoPowMulTriplet q d' hd').step^[k] (d' - 1))).card = d' + q := by
    rw [Finset.card_image_of_injOn (twoPowMulTriplet_iterate_strictMono q d' hd').injOn,
      Finset.card_range]
  have hper : (twoPowMulTriplet q d' hd').step^[d' + q] (d' - 1) = d' - 1 := by
    have hidx : d' + q = (q + (d' - 1)) + 1 := by omega
    rw [hidx, Function.iterate_succ_apply',
      twoPowMulTriplet_iterate_gt_q q d' hd' (by omega) (le_refl d')]
    have hdvd : (2 ^ q * d') ∣ (d' * (2 ^ q * (d' - 1))) := ⟨d' - 1, by ring⟩
    rw [(twoPowMulTriplet q d' hd').step_of_dvd hdvd]
    dsimp [twoPowMulTriplet]
    have hcomm : d' * (2 ^ q * (d' - 1)) = (2 ^ q * d') * (d' - 1) := by ring
    rw [hcomm, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.two_pow_pos q) (by omega))]
  refine (twoPowMulTriplet q d' hd').isCycle_of_cycle_data (by omega) (by omega) hcard hper ?_
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; simp
  · have h0_mem : 0 ∈ Finset.range (d' + q) := Finset.mem_range.mpr (by omega)
    have hj_mem : j ∈ Finset.range (d' + q) := Finset.mem_range.mpr hj
    have hmono := twoPowMulTriplet_iterate_strictMono q d' hd' h0_mem hj_mem (by omega)
    dsimp only at hmono
    exact le_of_lt hmono

/-- Theorem 2.1: every triplet
$(2^q d', 2^q(d'+1), 2^q(d'-1))_+$ with $d' \ge 2$ is admissible. -/
theorem twoPowMulTriplet_isAdmissible (q d' : ℕ) (hd' : 2 ≤ d') :
    (twoPowMulTriplet q d' hd').IsAdmissible :=
  ⟨twoPowMulTrivialCycle q d', twoPowMulTriplet_isCycle_trivial q d' hd'⟩

/-- Theorem 2.1, $q = 0$ case: for $q = 0$ and $d \ge 2$, the
trivial cycle of $(d, d + 1, d - 1)_+$ reduces to $\Omega(d - 1) = \{m(d - 1) \mid 1 \le m \le d\}$
of length $d$. -/
theorem twoPowMulTrivialCycle_zero (d : ℕ) (hd : 2 ≤ d) :
    twoPowMulTrivialCycle 0 d = (Finset.Icc 1 d).image (fun m ↦ m * (d - 1)) := by
  ext x
  simp only [twoPowMulTrivialCycle, pow_zero, one_mul, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | h)
    · have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨1, ⟨le_rfl, by omega⟩, by simp⟩
    · exact h
  · exact Or.inr

/-! ### Example 2.1: The Triplet $(12, 14, 10)_+$ ($q = 1, d' = 6$) -/

/-- Example 2.1: the admissible triplet
$(12, 14, 10)_+ = (2^1 \cdot 6, 2^1 \cdot 7, 2^1 \cdot 5)_+$. -/
@[expose]
def triplet121410 : CollatzTriplet :=
  twoPowMulTriplet 1 6 (by decide)

/-- Example 2.1: the trivial cycle $\Omega(5) = \{5, 10, 20, 30, 40, 50, 60\}$ of length $7$ for
$(12, 14, 10)_+$. -/
theorem triplet_12_14_10_isCycle_trivial :
    triplet121410.IsCycle ({5, 10, 20, 30, 40, 50, 60} : Finset ℕ) := by
  have heq : ({5, 10, 20, 30, 40, 50, 60} : Finset ℕ) = twoPowMulTrivialCycle 1 6 := by decide
  rw [heq]; exact twoPowMulTriplet_isCycle_trivial 1 6 (by decide)

/-- Example 2.1: the second cycle $\Omega(4) = \{4, 8, 16, 22, 34, 48\}$ of length $6$ for
$(12, 14, 10)_+$ (the paper's display omitted the last two steps $34 \to 48$). -/
theorem triplet_12_14_10_isCycle_four :
    triplet121410.IsCycle ({4, 8, 16, 22, 34, 48} : Finset ℕ) := by
  have heq : ({4, 8, 16, 22, 34, 48} : Finset ℕ) =
      (iterateList triplet121410.step 6 4).toFinset := by decide
  rw [heq]
  exact (isCycle_of_eq_iterateList triplet121410 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)).1

/-- Example 2.1: the third cycle $\Omega(1305)$ of length $17$ for $(12, 14, 10)_+$. -/
@[expose] def cycle121410Of1305 : List ℕ :=
  [1305, 1530, 1790, 2090, 2440, 2850, 3330, 3890, 4540,
    5300, 6190, 7230, 8440, 9850, 11500, 13420, 15660]

/-- Example 2.1: `cycle121410Of1305` is a $17$-cycle for $(12, 14, 10)_+$. -/
theorem triplet_12_14_10_isCycle_1305 :
    triplet121410.IsCycle cycle121410Of1305.toFinset ∧
      cycle121410Of1305.toFinset.card = 17 :=
  isCycle_of_eq_iterateList triplet121410 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ### 2. The $(2^p + 2^q, 2^p + 2^{q+1}, 2^p)_+$ Family ($p \ge q \ge 0$) -/

/-- The Collatz-like triplet $(2^p + 2^q, 2^p + 2^{q+1}, 2^p)_+$ for $p \ge q \ge 0$. -/
@[expose]
def twoPowSumTriplet (p q : ℕ) (hpq : q ≤ p) : CollatzTriplet where
  d := 2 ^ p + 2 ^ q
  α := 2 ^ p + 2 ^ (q + 1)
  β := ((2 ^ p : ℕ) : ℤ)
  κ₀ := 1
  two_le_d := by
    have h1 : 2 ^ q ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hpq
    have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    omega
  d_lt_α := Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self q)) (2 ^ p)
  not_d_dvd_α := by
    intro hdvd
    have hle : 2 ^ p + 2 ^ q ≤ 2 ^ p + 2 ^ (q + 1) := by
      have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hdiff : (2 ^ p + 2 ^ (q + 1)) - (2 ^ p + 2 ^ q) = 2 ^ q := by rw [pow_succ]; omega
    have hsub := Nat.dvd_sub hdvd (dvd_refl (2 ^ p + 2 ^ q))
    rw [hdiff] at hsub
    exact Nat.not_dvd_of_pos_of_lt (Nat.two_pow_pos q)
      (Nat.lt_add_of_pos_left (Nat.two_pow_pos p)) hsub
  not_d_dvd_β := by
    rw [Int.ofNat_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Nat.two_pow_pos p)
      (Nat.lt_add_of_pos_right (Nat.two_pow_pos q))
  κ₀_eq_one_or_neg_one := Or.inl rfl
  cond_pos := by
    have hpos : (0 : ℤ) < ((2 ^ p + 2 ^ (q + 1) : ℕ) : ℤ) := Nat.cast_pos.mpr (by positivity)
    have hnonneg : (0 : ℤ) ≤ ((2 ^ p : ℕ) : ℤ) := Nat.cast_nonneg _
    omega
  cond_dvd := by
    rw [one_mul, ← Nat.cast_add, Int.ofNat_dvd]
    exact ⟨2, by rw [pow_succ]; ring⟩

/-- Identification of `twoPowSumTriplet p q hpq` with `twoPowMulTriplet q (2^(p - q) + 1)`. -/
theorem twoPowSumTriplet_eq_twoPowMulTriplet (p q : ℕ) (hpq : q ≤ p) :
    twoPowSumTriplet p q hpq =
      twoPowMulTriplet q (2 ^ (p - q) + 1) (Nat.succ_le_succ Nat.one_le_two_pow) := by
  have hpow : 2 ^ q * 2 ^ (p - q) = 2 ^ p := by rw [← pow_add, Nat.add_sub_of_le hpq]
  ext
  · dsimp [twoPowSumTriplet, twoPowMulTriplet]; linarith
  · dsimp [twoPowSumTriplet, twoPowMulTriplet]; rw [pow_succ]; linarith
  · dsimp [twoPowSumTriplet, twoPowMulTriplet]; norm_cast
    simpa [Nat.add_sub_cancel] using hpow.symm
  · rfl

/-- The explicit operator $T_{p,q} : \mathbb{N} \to \mathbb{N}$. -/
@[expose]
def twoPowSumStep (p q n : ℕ) : ℕ :=
  if (2 ^ p + 2 ^ q) ∣ n then n / (2 ^ p + 2 ^ q)
  else ((2 ^ p + 2 ^ (q + 1)) * n + 2 ^ p * (n % (2 ^ p + 2 ^ q))) / (2 ^ p + 2 ^ q)

/-- Agreement between `(twoPowSumTriplet p q hpq).step` and `twoPowSumStep p q`. -/
theorem twoPowSumTriplet_step_eq (p q : ℕ) (hpq : q ≤ p) (n : ℕ) :
    (twoPowSumTriplet p q hpq).step n = twoPowSumStep p q n := by
  have hpow : 2 ^ q * 2 ^ (p - q) = 2 ^ p := by rw [← pow_add, Nat.add_sub_of_le hpq]
  rw [twoPowSumTriplet_eq_twoPowMulTriplet p q hpq, twoPowMulTriplet_step_eq, twoPowSumStep]
  have hd_eq : 2 ^ q * (2 ^ (p - q) + 1) = 2 ^ p + 2 ^ q := by linarith
  have hα_eq : 2 ^ q * (2 ^ (p - q) + 1 + 1) = 2 ^ p + 2 ^ (q + 1) := by rw [pow_succ]; linarith
  have hβ_eq : 2 ^ q * (2 ^ (p - q) + 1 - 1) = 2 ^ p := by simpa [Nat.add_sub_cancel] using hpow
  rw [hd_eq, hα_eq, hβ_eq]

/-- Reduced step formula for `twoPowSumStep`
when $(2^p + 2^q) \nmid n$. -/
theorem twoPowSumStep_eq_reduced (p q : ℕ) (hpq : q ≤ p) {n : ℕ}
    (hnd : ¬ (2 ^ p + 2 ^ q) ∣ n) :
    twoPowSumStep p q n =
      ((2 ^ (p - q) + 2) * n + 2 ^ (p - q) * (n % (2 ^ p + 2 ^ q))) / (2 ^ (p - q) + 1) := by
  have hpow : 2 ^ q * 2 ^ (p - q) = 2 ^ p := by rw [← pow_add, Nat.add_sub_of_le hpq]
  have hd_eq : 2 ^ q * (2 ^ (p - q) + 1) = 2 ^ p + 2 ^ q := by linarith
  have hnd' : ¬ (2 ^ q * (2 ^ (p - q) + 1)) ∣ n := by rwa [hd_eq]
  rw [← twoPowSumTriplet_step_eq p q hpq n, twoPowSumTriplet_eq_twoPowMulTriplet p q hpq,
    twoPowMulTriplet_step_eq_reduced q (2 ^ (p - q) + 1)
      (Nat.succ_le_succ Nat.one_le_two_pow) hnd', hd_eq]
  simp [Nat.add_assoc]

/-- The trivial cycle $\Omega(2^{p-q})$ of length $2^{p-q} + q + 1$ for
$(2^p + 2^q, 2^p + 2^{q+1}, 2^p)_+$. -/
@[expose]
def twoPowSumTrivialCycle (p q : ℕ) : Finset ℕ :=
  ((Finset.range (q + 1)).image (fun j ↦ 2 ^ j * 2 ^ (p - q))) ∪
    ((Finset.Icc 1 (2 ^ (p - q) + 1)).image (fun m ↦ m * 2 ^ p))

/-- Equivalence between `twoPowSumTrivialCycle p q` and
`twoPowMulTrivialCycle q (2^(p - q) + 1)`. -/
theorem twoPowSumTrivialCycle_eq (p q : ℕ) (hpq : q ≤ p) :
    twoPowSumTrivialCycle p q = twoPowMulTrivialCycle q (2 ^ (p - q) + 1) := by
  have hpow : 2 ^ q * 2 ^ (p - q) = 2 ^ p := by rw [← pow_add, Nat.add_sub_of_le hpq]
  simp [twoPowSumTrivialCycle, twoPowMulTrivialCycle, hpow]

/-- Cardinality $2^{p-q} + q + 1$ of `twoPowSumTrivialCycle p q` for $p \ge q$. -/
theorem twoPowSumTrivialCycle_card (p q : ℕ) (hpq : q ≤ p) :
    (twoPowSumTrivialCycle p q).card = 2 ^ (p - q) + q + 1 := by
  rw [twoPowSumTrivialCycle_eq p q hpq,
    twoPowMulTrivialCycle_card q (2 ^ (p - q) + 1) (Nat.succ_le_succ Nat.one_le_two_pow)]
  omega

/-- For all $p \ge q \ge 0$, `twoPowSumTrivialCycle p q` is a cycle of
`twoPowSumTriplet p q hpq`. -/
theorem twoPowSumTriplet_isCycle_trivial (p q : ℕ) (hpq : q ≤ p) :
    (twoPowSumTriplet p q hpq).IsCycle (twoPowSumTrivialCycle p q) := by
  rw [twoPowSumTriplet_eq_twoPowMulTriplet p q hpq, twoPowSumTrivialCycle_eq p q hpq]
  exact twoPowMulTriplet_isCycle_trivial q (2 ^ (p - q) + 1) (Nat.succ_le_succ Nat.one_le_two_pow)

/-- Every element of `twoPowSumTrivialCycle p q` is at least $2^{p-q}$. -/
theorem twoPowSumTrivialCycle_min_le (p q : ℕ) {x : ℕ}
    (hx : x ∈ twoPowSumTrivialCycle p q) : 2 ^ (p - q) ≤ x := by
  simp only [twoPowSumTrivialCycle, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Finset.mem_Icc] at hx
  rcases hx with ⟨j, -, rfl⟩ | ⟨m, ⟨hm1, -⟩, rfl⟩
  · exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
  · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le p q))
      (Nat.le_mul_of_pos_left _ hm1)

/-- The minimum element $2^{p-q}$ belongs to `twoPowSumTrivialCycle p q`. -/
theorem twoPowSumTrivialCycle_min_mem (p q : ℕ) :
    2 ^ (p - q) ∈ twoPowSumTrivialCycle p q := by
  simp only [twoPowSumTrivialCycle, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl ⟨0, Nat.zero_lt_succ q, by simp⟩

/-- The exceptional exponent set $\mathbb{E} \subset \mathbb{N}_0 \times \mathbb{N}_0$ in
Conjecture 2.1. -/
@[expose]
def exceptionalPQSet : Finset (ℕ × ℕ) :=
  {(1, 0), (2, 1), (2, 2), (3, 0), (4, 0), (5, 2), (6, 2), (7, 0)}

/-- Non-trivial cycle $\Omega(\omega_{1,0})$ of length $9$ starting at $14$ for $(3, 4, 2)_+$. -/
@[expose]
def exceptionalCycle10 : List ℕ :=
  [14, 20, 28, 38, 52, 70, 94, 126, 42]

/-- Non-trivial cycle $\Omega(\omega_{2,1})$ of length $7$ starting at $74$ for $(6, 8, 4)_+$. -/
@[expose]
def exceptionalCycle_2_1 : List ℕ :=
  [74, 100, 136, 184, 248, 332, 444]

/-- Non-trivial cycle $\Omega(\omega_{2,2})$ of length $6$ starting at $67$ for $(8, 12, 4)_+$. -/
@[expose]
def exceptionalCycle_2_2 : List ℕ :=
  [67, 102, 156, 236, 356, 536]

/-- Non-trivial cycle $\Omega(\omega_{3,0})$ of length $21$ starting at $280$ for $(9, 10, 8)_+$. -/
@[expose]
def exceptionalCycle30 : List ℕ :=
  [280, 312, 352, 392, 440, 496, 552, 616, 688, 768, 856,
    952, 1064, 1184, 1320, 1472, 1640, 1824, 2032, 2264, 2520]

/-- Non-trivial cycle $\Omega(\omega_{4,0})$ of length $49$ starting at $1264$ for
$(17, 18, 16)_+$. -/
@[expose]
def exceptionalCycle40 : List ℕ :=
  [1264, 1344, 1424, 1520, 1616, 1712, 1824, 1936, 2064, 2192, 2336, 2480, 2640,
    2800, 2976, 3152, 3344, 3552, 3776, 4000, 4240, 4496, 4768, 5056, 5360, 5680,
    6016, 6384, 6768, 7168, 7600, 8048, 8528, 9040, 9584, 10160, 10768, 11408, 12080,
    12800, 13568, 14368, 15216, 16112, 17072, 18080, 19152, 20288, 21488]

/-- First non-trivial cycle $\Omega(\omega^{(1)}_{5,2})$ of length $70$ starting at $76200$ for
$(36, 40, 32)_+$. -/
@[expose]
def exceptionalCycle1_5_2 : List ℕ :=
  [76200, 84688, 94112, 104576, 116224, 129152, 143520, 159488, 177216, 196928,
    218816, 243136, 270176, 300224, 333600, 370688, 411904, 457696, 508576, 565088,
    627904, 697696, 775232, 861376, 957088, 1063456, 1181632, 1312928, 1458816, 1620928,
    1801056, 2001184, 2223552, 2470624, 2745152, 3050176, 3389088, 3765664, 4184096,
    4649024, 5165600, 5739584, 6377344, 7085952, 196832, 218720, 243040, 270048,
    300064, 333408, 370464, 411648, 457408, 508256, 564736, 627488, 697216, 774688,
    860768, 956416, 1062688, 1180768, 1311968, 1457760, 1619744, 1799744, 1999744,
    2221952, 2468864, 2743200]

/-- Second non-trivial cycle $\Omega(\omega^{(2)}_{5,2})$ of length $35$ starting at $87176$ for
$(36, 40, 32)_+$. -/
@[expose]
def exceptionalCycle2_5_2 : List ℕ :=
  [87176, 96880, 107648, 119616, 132928, 147712, 164128, 182368, 202656, 225184,
    250208, 278016, 308928, 343264, 381408, 423808, 470912, 523264, 581408, 646016,
    717824, 797600, 886240, 984736, 1094176, 1215776, 1350880, 1500992, 1667776,
    1853088, 2059008, 2287808, 2542016, 2824480, 3138336]

/-- Non-trivial cycle $\Omega(\omega_{6,2})$ of length $69$ starting at $1264$ for
$(68, 72, 64)_+$. -/
@[expose]
def exceptionalCycle_6_2 : List ℕ :=
  [1264, 1376, 1472, 1600, 1728, 1856, 1984, 2112, 2240, 2432, 2624, 2816, 3008,
    3200, 3392, 3648, 3904, 4160, 4416, 4736, 5056, 5376, 5696, 6080, 6464, 6848,
    7296, 7744, 8256, 8768, 9344, 9920, 10560, 11200, 11904, 12608, 13376, 14208,
    15104, 16000, 16960, 17984, 19072, 20224, 21440, 22720, 24064, 25536, 27072,
    28672, 30400, 32192, 34112, 36160, 38336, 40640, 43072, 45632, 48320, 51200,
    54272, 57472, 60864, 64448, 68288, 72320, 76608, 81152, 85952]

/-- Concrete arithmetic step function for $(p, q) = (7, 0)$, i.e., $(129, 130, 128)_+$. -/
@[expose]
def step70 (n : ℕ) : ℕ :=
  if 129 ∣ n then n / 129 else (130 * n + 128 * (n % 129)) / 129

/-- Agreement between `(twoPowSumTriplet 7 0 _).step` and `step70`. -/
theorem twoPowSumTriplet_7_0_step_eq (n : ℕ) :
    (twoPowSumTriplet 7 0 (by decide)).step n = step70 n := by
  rw [twoPowSumTriplet_step_eq]
  unfold twoPowSumStep step70
  norm_num

/-- Non-trivial cycle $\Omega(\omega_{7,0})$ of length $630$ starting at $3027584$ for
$(129, 130, 128)_+$. -/
@[expose]
def exceptionalCycle70 : List ℕ :=
  iterateList step70 630 3027584

/-- Definitional unfolding of `exceptionalCycle70`. -/
lemma exceptionalCycle_7_0_def :
    exceptionalCycle70 = iterateList step70 630 3027584 :=
  rfl

/-- The first element of `exceptionalCycle70` is `3027584`. -/
theorem exceptionalCycle_7_0_head? :
    exceptionalCycle70.head? = some 3027584 := by
  rw [exceptionalCycle_7_0_def, iterateList_eq_map_range, List.range_succ_eq_map, List.map_cons]
  rfl

/-- Cycle verification for $\Omega(\omega_{1,0})$ (length $9$). -/
theorem exceptionalCycle_1_0_isCycle :
    (twoPowSumTriplet 1 0 (by decide)).IsCycle exceptionalCycle10.toFinset ∧
      exceptionalCycle10.toFinset.card = 9 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega_{2,1})$ (length $7$). -/
theorem exceptionalCycle_2_1_isCycle :
    (twoPowSumTriplet 2 1 (by decide)).IsCycle exceptionalCycle_2_1.toFinset ∧
      exceptionalCycle_2_1.toFinset.card = 7 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega_{2,2})$ (length $6$). -/
theorem exceptionalCycle_2_2_isCycle :
    (twoPowSumTriplet 2 2 (by decide)).IsCycle exceptionalCycle_2_2.toFinset ∧
      exceptionalCycle_2_2.toFinset.card = 6 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega_{3,0})$ (length $21$). -/
theorem exceptionalCycle_3_0_isCycle :
    (twoPowSumTriplet 3 0 (by decide)).IsCycle exceptionalCycle30.toFinset ∧
      exceptionalCycle30.toFinset.card = 21 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega_{4,0})$ (length $49$). -/
theorem exceptionalCycle_4_0_isCycle :
    (twoPowSumTriplet 4 0 (by decide)).IsCycle exceptionalCycle40.toFinset ∧
      exceptionalCycle40.toFinset.card = 49 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega^{(1)}_{5,2})$ (length $70$). -/
theorem exceptionalCycle1_5_2_isCycle :
    (twoPowSumTriplet 5 2 (by decide)).IsCycle exceptionalCycle1_5_2.toFinset ∧
      exceptionalCycle1_5_2.toFinset.card = 70 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega^{(2)}_{5,2})$ (length $35$). -/
theorem exceptionalCycle2_5_2_isCycle :
    (twoPowSumTriplet 5 2 (by decide)).IsCycle exceptionalCycle2_5_2.toFinset ∧
      exceptionalCycle2_5_2.toFinset.card = 35 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega_{6,2})$ (length $69$). -/
theorem exceptionalCycle_6_2_isCycle :
    (twoPowSumTriplet 6 2 (by decide)).IsCycle exceptionalCycle_6_2.toFinset ∧
      exceptionalCycle_6_2.toFinset.card = 69 :=
  isCycle_of_eq_iterateList _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cycle verification for $\Omega(\omega_{7,0})$ (length $630$). -/
theorem exceptionalCycle_7_0_isCycle :
    (twoPowSumTriplet 7 0 (by decide)).IsCycle exceptionalCycle70.toFinset ∧
      exceptionalCycle70.toFinset.card = 630 := by
  have hfull :
      checkChunks step70 3027584 false (List.replicate 21 30) 3027584 = some 3027584 := by
    decide
  have hearly :
      checkChunks step70 3027584 true (List.replicate 20 30 ++ [29]) (step70 3027584) =
        some 3027584 := by
    decide
  obtain ⟨hper, hmin, -⟩ := checkChunks_spec step70 3027584 false _ 3027584 3027584 hfull
  obtain ⟨-, -, hnoearly⟩ := checkChunks_spec step70 3027584 true _ _ 3027584 hearly
  exact isCycle_of_step_fn (twoPowSumTriplet 7 0 (by decide)) step70 twoPowSumTriplet_7_0_step_eq
    (by decide) (by decide) (hnoearly rfl) hper hmin

/-- The non-trivial cycle $\Omega(\omega_{p,q})$ for $(p, q) \in \mathbb{E} \setminus \{(5, 2)\}$.
-/
@[expose]
def exceptionalCycleOf (p q : ℕ) : Finset ℕ :=
  match p, q with
  | 1, 0 => exceptionalCycle10.toFinset
  | 2, 1 => exceptionalCycle_2_1.toFinset
  | 2, 2 => exceptionalCycle_2_2.toFinset
  | 3, 0 => exceptionalCycle30.toFinset
  | 4, 0 => exceptionalCycle40.toFinset
  | 6, 2 => exceptionalCycle_6_2.toFinset
  | 7, 0 => exceptionalCycle70.toFinset
  | _, _ => ∅

/-- Minimum element $\omega_{p,q}$ of `exceptionalCycleOf p q` for
$(p, q) \in \mathbb{E} \setminus \{(5, 2)\}$. -/
@[expose]
def exceptionalMinOf (p q : ℕ) : ℕ :=
  match p, q with
  | 1, 0 => 14
  | 2, 1 => 74
  | 2, 2 => 67
  | 3, 0 => 280
  | 4, 0 => 1264
  | 6, 2 => 1264
  | 7, 0 => 3027584
  | _, _ => 0

/-- Conjecture 2.1: for all $p \ge q \ge 0$, the triplet
$(2^p + 2^q, 2^p + 2^{q+1}, 2^p)_+$ is strongly admissible, of order $1$ outside
`exceptionalPQSet`, of order $2$ on `exceptionalPQSet \ {(5, 2)}`, and of order $3$ at
$(5, 2)$ (with triplet $(36, 40, 32)_+$ and second cycle minimum $\omega^{(2)}_{5,2} = 87176$). -/
@[expose]
def MainConjecture2p2q : Prop :=
  ∀ (p q : ℕ) (hpq : q ≤ p),
    (twoPowSumTriplet p q hpq).IsStronglyAdmissible ∧
      ((p, q) ∉ exceptionalPQSet →
        (twoPowSumTriplet p q hpq).HasOrder 1 ∧
          (twoPowSumTriplet p q hpq).cycles = {twoPowSumTrivialCycle p q} ∧
          ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (twoPowSumStep p q)^[k] n = 2 ^ (p - q)) ∧
      ((p, q) ∈ exceptionalPQSet →
        ((p, q) ≠ (5, 2) →
          (twoPowSumTriplet p q hpq).HasOrder 2 ∧
            (twoPowSumTriplet p q hpq).cycles =
              {twoPowSumTrivialCycle p q, exceptionalCycleOf p q} ∧
            ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
              (twoPowSumStep p q)^[k] n = 2 ^ (p - q) ∨
                (twoPowSumStep p q)^[k] n = exceptionalMinOf p q) ∧
        ((p, q) = (5, 2) →
          (twoPowSumTriplet p q hpq).HasOrder 3 ∧
            (twoPowSumTriplet p q hpq).cycles =
              {twoPowSumTrivialCycle 5 2, exceptionalCycle1_5_2.toFinset,
                exceptionalCycle2_5_2.toFinset} ∧
            ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
              (twoPowSumStep 5 2)^[k] n = 8 ∨
                (twoPowSumStep 5 2)^[k] n = 76200 ∨
                (twoPowSumStep 5 2)^[k] n = 87176))

/-! ### Example 2.2: Special Parameter Pairs $(0,0)$, $(3,1)$, $(2,0)$, and $(25,0)$ -/

/-- Example 2.2(1): $(p, q) = (0, 0)$ yields the classical Collatz triplet $(2, 3, 1)_+$. -/
theorem twoPowSumTriplet_zero_zero_eq :
    twoPowSumTriplet 0 0 le_rfl = classicalCollatzTriplet := by
  ext <;> rfl

/-- Example 2.2(2): $(p, q) = (3, 1)$ yields the modulo-$10$ triplet $(10, 12, 8)_+$. -/
theorem twoPowSumTriplet_three_one_eq :
    twoPowSumTriplet 3 1 (by decide) = modTenTriplet := by
  ext <;> rfl

/-- Conjecture 2.1 implies Conjecture 1.2 (`ClassicalCollatzTripletConjecture`) at $(0, 0)$. -/
theorem classicalCollatzTripletConjecture_of_mainConjecture2p2q
    (h : MainConjecture2p2q) : ClassicalCollatzTripletConjecture := by
  rcases h 0 0 le_rfl with ⟨hstrong, hnotE, -⟩
  rcases hnotE (by decide) with ⟨hord, hcyc, -⟩
  have htriv : twoPowSumTrivialCycle 0 0 = ({1, 2} : Finset ℕ) := by decide
  rw [twoPowSumTriplet_zero_zero_eq] at hstrong hord hcyc
  rw [htriv] at hcyc
  exact ⟨hstrong, hord, hcyc⟩

/-- Conjecture 2.1 implies Conjecture 1.3 (`ModTenTripletConjecture`) at $(3, 1)$. -/
theorem modTenTripletConjecture_of_mainConjecture2p2q
    (h : MainConjecture2p2q) : ModTenTripletConjecture := by
  rcases h 3 1 (by decide) with ⟨hstrong, hnotE, -⟩
  rcases hnotE (by decide) with ⟨hord, hcyc, -⟩
  have htriv : twoPowSumTrivialCycle 3 1 = ({4, 8, 16, 24, 32, 40} : Finset ℕ) := by decide
  rw [twoPowSumTriplet_three_one_eq] at hstrong hord hcyc
  rw [htriv] at hcyc
  exact ⟨hstrong, hord, hcyc⟩

/-- Example 2.2(3): for $(p, q) = (2, 0)$, the triplet is $(5, 6, 4)_+$ with trivial cycle
$\Omega(4) = \{4, 8, 12, 16, 20\}$ of length $5$. -/
theorem twoPowSumTriplet_two_zero_trivial :
    (twoPowSumTriplet 2 0 (by decide)).d = 5 ∧
      (twoPowSumTriplet 2 0 (by decide)).α = 6 ∧
      (twoPowSumTriplet 2 0 (by decide)).β = 4 ∧
      twoPowSumTrivialCycle 2 0 = ({4, 8, 12, 16, 20} : Finset ℕ) := by
  decide

private def step2_0 (n : ℕ) : ℕ :=
  if 5 ∣ n then n / 5 else (6 * n + 4 * (n % 5)) / 5

private lemma twoPowSumStep_two_zero_eq (n : ℕ) : twoPowSumStep 2 0 n = step2_0 n := by
  unfold twoPowSumStep step2_0
  norm_num

/-- Example 2.2(3): starting from $n = 95$, `twoPowSumStep 2 0` reaches $4$ in $9$ steps. -/
theorem twoPowSumStep_two_zero_iterate_95 : (twoPowSumStep 2 0)^[9] 95 = 4 := by
  have hfn : twoPowSumStep 2 0 = step2_0 := funext twoPowSumStep_two_zero_eq
  rw [hfn, ← stepTail_eq_iterate]
  decide

/-- Example 2.2(3): starting from $n = 83$, `twoPowSumStep 2 0` reaches $4$ in $71$ steps. -/
theorem twoPowSumStep_two_zero_iterate_83 : (twoPowSumStep 2 0)^[71] 83 = 4 := by
  have hfn : twoPowSumStep 2 0 = step2_0 := funext twoPowSumStep_two_zero_eq
  have h35 : stepTail step2_0 35 83 = 1544 := by decide
  rw [hfn, ← stepTail_eq_iterate, show (71 : ℕ) = 35 + 36 by decide, stepTail_add, h35]
  decide

/-- Example 2.2(4): for $(p, q) = (25, 0)$, the triplet is
$(2^{25} + 1, 2^{25} + 2, 2^{25})_+ = (33554433, 33554434, 33554432)_+$ and its trivial cycle
$\Omega(2^{25})$ has length $33554433$, minimum $33554432$, and maximum $1125899940397056$. -/
theorem twoPowSumTriplet_25_zero_facts :
    (twoPowSumTriplet 25 0 (by decide)).d = 33554433 ∧
      (twoPowSumTriplet 25 0 (by decide)).α = 33554434 ∧
      (twoPowSumTriplet 25 0 (by decide)).β = 33554432 ∧
      (twoPowSumTrivialCycle 25 0).card = 33554433 ∧
      (∀ x ∈ twoPowSumTrivialCycle 25 0, 33554432 ≤ x) ∧
      1125899940397056 ∈ twoPowSumTrivialCycle 25 0 ∧
      (∀ x ∈ twoPowSumTrivialCycle 25 0, x ≤ 1125899940397056) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [twoPowSumTrivialCycle_card 25 0 (by decide)]; norm_num
  · intro x hx
    exact le_trans (by norm_num) (twoPowSumTrivialCycle_min_le 25 0 hx)
  · simp only [twoPowSumTrivialCycle, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    exact Or.inr ⟨2 ^ 25 + 1, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  · intro x hx
    simp only [twoPowSumTrivialCycle, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc] at hx
    rcases hx with ⟨j, hj, rfl⟩ | ⟨m, ⟨-, hm⟩, rfl⟩
    · have hj0 : j = 0 := by omega
      subst hj0; norm_num
    · exact le_trans (Nat.mul_le_mul_right _ hm) (by norm_num)

/-! ### 3. The Equal-Exponent Specialization $p = q \ge 0$ -/

/-- The equal-exponent triplet $(2^{p+1}, 3 \cdot 2^p, 2^p)_+$ obtained by setting $p = q \ge 0$
(Subsection 2.3). -/
@[expose]
def equalPowTriplet (p : ℕ) : CollatzTriplet :=
  twoPowSumTriplet p p le_rfl

/-- Explicit parameters $(d_p, \alpha_p, \beta_p)_+ = (2^{p+1}, 3 \cdot 2^p, 2^p)_+$ of
`equalPowTriplet p`. -/
theorem equalPowTriplet_params (p : ℕ) :
    (equalPowTriplet p).d = 2 ^ (p + 1) ∧
      (equalPowTriplet p).α = 3 * 2 ^ p ∧
      (equalPowTriplet p).β = (2 ^ p : ℤ) := by
  dsimp [equalPowTriplet, twoPowSumTriplet]
  refine ⟨?_, ?_, rfl⟩ <;> (rw [pow_succ]; ring)

/-- The simplified step operator $T_p : \mathbb{N} \to \mathbb{N}$ for $p \ge 0$. -/
@[expose]
def equalPowStep (p n : ℕ) : ℕ :=
  if (2 ^ (p + 1)) ∣ n then n / 2 ^ (p + 1)
  else (3 * n + n % 2 ^ (p + 1)) / 2

/-- Agreement between `(equalPowTriplet p).step` and `equalPowStep p`. -/
theorem equalPowTriplet_step_eq (p n : ℕ) :
    (equalPowTriplet p).step n = equalPowStep p n := by
  dsimp [equalPowTriplet, equalPowStep]
  rw [twoPowSumTriplet_step_eq]
  have hd_eq : 2 ^ p + 2 ^ p = 2 ^ (p + 1) := by rw [pow_succ]; ring
  by_cases hd : (2 ^ (p + 1)) ∣ n
  · have hd' : (2 ^ p + 2 ^ p) ∣ n := by rwa [hd_eq]
    rw [twoPowSumStep, ite_eq_left hd', ite_eq_left hd, hd_eq]
  · have hnd' : ¬ (2 ^ p + 2 ^ p) ∣ n := by rwa [hd_eq]
    rw [twoPowSumStep_eq_reduced p p le_rfl hnd', ite_eq_right hd, hd_eq, Nat.sub_self]
    norm_num

/-- Residue-class case split of `equalPowStep 1` modulo $4$. -/
theorem equalPowStep_one_cases (n : ℕ) :
    equalPowStep 1 n =
      if n % 4 = 0 then n / 4
      else if n % 4 = 1 then (3 * n + 1) / 2
      else if n % 4 = 2 then (3 * n + 2) / 2
      else (3 * n + 3) / 2 := by
  dsimp [equalPowStep]
  by_cases hd : 4 ∣ n
  · have hm : n % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
    simp only [ite_eq_left hd, ite_eq_left hm]
  · have hm : n % 4 ≠ 0 := fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
    simp only [ite_eq_right hd, ite_eq_right hm]
    split_ifs <;> omega

/-- The trivial cycle $\Omega(1) = \{1, 2, 4, \dots, 2^{p+1}\}$ of length $p + 2$ for
`equalPowTriplet p`. -/
@[expose]
def equalPowTrivialCycle (p : ℕ) : Finset ℕ :=
  (Finset.range (p + 2)).image (fun j ↦ 2 ^ j)

/-- Identification of `twoPowSumTrivialCycle p p` with `equalPowTrivialCycle p`. -/
theorem twoPowSumTrivialCycle_diag_eq (p : ℕ) :
    twoPowSumTrivialCycle p p = equalPowTrivialCycle p := by
  ext x
  simp only [twoPowSumTrivialCycle, equalPowTrivialCycle, Nat.sub_self, pow_zero, mul_one,
    Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact ⟨j, by omega, rfl⟩
    · have hm_cases : m = 1 ∨ m = 2 := by omega
      rcases hm_cases with rfl | rfl
      · exact ⟨p, by omega, by simp⟩
      · exact ⟨p + 1, by omega, by rw [pow_succ]; ring⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases hjp : j ≤ p
    · exact Or.inl ⟨j, by omega, rfl⟩
    · have hjeq : j = p + 1 := by omega
      subst hjeq
      exact Or.inr ⟨2, ⟨by decide, by omega⟩, by rw [pow_succ]; ring⟩

/-- Conjecture 2.2: for all $p \neq 2$, the triplet
$(2^{p+1}, 3 \cdot 2^p, 2^p)_+$ is strongly admissible of order $1$ with unique cycle
$\Omega(1) = \{1, 2, \dots, 2^{p+1}\}$; for $p = 2$, $(8, 12, 4)_+$ is strongly admissible of
order $2$ with cycles $\{1, 2, 4, 8\}$ and $\{67, 102, 156, 236, 356, 536\}$. -/
@[expose]
def MainConjecture2p : Prop :=
  (∀ p : ℕ, p ≠ 2 →
    (equalPowTriplet p).IsStronglyAdmissible ∧
      (equalPowTriplet p).HasOrder 1 ∧
      (equalPowTriplet p).cycles = {equalPowTrivialCycle p} ∧
      ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (equalPowStep p)^[k] n = 1) ∧
  ((equalPowTriplet 2).IsStronglyAdmissible ∧
    (equalPowTriplet 2).HasOrder 2 ∧
    (equalPowTriplet 2).cycles = {equalPowTrivialCycle 2, exceptionalCycle_2_2.toFinset} ∧
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (equalPowStep 2)^[k] n = 1 ∨ (equalPowStep 2)^[k] n = 67)

private lemma diag_mem_exceptionalPQSet_iff (p : ℕ) :
    (p, p) ∈ exceptionalPQSet ↔ p = 2 := by
  simp only [exceptionalPQSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Conjecture 2.1 (`MainConjecture2p2q`) implies Conjecture 2.2 (`MainConjecture2p`). -/
theorem mainConjecture2p_of_mainConjecture2p2q
    (h : MainConjecture2p2q) : MainConjecture2p := by
  have hstep_eq : ∀ p : ℕ, twoPowSumStep p p = equalPowStep p := by
    intro p; ext n
    rw [← twoPowSumTriplet_step_eq p p le_rfl n, ← equalPowTriplet_step_eq p n]
    rfl
  constructor
  · intro p hp2
    rcases h p p le_rfl with ⟨hstrong, hnotE, -⟩
    have hnot : (p, p) ∉ exceptionalPQSet := by
      rw [diag_mem_exceptionalPQSet_iff]; exact hp2
    rcases hnotE hnot with ⟨hord, hcyc, hreach⟩
    rw [twoPowSumTrivialCycle_diag_eq] at hcyc
    rw [Nat.sub_self, pow_zero, hstep_eq] at hreach
    exact ⟨hstrong, hord, hcyc, hreach⟩
  · rcases h 2 2 le_rfl with ⟨hstrong, -, hinE⟩
    rcases hinE (by decide) with ⟨hne52, -⟩
    rcases hne52 (by decide) with ⟨hord, hcyc, hreach⟩
    rw [twoPowSumTrivialCycle_diag_eq] at hcyc
    rw [Nat.sub_self, pow_zero, hstep_eq] at hreach
    change (equalPowTriplet 2).cycles = _ at hcyc
    refine ⟨hstrong, hord, ?_, hreach⟩
    simpa [exceptionalCycleOf] using hcyc

/-- Example 2.3: for $p = 1$, `equalPowTriplet 1` is $(4, 6, 2)_+$ with trivial cycle
$\Omega(1) = \{1, 2, 4\}$. -/
theorem equalPowTriplet_one_trivial :
    (equalPowTriplet 1).d = 4 ∧
      (equalPowTriplet 1).α = 6 ∧
      (equalPowTriplet 1).β = 2 ∧
      equalPowTrivialCycle 1 = ({1, 2, 4} : Finset ℕ) ∧
      (equalPowTriplet 1).IsCycle ({1, 2, 4} : Finset ℕ) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have htriv : ({1, 2, 4} : Finset ℕ) = twoPowSumTrivialCycle 1 1 := by decide
  rw [htriv]
  exact twoPowSumTriplet_isCycle_trivial 1 1 le_rfl

end Papers.arxiv_2601_06208
