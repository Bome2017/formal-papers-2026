module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.OrderFinding
public import Papers.arxiv_2601_02518.OrderOddification

/-!
# End-to-End Diffusion-Assisted Factoring Algorithm

Formalization of Section 5 of Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez
(`arXiv:2601.02518v1`): combines the initial gcd check, deterministic early dyadic repetition
extraction, dyadic oddification $b = a^{2^M}$, diffusion order estimation via
`round (1 / dyadicHeatKernel N b n 1)`, and order lifting to extract a nontrivial divisor of an odd
composite modulus $N$ with $m \ge 2$ distinct prime factors. Establishes unconditional soundness,
the single-trial success probability lower bound $p(m) = 1 - (m + 1) / 2^m$, and independent-trial
amplification $(1 - p(m))^k \le (3/4)^k$.

## Main declarations

- `Papers.arxiv_2601_02518.findLeastPowTwoExp`,
  `Papers.arxiv_2601_02518.extractDyadicRepetition`,
  `Papers.arxiv_2601_02518.earlyCollisionStep`: deterministic early dyadic repetition extraction
  and nontrivial square-root divisor test.
- `Papers.arxiv_2601_02518.diffusionOrderEstimate`,
  `Papers.arxiv_2601_02518.diffusionOrderEstimate_eq_orderOf`,
  `Papers.arxiv_2601_02518.liftOrderAndFactorStep`: diffusion order estimator and order-lifting
  factor extraction.
- `Papers.arxiv_2601_02518.diffusionFactorTrial`,
  `Papers.arxiv_2601_02518.diffusionFactorTrial_sound`,
  `Papers.arxiv_2601_02518.prob_diffusionFactorTrial_success_ge`,
  `Papers.arxiv_2601_02518.prob_diffusionFactorTrial_nontrivial_factor_ge`,
  `Papers.arxiv_2601_02518.prob_diffusionFactorTrial_failure_pow_le`: full single-trial
  algorithm, unconditional soundness, single-trial success probability bound $p(m)$, and
  multi-trial amplification bound.

## Source correspondence

Corresponds to Section 5 of `main_Jan1_PH_final.tex`
(`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

/-! ### Deterministic early dyadic repetition extraction -/

/-- Deterministically find the least exponent `s ≤ bound` with `u ^ (2 ^ s * q) = 1`, assuming
`u ^ (2 ^ bound * q) = 1`. -/
def findLeastPowTwoExp {N : ℕ} (u : (ZMod N)ˣ) (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let s := findLeastPowTwoExp u q k
    if u ^ (2 ^ s * q) = 1 then s else k + 1

@[simp]
lemma findLeastPowTwoExp_zero {N : ℕ} (u : (ZMod N)ˣ) (q : ℕ) :
    findLeastPowTwoExp u q 0 = 0 := by
  unfold findLeastPowTwoExp; rfl

/-- Step recursion for `findLeastPowTwoExp`. -/
lemma findLeastPowTwoExp_succ {N : ℕ} (u : (ZMod N)ˣ) (q k : ℕ) :
    findLeastPowTwoExp u q (k + 1) =
      if u ^ (2 ^ findLeastPowTwoExp u q k * q) = 1 then findLeastPowTwoExp u q k else k + 1 := by
  conv_lhs => unfold findLeastPowTwoExp

/-- Specification of `findLeastPowTwoExp`: whenever `u ^ (2 ^ bound * q) = 1`, it returns the
unique minimal exponent `s ≤ bound` satisfying `u ^ (2 ^ s * q) = 1`. -/
theorem findLeastPowTwoExp_spec {N : ℕ} (u : (ZMod N)ˣ) (q : ℕ) :
    ∀ bound : ℕ, u ^ (2 ^ bound * q) = 1 →
      let s := findLeastPowTwoExp u q bound
      s ≤ bound ∧ u ^ (2 ^ s * q) = 1 ∧ ∀ s' < s, u ^ (2 ^ s' * q) ≠ 1
  | 0, h0 => ⟨le_rfl, h0, fun s' hs' ↦ (Nat.not_lt_zero s' hs').elim⟩
  | k + 1, hsucc => by
    dsimp only [findLeastPowTwoExp]
    by_cases hk : u ^ (2 ^ k * q) = 1
    · obtain ⟨hs_le, hs_eq, hs_min⟩ := findLeastPowTwoExp_spec u q k hk
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hs_eq).elim]
      exact ⟨hs_le.trans (Nat.le_succ k), hs_eq, hs_min⟩
    · have hnot_le : ∀ s' ≤ k, u ^ (2 ^ s' * q) ≠ 1 := fun s' hs' heq ↦ hk <| by
        have hsplit : 2 ^ k * q = 2 ^ s' * q * 2 ^ (k - s') := by
          calc 2 ^ k * q = 2 ^ (s' + (k - s')) * q := by rw [Nat.add_sub_cancel' hs']
            _ = 2 ^ s' * q * 2 ^ (k - s') := by rw [pow_add]; ring
        rw [hsplit, pow_mul, heq, one_pow]
      have hle_k : findLeastPowTwoExp u q k ≤ k := by
        clear hk hsucc hnot_le
        induction k with
        | zero => exact le_rfl
        | succ m ih =>
          dsimp only [findLeastPowTwoExp]
          split_ifs
          · exact ih.trans (Nat.le_succ m)
          · exact le_rfl
      rw [ite_eq_right_iff.mpr fun heq ↦ (hnot_le _ hle_k heq).elim]
      exact ⟨le_rfl, hsucc, fun s' hs' ↦ hnot_le s' (Nat.lt_succ_iff.mp hs')⟩

/-- Deterministically inspect the dyadic powers $u^{\pm 2^t}$ for
$0 \le t \le M = \mathrm{dyadicBound}(N)$ and, if a repetition $u^{2^t} = u^{\pm 2^{t'}}$
($t' < t \le M$) exists, extract an odd integer $q$ and the least $s \le t'$ such that
$u^{2^s q} = 1$. -/
def extractDyadicRepetition {N : ℕ} (u : (ZMod N)ˣ) : Option (ℕ × ℕ) :=
  (List.range (dyadicBound N + 1)).findSome? fun t ↦
    (List.range t).findSome? fun t' ↦
      if u ^ (2 ^ t) = u ^ (2 ^ t') then
        let q := 2 ^ (t - t') - 1
        some (q, findLeastPowTwoExp u q t')
      else if u ^ (2 ^ t) = (u ^ (2 ^ t'))⁻¹ then
        let q := 2 ^ (t - t') + 1
        some (q, findLeastPowTwoExp u q t')
      else
        none

/-- Unfolding lemma for `extractDyadicRepetition`. -/
lemma extractDyadicRepetition_def {N : ℕ} (u : (ZMod N)ˣ) :
    extractDyadicRepetition u =
      (List.range (dyadicBound N + 1)).findSome? fun t ↦
        (List.range t).findSome? fun t' ↦
          if u ^ (2 ^ t) = u ^ (2 ^ t') then
            let q := 2 ^ (t - t') - 1
            some (q, findLeastPowTwoExp u q t')
          else if u ^ (2 ^ t) = (u ^ (2 ^ t'))⁻¹ then
            let q := 2 ^ (t - t') + 1
            some (q, findLeastPowTwoExp u q t')
          else
            none := by
  unfold extractDyadicRepetition; rfl

/-- Whenever `extractDyadicRepetition u = some (q, s)`, the extracted pair consists of an odd
integer `q` and the minimal exponent `s ≤ dyadicBound N` satisfying `u ^ (2 ^ s * q) = 1`. -/
theorem extractDyadicRepetition_spec {N : ℕ} {u : (ZMod N)ˣ} {q s : ℕ}
    (h : extractDyadicRepetition u = some (q, s)) :
    Odd q ∧ s ≤ dyadicBound N ∧ u ^ (2 ^ s * q) = 1 ∧ ∀ s' < s, u ^ (2 ^ s' * q) ≠ 1 := by
  rw [extractDyadicRepetition_def] at h
  obtain ⟨t, ht_mem, ht_eq⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨t', ht'_mem, ht'_eq⟩ := List.exists_of_findSome?_eq_some ht_eq
  rw [List.mem_range, Nat.lt_succ_iff] at ht_mem
  rw [List.mem_range] at ht'_mem
  rcases even_iff_two_dvd.mp
      (even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.sub_pos_of_lt ht'_mem).ne'))
    with ⟨k, hk⟩
  split_ifs at ht'_eq with hsame hinv
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht'_eq)
    have hpos : 0 < 2 ^ (t - t') := pow_pos (by decide : 0 < 2) _
    have hq_odd : Odd (2 ^ (t - t') - 1) := ⟨k - 1, by omega⟩
    have hpow_one : u ^ (2 ^ t' * (2 ^ (t - t') - 1)) = 1 := by
      have hexp : 2 ^ t' * (2 ^ (t - t') - 1) + 2 ^ t' = 2 ^ t := by
        calc 2 ^ t' * (2 ^ (t - t') - 1) + 2 ^ t'
            = 2 ^ t' * (2 ^ (t - t') - 1 + 1) := by ring
          _ = 2 ^ t' * 2 ^ (t - t') := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 ^ t := by rw [← pow_add, Nat.add_sub_cancel' ht'_mem.le]
      exact mul_right_cancel (by rw [← pow_add, hexp, one_mul, hsame])
    obtain ⟨hs_le, hs_eq, hs_min⟩ := findLeastPowTwoExp_spec u (2 ^ (t - t') - 1) t' hpow_one
    exact ⟨hq_odd, hs_le.trans (ht'_mem.le.trans ht_mem), hs_eq, hs_min⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht'_eq)
    have hq_odd : Odd (2 ^ (t - t') + 1) := ⟨k, by omega⟩
    have hpow_one : u ^ (2 ^ t' * (2 ^ (t - t') + 1)) = 1 := by
      have hexp : 2 ^ t' * (2 ^ (t - t') + 1) = 2 ^ t + 2 ^ t' := by
        calc 2 ^ t' * (2 ^ (t - t') + 1) = 2 ^ t' * 2 ^ (t - t') + 2 ^ t' := by ring
          _ = 2 ^ t + 2 ^ t' := by rw [← pow_add, Nat.add_sub_cancel' ht'_mem.le]
      rw [hexp, pow_add, hinv, inv_mul_cancel]
    obtain ⟨hs_le, hs_eq, hs_min⟩ := findLeastPowTwoExp_spec u (2 ^ (t - t') + 1) t' hpow_one
    exact ⟨hq_odd, hs_le.trans (ht'_mem.le.trans ht_mem), hs_eq, hs_min⟩

/-- `extractDyadicRepetition u` succeeds if and only if there is a repetition
$u^{2^t} = u^{\pm 2^{t'}}$ with $0 \le t' < t \le \mathrm{dyadicBound}(N)$. -/
theorem extractDyadicRepetition_isSome_iff {N : ℕ} (u : (ZMod N)ˣ) :
    (extractDyadicRepetition u).isSome ↔
      ∃ t' t : ℕ, t' < t ∧ t ≤ dyadicBound N ∧
        (u ^ (2 ^ t) = u ^ (2 ^ t') ∨ u ^ (2 ^ t) = (u ^ (2 ^ t'))⁻¹) := by
  rw [extractDyadicRepetition_def, List.findSome?_isSome_iff]
  constructor
  · rintro ⟨t, ht_mem, ht_some⟩
    rw [List.findSome?_isSome_iff] at ht_some
    obtain ⟨t', ht'_mem, ht'_some⟩ := ht_some
    rw [List.mem_range, Nat.lt_succ_iff] at ht_mem
    rw [List.mem_range] at ht'_mem
    refine ⟨t', t, ht'_mem, ht_mem, ?_⟩
    by_cases h1 : u ^ (2 ^ t) = u ^ (2 ^ t')
    · exact Or.inl h1
    · by_cases h2 : u ^ (2 ^ t) = (u ^ (2 ^ t'))⁻¹
      · exact Or.inr h2
      · simp [h1, h2] at ht'_some
  · rintro ⟨t', t, hlt, ht, hrep⟩
    refine ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), ?_⟩
    rw [List.findSome?_isSome_iff]
    refine ⟨t', List.mem_range.mpr hlt, ?_⟩
    rcases hrep with h1 | h2
    · simp [h1]
    · by_cases h1 : u ^ (2 ^ t) = u ^ (2 ^ t')
      · simp [h1]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
        rfl

/-- Early collision branch (Step 3 of the diffusion-assisted factoring algorithm): if a dyadic
repetition yields odd `q` and minimal `s > 0` with `u ^ (2 ^ s * q) = 1`, compute
`x = u ^ (2 ^ (s - 1) * q)` and return `d = gcd(x.val - 1, N)` when `1 < d < N`. -/
def earlyCollisionStep (N : ℕ) (u : (ZMod N)ˣ) : Option ℕ :=
  match extractDyadicRepetition u with
  | none => none
  | some (q, s) =>
    if 0 < s then
      let x := u ^ (2 ^ (s - 1) * q)
      let d := Nat.gcd ((x : ZMod N).val - 1) N
      if 1 < d ∧ d < N then some d else none
    else
      none

/-- Unfolding lemma for `earlyCollisionStep`. -/
lemma earlyCollisionStep_def (N : ℕ) (u : (ZMod N)ˣ) :
    earlyCollisionStep N u =
      match extractDyadicRepetition u with
      | none => none
      | some (q, s) =>
        if 0 < s then
          let x := u ^ (2 ^ (s - 1) * q)
          let d := Nat.gcd ((x : ZMod N).val - 1) N
          if 1 < d ∧ d < N then some d else none
        else
          none := by
  unfold earlyCollisionStep; rfl

/-- Every divisor returned by `earlyCollisionStep` is a nontrivial divisor of `N`. -/
theorem earlyCollisionStep_sound {N d : ℕ} {u : (ZMod N)ˣ}
    (h : earlyCollisionStep N u = some d) : 1 < d ∧ d < N ∧ d ∣ N := by
  rw [earlyCollisionStep_def] at h
  cases hex : extractDyadicRepetition u with
  | none => simp [hex] at h
  | some qs =>
    rcases qs with ⟨q, s⟩
    simp only [hex] at h
    split_ifs at h with hs hd
    obtain rfl := Option.some.inj h
    exact ⟨hd.1, hd.2, Nat.gcd_dvd_right _ _⟩

/-- For an odd modulus `N ≥ 2` and a unit `u` satisfying `IsGoodParity`, whenever a dyadic
repetition occurs, `earlyCollisionStep N u` already extracts a nontrivial divisor of `N`. -/
theorem earlyCollisionStep_isSome_of_isGoodParity {N : ℕ} (hN : Odd N) (hN2 : 2 ≤ N)
    {u : (ZMod N)ˣ} (hgood : IsGoodParity (parityVec (odd_ne_zero hN) u))
    (hrep : (extractDyadicRepetition u).isSome) :
    (earlyCollisionStep N u).isSome := by
  rcases Option.isSome_iff_exists.mp hrep with ⟨⟨q, s⟩, hqs⟩
  obtain ⟨hq, _, hs_eq, hs_min⟩ := extractDyadicRepetition_spec hqs
  obtain ⟨hs_pos, hx2, hx1, hxneg⟩ := nontrivial_sqrt_of_isGoodParity hN hgood hq hs_eq hs_min
  obtain ⟨hd1, hdN, _⟩ := nontrivial_gcd_of_nontrivial_sqrt hN2 hx2 hx1 hxneg
  rw [earlyCollisionStep_def, hqs]
  simp only [hs_pos, ↓reduceIte, hd1, hdN, and_self, Option.isSome_some]

/-! ### Diffusion order estimation and order-lifting step -/

/-- Diffusion order estimator (Step 5): rounds the reciprocal of the discrete-time heat kernel
at the identity to a natural number, `round (1 / dyadicHeatKernel N b n 1)`. -/
noncomputable def diffusionOrderEstimate (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (n : ℕ) : ℕ :=
  (round (1 / dyadicHeatKernel N b n 1)).toNat

/-- Unfolding lemma for `diffusionOrderEstimate`. -/
lemma diffusionOrderEstimate_def (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (n : ℕ) :
    diffusionOrderEstimate N b n = (round (1 / dyadicHeatKernel N b n 1)).toNat := by
  unfold diffusionOrderEstimate; rfl

/-- Whenever `1 < N` and the diffusion step count satisfies
$n \ge 4 (M + 1) (\log_2 N + 2)$ with $M = \mathrm{dyadicBound}(N)$, the diffusion order
estimator recovers the exact multiplicative order `orderOf b`. -/
theorem diffusionOrderEstimate_eq_orderOf {N : ℕ} (hN : 1 < N) [NeZero N] (b : (ZMod N)ˣ) {n : ℕ}
    (hn : 4 * ((dyadicBound N : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) :
    diffusionOrderEstimate N b n = orderOf b := by
  have hn' : 4 * (((Nat.log 2 N + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ) := by
    simpa [dyadicBound_def] using hn
  rw [diffusionOrderEstimate_def,
    round_inv_dyadicHeatKernel_one_eq_orderOf_of_step_bound hN b hn', Int.toNat_natCast]

/-- Oddification, diffusion order finding, and order-lifting factor extraction (Steps 4--6 of the
diffusion-assisted factoring algorithm). -/
noncomputable def liftOrderAndFactorStep (N : ℕ) [NeZero N] (n : ℕ) (u : (ZMod N)ˣ) : Option ℕ :=
  let b := u ^ (2 ^ dyadicBound N)
  let r_b := diffusionOrderEstimate N b n
  match (List.range (dyadicBound N + 1)).find? (fun k ↦ decide (u ^ (2 ^ k * r_b) = 1)) with
  | none => none
  | some k =>
    let r_a := 2 ^ k * r_b
    if r_a % 2 = 0 then
      let x := u ^ (r_a / 2)
      let d := Nat.gcd ((x : ZMod N).val - 1) N
      if 1 < d ∧ d < N then some d else none
    else
      none

/-- Unfolding lemma for `liftOrderAndFactorStep`. -/
lemma liftOrderAndFactorStep_def (N : ℕ) [NeZero N] (n : ℕ) (u : (ZMod N)ˣ) :
    liftOrderAndFactorStep N n u =
      let b := u ^ (2 ^ dyadicBound N)
      let r_b := diffusionOrderEstimate N b n
      match (List.range (dyadicBound N + 1)).find? (fun k ↦ decide (u ^ (2 ^ k * r_b) = 1)) with
      | none => none
      | some k =>
        let r_a := 2 ^ k * r_b
        if r_a % 2 = 0 then
          let x := u ^ (r_a / 2)
          let d := Nat.gcd ((x : ZMod N).val - 1) N
          if 1 < d ∧ d < N then some d else none
        else
          none := by
  unfold liftOrderAndFactorStep; rfl

/-- Every divisor returned by `liftOrderAndFactorStep` is a nontrivial divisor of `N`. -/
theorem liftOrderAndFactorStep_sound {N n d : ℕ} [NeZero N] {u : (ZMod N)ˣ}
    (h : liftOrderAndFactorStep N n u = some d) : 1 < d ∧ d < N ∧ d ∣ N := by
  rw [liftOrderAndFactorStep_def] at h
  dsimp only at h
  cases hfind : (List.range (dyadicBound N + 1)).find?
      (fun k ↦ decide (u ^ (2 ^ k * diffusionOrderEstimate N (u ^ (2 ^ dyadicBound N)) n) = 1))
    with
  | none => simp [hfind] at h
  | some k =>
    simp only [hfind] at h
    split_ifs at h with hev hd
    obtain rfl := Option.some.inj h
    exact ⟨hd.1, hd.2, Nat.gcd_dvd_right _ _⟩

private lemma find?_range_eq_some_of_least {m k₀ : ℕ} (p : ℕ → Bool)
    (hk₀_lt : k₀ < m) (hp : p k₀ = true) (hmin : ∀ k' < k₀, p k' = false) :
    (List.range m).find? p = some k₀ := by
  have hmem : k₀ ∈ List.range m := List.mem_range.mpr hk₀_lt
  obtain ⟨k, hfind⟩ : ∃ k, (List.range m).find? p = some k :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨k₀, hmem, hp⟩)
  obtain ⟨_, i, hi_lt, hi_eq, hi_prev⟩ := List.find?_eq_some_iff_getElem.mp hfind
  have hk_true : p k = true := List.find?_some hfind
  have hir : i = k := by simpa [List.getElem_range] using hi_eq
  subst hir
  have hle : k₀ ≤ i := by
    by_contra hlt
    have hfalse := hmin i (Nat.lt_of_not_ge hlt)
    rw [hk_true] at hfalse
    exact Bool.noConfusion hfalse
  have hge : i ≤ k₀ := by
    by_contra hlt
    have hk₀_false := hi_prev k₀ (Nat.lt_of_not_ge hlt)
    rw [List.getElem_range, hp] at hk₀_false
    exact Bool.noConfusion hk₀_false
  rw [hfind, Nat.le_antisymm hge hle]

/-- For an odd modulus `N > 1`, diffusion step count `n ≥ 4 (M + 1) (log₂ N + 2)`, and a unit
`u` satisfying `IsGoodParity`, the diffusion order-lifting step returns a nontrivial divisor. -/
theorem liftOrderAndFactorStep_isSome_of_isGoodParity {N n : ℕ} (hN : Odd N) (hN_gt : 1 < N)
    [NeZero N]
    (hn : 4 * ((dyadicBound N : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ))
    {u : (ZMod N)ˣ} (hgood : IsGoodParity (parityVec (odd_ne_zero hN) u)) :
    (liftOrderAndFactorStep N n u).isSome := by
  set b := u ^ (2 ^ dyadicBound N)
  have hrb : diffusionOrderEstimate N b n = orderOf b :=
    diffusionOrderEstimate_eq_orderOf hN_gt b hn
  obtain ⟨hodd, k₀, ⟨hk₀_le, hk₀_eq, hk₀_min, _⟩, _⟩ :=
    orderOf_eq_two_pow_mul_oddified hN_gt u
  have hfind :
      (List.range (dyadicBound N + 1)).find? (fun k ↦ decide (u ^ (2 ^ k * orderOf b) = 1)) =
        some k₀ :=
    find?_range_eq_some_of_least _ (Nat.lt_succ_of_le hk₀_le)
      (decide_eq_true hk₀_eq) (fun k' hk' ↦ decide_eq_false (hk₀_min k' hk'))
  obtain ⟨hk₀_pos, hx2, hx1, hxneg⟩ :=
    nontrivial_sqrt_of_isGoodParity hN hgood hodd hk₀_eq hk₀_min
  have h2pow : 2 ^ k₀ = 2 * 2 ^ (k₀ - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk₀_pos]
  have heven : 2 ^ k₀ * orderOf b % 2 = 0 := by
    rw [h2pow, mul_assoc, Nat.mul_mod_right]
  have hhalf : 2 ^ k₀ * orderOf b / 2 = 2 ^ (k₀ - 1) * orderOf b := by
    rw [h2pow, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  obtain ⟨hd1, hdN, _⟩ := nontrivial_gcd_of_nontrivial_sqrt hN_gt hx2 hx1 hxneg
  have hd1' : 1 < Nat.gcd ((u ^ (2 ^ (k₀ - 1) * orderOf b) : (ZMod N)ˣ).val.val - 1) N := hd1
  have hdN' : Nat.gcd ((u ^ (2 ^ (k₀ - 1) * orderOf b) : (ZMod N)ˣ).val.val - 1) N < N := hdN
  rw [liftOrderAndFactorStep_def]
  change (match (List.range (dyadicBound N + 1)).find?
      (fun k ↦ decide (u ^ (2 ^ k * diffusionOrderEstimate N b n) = 1)) with
    | none => none
    | some k =>
      let r_a := 2 ^ k * diffusionOrderEstimate N b n
      if r_a % 2 = 0 then
        let x := u ^ (r_a / 2)
        let d := Nat.gcd ((x : ZMod N).val - 1) N
        if 1 < d ∧ d < N then some d else none
      else none).isSome
  rw [hrb, hfind]
  simp only [heven, ↓reduceIte, hhalf, hd1', hdN', and_self, Option.isSome_some]

/-! ### Full single-trial factoring algorithm, soundness, and probability bounds -/

/-- Single trial of the diffusion-assisted factoring algorithm for modulus `N`, diffusion step
count `n`, and candidate `a ∈ {1, ..., N - 1}`:
1. Return `gcd(a, N)` if `1 < gcd(a, N) < N`.
2. Otherwise, if `Nat.Coprime a N`, form the unit `u = ZMod.unitOfCoprime a hcop`, attempt early
   dyadic repetition extraction (`earlyCollisionStep`), and if that returns `none`, perform
   oddification, diffusion order estimation `round (1 / dyadicHeatKernel N b n 1)`, and order
   lifting (`liftOrderAndFactorStep`). -/
noncomputable def diffusionFactorTrial (N : ℕ) [NeZero N] (n a : ℕ) : Option ℕ :=
  let d₁ := Nat.gcd a N
  if 1 < d₁ ∧ d₁ < N then
    some d₁
  else if hcop : Nat.Coprime a N then
    let u : (ZMod N)ˣ := ZMod.unitOfCoprime a hcop
    match earlyCollisionStep N u with
    | some d => some d
    | none => liftOrderAndFactorStep N n u
  else
    none

/-- Unfolding lemma for `diffusionFactorTrial`. -/
lemma diffusionFactorTrial_def (N : ℕ) [NeZero N] (n a : ℕ) :
    diffusionFactorTrial N n a =
      let d₁ := Nat.gcd a N
      if 1 < d₁ ∧ d₁ < N then
        some d₁
      else if hcop : Nat.Coprime a N then
        let u : (ZMod N)ˣ := ZMod.unitOfCoprime a hcop
        match earlyCollisionStep N u with
        | some d => some d
        | none => liftOrderAndFactorStep N n u
      else
        none := by
  unfold diffusionFactorTrial; rfl

/-- Unconditional soundness of `diffusionFactorTrial`: whenever a trial returns `some d`, `d` is
a nontrivial divisor of `N` (`1 < d ∧ d < N ∧ d ∣ N`). -/
theorem diffusionFactorTrial_sound {N n a d : ℕ} [NeZero N]
    (h : diffusionFactorTrial N n a = some d) : 1 < d ∧ d < N ∧ d ∣ N := by
  rw [diffusionFactorTrial_def] at h
  dsimp only at h
  split_ifs at h with hd₁ hcop
  · obtain rfl := Option.some.inj h
    exact ⟨hd₁.1, hd₁.2, Nat.gcd_dvd_right a N⟩
  · cases hearly : earlyCollisionStep N (ZMod.unitOfCoprime a hcop) with
    | some d₀ =>
      simp only [hearly] at h
      obtain rfl := Option.some.inj h
      exact earlyCollisionStep_sound hearly
    | none =>
      simp only [hearly] at h
      exact liftOrderAndFactorStep_sound h

/-- Any candidate `a` with `1 ≤ a < N` that is not coprime to `N` immediately succeeds in Step 1
of `diffusionFactorTrial` by returning `some (Nat.gcd a N)`. -/
theorem diffusionFactorTrial_of_not_coprime {N n a : ℕ} [NeZero N]
    (ha1 : 1 ≤ a) (haN : a < N) (hnot : ¬ Nat.Coprime a N) :
    diffusionFactorTrial N n a = some (Nat.gcd a N) := by
  have hgcd_pos : 0 < Nat.gcd a N := Nat.gcd_pos_of_pos_left N (by omega)
  have hgcd_ne1 : Nat.gcd a N ≠ 1 := hnot
  have hgcd_le : Nat.gcd a N ≤ a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a N)
  have hcond : 1 < Nat.gcd a N ∧ Nat.gcd a N < N := ⟨by omega, lt_of_le_of_lt hgcd_le haN⟩
  rw [diffusionFactorTrial_def]
  simp only [hcond, and_self, ↓reduceIte]

/-- Any candidate `a` coprime to an odd modulus `N > 1` whose unit projection satisfies
`IsGoodParity` succeeds in `diffusionFactorTrial` whenever
`n ≥ 4 * (dyadicBound N + 1) * (log₂ N + 2)`. -/
theorem diffusionFactorTrial_isSome_of_isGoodParity {N n a : ℕ} (hN : Odd N) (hN_gt : 1 < N)
    [NeZero N]
    (hn : 4 * ((dyadicBound N : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ))
    (hcop : Nat.Coprime a N)
    (hgood : IsGoodParity (parityVec (odd_ne_zero hN) (ZMod.unitOfCoprime a hcop))) :
    (diffusionFactorTrial N n a).isSome := by
  rw [diffusionFactorTrial_def]
  dsimp only
  have hgcd1 : Nat.gcd a N = 1 := hcop
  have hnot_cond : ¬ (1 < Nat.gcd a N ∧ Nat.gcd a N < N) := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot_cond h).elim]
  split_ifs
  cases hearly : earlyCollisionStep N (ZMod.unitOfCoprime a hcop) with
  | some d => rfl
  | none => exact liftOrderAndFactorStep_isSome_of_isGoodParity hN hN_gt hn hgood

private lemma one_lt_of_odd_two_le_primeFactors {N : ℕ} (hN : Odd N)
    (hm : 2 ≤ N.primeFactors.card) : 1 < N := by
  have hN0 : N ≠ 0 := odd_ne_zero hN
  by_contra hle
  have hN1 : N = 1 := by omega
  subst hN1
  simp at hm

private lemma card_coprime_Icc_eq_card_units {N : ℕ} (hN_gt : 1 < N) [NeZero N] :
    ((Finset.Icc 1 (N - 1)).filter (fun a ↦ Nat.Coprime a N)).card =
      Fintype.card (ZMod N)ˣ := by
  refine Finset.card_bij (fun a ha ↦ ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ heq
    have ha₁_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1
    have ha₂_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1
    have hval : ((a₁ : ZMod N)).val = ((a₂ : ZMod N)).val := by
      simpa using congrArg (fun u : (ZMod N)ˣ ↦ (u : ZMod N).val) heq
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  · intro u _
    have hval_lt : (u : ZMod N).val < N := ZMod.val_lt (u : ZMod N)
    have hval_ne0 : (u : ZMod N).val ≠ 0 := fun h0 ↦ by
      have hu0 : (u : ZMod N) = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod N), h0, Nat.cast_zero]
      have h10 : (1 : ZMod N) = 0 := by
        calc (1 : ZMod N) = (u : ZMod N) * (u⁻¹ : (ZMod N)ˣ) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = 0 := by rw [hu0, zero_mul]
      have hN1 : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h10)
      have := Nat.le_of_dvd Nat.zero_lt_one hN1
      omega
    have hcop : Nat.Coprime (u : ZMod N).val N := ZMod.val_coe_unit_coprime u
    refine ⟨(u : ZMod N).val,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩, ?_⟩
    apply Units.ext
    simp [ZMod.coe_unitOfCoprime]

private lemma card_goodParity_le_coprime_success {N n : ℕ} (hN : Odd N) (hN_gt : 1 < N) [NeZero N]
    (hn : 4 * ((dyadicBound N : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) :
    (Finset.univ.filter (fun u : (ZMod N)ˣ ↦ IsGoodParity (parityVec (odd_ne_zero hN) u))).card ≤
      ((Finset.Icc 1 (N - 1)).filter
        (fun a ↦ Nat.Coprime a N ∧ (diffusionFactorTrial N n a).isSome)).card := by
  refine Finset.card_le_card_of_injOn (fun u : (ZMod N)ˣ ↦ (u : ZMod N).val) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hval_lt : (u : ZMod N).val < N := ZMod.val_lt (u : ZMod N)
    have hval_ne0 : (u : ZMod N).val ≠ 0 := fun h0 ↦ by
      have hu0 : (u : ZMod N) = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod N), h0, Nat.cast_zero]
      have h10 : (1 : ZMod N) = 0 := by
        calc (1 : ZMod N) = (u : ZMod N) * (u⁻¹ : (ZMod N)ˣ) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = 0 := by rw [hu0, zero_mul]
      have := Nat.le_of_dvd Nat.zero_lt_one ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h10))
      omega
    have hcop : Nat.Coprime (u : ZMod N).val N := ZMod.val_coe_unit_coprime u
    have hu_eq : ZMod.unitOfCoprime (u : ZMod N).val hcop = u := by
      apply Units.ext
      simp [ZMod.coe_unitOfCoprime]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop, ?_⟩
    exact diffusionFactorTrial_isSome_of_isGoodParity hN hN_gt hn hcop (hu_eq.symm ▸ hu)
  · intro u₁ _ u₂ _ heq
    have hval : (u₁ : ZMod N).val = (u₂ : ZMod N).val := heq
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (u₁ : ZMod N), ← ZMod.natCast_zmod_val (u₂ : ZMod N), hval]

/-- End-to-end single-trial factoring success probability lower bound: for an odd integer `N` with
$m = |N.\mathrm{primeFactors}| \ge 2$ and diffusion step count
$n \ge 4 (M + 1) (\log_2 N + 2)$ (where $M = \mathrm{dyadicBound}(N)$), choosing $a$ uniformly at
random from $\{1, \dots, N - 1\}$, the probability that `diffusionFactorTrial N n a` succeeds
(returning a nontrivial factor of $N$) is at least $p(m) = 1 - (m + 1) / 2^m$. -/
theorem prob_diffusionFactorTrial_success_ge {N n : ℕ} [NeZero N] (hN : Odd N)
    (hm : 2 ≤ N.primeFactors.card)
    (hn : 4 * ((dyadicBound N : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) :
    successProb N.primeFactors.card ≤
      (((Finset.Icc 1 (N - 1)).filter (fun a ↦ (diffusionFactorTrial N n a).isSome)).card : ℝ) /
        ((Finset.Icc 1 (N - 1)).card : ℝ) := by
  have hN_gt : 1 < N := one_lt_of_odd_two_le_primeFactors hN hm
  let I := Finset.Icc 1 (N - 1)
  let A_noncop := I.filter (fun a ↦ ¬ Nat.Coprime a N)
  let A_cop := I.filter (fun a ↦ Nat.Coprime a N)
  let S_cop := I.filter (fun a ↦ Nat.Coprime a N ∧ (diffusionFactorTrial N n a).isSome)
  let S_good := I.filter (fun a ↦ (diffusionFactorTrial N n a).isSome)
  have hdisj : Disjoint A_noncop S_cop := Finset.disjoint_left.mpr fun a h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hsub : A_noncop ∪ S_cop ⊆ S_good := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · obtain ⟨haI, hnot⟩ := Finset.mem_filter.mp h1
      obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp haI
      refine Finset.mem_filter.mpr ⟨haI, ?_⟩
      rw [diffusionFactorTrial_of_not_coprime ha1 (by omega) hnot]
      rfl
    · obtain ⟨haI, _, hsome⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_filter.mpr ⟨haI, hsome⟩
  have hcard_ge : A_noncop.card + S_cop.card ≤ S_good.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hsplit : A_cop.card + A_noncop.card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) (p := fun a ↦ Nat.Coprime a N)
  have hA_cop : A_cop.card = Fintype.card (ZMod N)ˣ := card_coprime_Icc_eq_card_units hN_gt
  have hG_le :
      (Finset.univ.filter (fun u : (ZMod N)ˣ ↦ IsGoodParity (parityVec (odd_ne_zero hN) u))).card ≤
        S_cop.card := card_goodParity_le_coprime_success hN hN_gt hn
  have hprob_units := prob_isGoodParity_units hN
  have hcard_units_pos : (0 : ℝ) < (Fintype.card (ZMod N)ˣ : ℝ) := by
    rw [ZMod.card_units_eq_totient]
    exact Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hG_eq :
      ((Finset.univ.filter (fun u : (ZMod N)ˣ ↦
          IsGoodParity (parityVec (odd_ne_zero hN) u))).card : ℝ) =
        successProb N.primeFactors.card * (A_cop.card : ℝ) := by
    rw [hA_cop, ← hprob_units, div_mul_cancel₀ _ hcard_units_pos.ne']
  have hp_le_one : successProb N.primeFactors.card ≤ 1 := by
    rw [successProb_def]
    have hnonneg : (0 : ℝ) ≤ (N.primeFactors.card + 1 : ℝ) / (2 : ℝ) ^ N.primeFactors.card := by
      positivity
    linarith
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
    have hI_card : I.card = N - 1 := by simp [I]
    rw [hI_card]
    exact Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hI_pos]
  have hsplitR : (I.card : ℝ) = (A_cop.card : ℝ) + (A_noncop.card : ℝ) := by
    exact_mod_cast hsplit.symm
  have hS_cop_ge : successProb N.primeFactors.card * (A_cop.card : ℝ) ≤ (S_cop.card : ℝ) := by
    rw [← hG_eq]
    exact_mod_cast hG_le
  have hnoncop_ge :
      successProb N.primeFactors.card * (A_noncop.card : ℝ) ≤ (A_noncop.card : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) A_noncop.card]
  have hcard_geR : (A_noncop.card : ℝ) + (S_cop.card : ℝ) ≤ (S_good.card : ℝ) := by
    exact_mod_cast hcard_ge
  rw [hsplitR, mul_add]
  linarith

/-- End-to-end single-trial factoring probability bound stated directly in terms of returning a
verified nontrivial divisor `d` (`1 < d ∧ d < N ∧ d ∣ N`). -/
theorem prob_diffusionFactorTrial_nontrivial_factor_ge {N n : ℕ} [NeZero N] (hN : Odd N)
    (hm : 2 ≤ N.primeFactors.card)
    (hn : 4 * ((dyadicBound N : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) :
    successProb N.primeFactors.card ≤
      ((@Finset.filter ℕ
          (fun a ↦ ∃ d, diffusionFactorTrial N n a = some d ∧ 1 < d ∧ d < N ∧ d ∣ N)
          (Classical.decPred _) (Finset.Icc 1 (N - 1))).card : ℝ) /
        ((Finset.Icc 1 (N - 1)).card : ℝ) := by
  have hset :
      @Finset.filter ℕ
        (fun a ↦ ∃ d, diffusionFactorTrial N n a = some d ∧ 1 < d ∧ d < N ∧ d ∣ N)
        (Classical.decPred _) (Finset.Icc 1 (N - 1)) =
      (Finset.Icc 1 (N - 1)).filter (fun a ↦ (diffusionFactorTrial N n a).isSome) := by
    ext a
    simp only [Finset.mem_filter, Option.isSome_iff_exists]
    exact ⟨fun ⟨hI, d, hd, _⟩ ↦ ⟨hI, d, hd⟩,
      fun ⟨hI, d, hd⟩ ↦ ⟨hI, d, hd, diffusionFactorTrial_sound hd⟩⟩
  rw [hset]
  exact prob_diffusionFactorTrial_success_ge hN hm hn

/-- Amplification over `k` independent trials: for an odd integer `N` with
$m = |N.\mathrm{primeFactors}| \ge 2$ and $n \ge 4 (M + 1) (\log_2 N + 2)$, the `k`-trial
independent failure probability is at most $(1 - p(m))^k \le (3 / 4)^k$. -/
theorem prob_diffusionFactorTrial_failure_pow_le {N n : ℕ} [NeZero N] (hN : Odd N)
    (hm : 2 ≤ N.primeFactors.card)
    (hn : 4 * ((dyadicBound N : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) (k : ℕ) :
    (1 - (((Finset.Icc 1 (N - 1)).filter (fun a ↦ (diffusionFactorTrial N n a).isSome)).card : ℝ) /
        ((Finset.Icc 1 (N - 1)).card : ℝ)) ^ k ≤
      (1 - successProb N.primeFactors.card) ^ k ∧
    (1 - successProb N.primeFactors.card) ^ k ≤ (3 / 4 : ℝ) ^ k := by
  have hsucc := prob_diffusionFactorTrial_success_ge hN hm hn
  have hle1 :
      (((Finset.Icc 1 (N - 1)).filter (fun a ↦ (diffusionFactorTrial N n a).isSome)).card : ℝ) /
        ((Finset.Icc 1 (N - 1)).card : ℝ) ≤ 1 := by
    have hcard :
        ((Finset.Icc 1 (N - 1)).filter (fun a ↦ (diffusionFactorTrial N n a).isSome)).card ≤
          (Finset.Icc 1 (N - 1)).card := Finset.card_filter_le _ _
    have hN_gt : 1 < N := one_lt_of_odd_two_le_primeFactors hN hm
    have hpos : (0 : ℝ) < ((Finset.Icc 1 (N - 1)).card : ℝ) := by
      rw [Nat.card_Icc]; exact Nat.cast_pos.mpr (by omega)
    rw [div_le_one hpos]
    exact_mod_cast hcard
  exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) k, failure_prob_pow_le hm k⟩

/-! ### Concrete intended-domain witness -/

/-- Concrete intended-domain witness for `diffusionFactorTrial` at $N = 15 = 3 \cdot 5$:
for every diffusion step count $n \ge 4 (\mathrm{dyadicBound}(15) + 1) (\log_2 15 + 2)$,
the non-coprime candidate $a = 3$ returns `some 3`, the coprime candidate $a = 2$ returns `some 3`
(already via the early collision step), and the overall single-trial success probability over
$\{1, \dots, 14\}$ is at least $1 / 4$. -/
theorem witness_diffusionFactorTrial_fifteen (n : ℕ)
    (hn : 4 * ((dyadicBound 15 : ℝ) + 1) * (Real.logb 2 (15 : ℝ) + 2) ≤ (n : ℝ)) :
    diffusionFactorTrial 15 n 3 = some 3 ∧
      diffusionFactorTrial 15 n 2 = some 3 ∧
      (1 / 4 : ℝ) ≤
        (((Finset.Icc 1 14).filter (fun a ↦ (diffusionFactorTrial 15 n a).isSome)).card : ℝ) /
          ((Finset.Icc 1 14).card : ℝ) := by
  obtain ⟨hodd15, hpf15, _, hsp15⟩ := witness_fifteen_params
  have h3 : diffusionFactorTrial 15 n 3 = some 3 := by
    have hnot : ¬ Nat.Coprime 3 15 := by decide
    simpa [show Nat.gcd 3 15 = 3 by decide] using
      diffusionFactorTrial_of_not_coprime (N := 15) (n := n) (a := 3) (by decide) (by decide) hnot
  have h2 : diffusionFactorTrial 15 n 2 = some 3 := by
    let u2 : (ZMod 15)ˣ := Units.mkOfMulEqOne 2 8 (by decide)
    have hearly_u2 : earlyCollisionStep 15 u2 = some 3 := by decide
    have hcop2 : Nat.Coprime 2 15 := by decide
    have hu2_eq : ZMod.unitOfCoprime 2 hcop2 = u2 := Units.ext rfl
    have hnot_cond : ¬ (1 < Nat.gcd 2 15 ∧ Nat.gcd 2 15 < 15) := by decide
    rw [diffusionFactorTrial_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot_cond h).elim]; split_ifs
    rw [hu2_eq, hearly_u2]
  have hprob := prob_diffusionFactorTrial_success_ge (N := 15) (n := n) hodd15 (by rw [hpf15]) hn
  rw [hsp15] at hprob
  exact ⟨h3, h2, hprob⟩

end Papers.arxiv_2601_02518
