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

public import Papers.arxiv_2602_05095.EulerProduct
public import Papers.arxiv_2602_05095.InclusionExclusion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sieve Asymptotics, Positive Dead-End Density, and Main Asymptotic Theorems

Formalizes the $z$-sifted counting function $Q_{b,S}(X; z)$, the Chinese Remainder counting bound
for primes $p \le z$, the large prime-square sieve tail bound for primes $p > z$, the quantitative
$O(X / \sqrt{\log X})$ asymptotic for $Q_{b,S}(X)$, strict positivity $c_{\mathrm{dead}}(b) > 0$
for every base $b \ge 2$, and the main asymptotic theorems for $D_b(X)$ and $D(X)$ from Evan Chen
et al., *Dead ends in square-free digit walks* (`arXiv:2602.05095v2`,
`main.tex`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `siftedCount`, `decimalSiftedCount`, `simultaneousSquarefreeCount_le_siftedCount`:
  the $z$-sifted counting functions $Q_{b,S}(X; z)$ and $Q_S(X; z)$.
- `abs_siftedCount_sub_truncatedEulerProduct_mul_le`, `abs_decimalSiftedCount_sub_le`,
  `decimalSiftedCount_sub_uniform_le`, `isBigO_siftedCount_sub`, `isBigO_decimalSiftedCount_sub`:
  Chinese Remainder counting asymptotics $Q_{b,S}(X; z) = C_{b,z}(S) X + O(M(z))$.
- `abs_simultaneousSquarefreeCount_sub_siftedCount_le`,
  `abs_decimalSimultaneousSquarefreeCount_sub_siftedCount_le_five`,
  `abs_decimalSimultaneousSquarefreeCount_sub_siftedCount_le`,
  `isBigO_simultaneousSquarefreeCount_sub_siftedCount`,
  `isBigO_decimalSimultaneousSquarefreeCount_sub_siftedCount`:
  large prime-square sieve tail bounds between $Q_{b,S}(X)$ and $Q_{b,S}(X; z)$.
- `simultaneousSquarefreeCount_asymptotic`, `isBigO_simultaneousSquarefreeCount`,
  `decimalSimultaneousSquarefreeCount_asymptotic`, `isBigO_decimalSimultaneousSquarefreeCount`:
  asymptotic formula $Q_{b,S}(X) = C_b(S) X + O(X / \sqrt{\log X})$.
- `deadEndDensity_pos`, `decimalDeadEndDensity_pos`:
  strict positivity $c_{\mathrm{dead}}(b) > 0$ for every base $b \ge 2$.
- `deadEndCount_asymptotic`, `isBigO_deadEndCount`, `deadEndCount_asymptotic_isLittleO`,
  `tendsto_deadEndCount_div`, `decimalDeadEndCount_asymptotic`, `isBigO_decimalDeadEndCount`,
  `decimalDeadEndCount_asymptotic_isLittleO`, `tendsto_decimalDeadEndCount_div`:
  main asymptotic theorems for $D_b(X)$ ($b \ge 2$) and $D(X)$ ($b = 10$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.05095v2`):
- **Section 1, Theorem 1.1**: `decimalDeadEndCount_asymptotic`,
  `isBigO_decimalDeadEndCount`, `tendsto_decimalDeadEndCount_div`.
- **Section 1, Problem & Theorem 1.2**: `deadEndDensity_pos`,
  `deadEndCount_asymptotic`, `isBigO_deadEndCount`, `deadEndCount_asymptotic_isLittleO`,
  `tendsto_deadEndCount_div`.
- **Section 2.2, Lemma 2.3**: `siftedCount`, `decimalSiftedCount`,
  `abs_siftedCount_sub_truncatedEulerProduct_mul_le`, `abs_decimalSiftedCount_sub_le`,
  `decimalSiftedCount_sub_uniform_le`, `isBigO_siftedCount_sub`, `isBigO_decimalSiftedCount_sub`.
- **Section 2.2, Lemma 2.4**:
  `abs_simultaneousSquarefreeCount_sub_siftedCount_le`,
  `abs_decimalSimultaneousSquarefreeCount_sub_siftedCount_le`,
  `isBigO_decimalSimultaneousSquarefreeCount_sub_siftedCount`.
- **Section 2.2, Proposition 2.6**:
  `simultaneousSquarefreeCount_asymptotic`, `isBigO_simultaneousSquarefreeCount`,
  `decimalSimultaneousSquarefreeCount_asymptotic`, `isBigO_decimalSimultaneousSquarefreeCount`.
- **Section 2.4**: base-$b$ adaptation of the sieve and inclusion-exclusion proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05095

open Filter Finset
open scoped Asymptotics Topology

/-! ### The `z`-Sifted Counting Function -/

section SiftedCounting

/-- The `z`-sifted counting function $Q_{b,S}(X; z)$: the number of integers `1 ≤ n ≤ X` such
that for every prime `p ≤ z`, neither `p ^ 2 ∣ n` nor `p ^ 2 ∣ b * n + d` for any `d ∈ S`. -/
noncomputable def siftedCount (b : ℕ) (S : Finset ℕ) (X z : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
    ∀ p ∈ primesUpTo z, ¬ (p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d)).card

theorem siftedCount_def (b : ℕ) (S : Finset ℕ) (X z : ℝ) :
    siftedCount b S X z =
      ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
        ∀ p ∈ primesUpTo z, ¬ (p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d)).card := by
  rfl

@[simp]
theorem siftedCount_zero_left (b : ℕ) (S : Finset ℕ) (z : ℝ) :
    siftedCount b S 0 z = 0 := by
  simp [siftedCount_def]

/-- Base-`10` `z`-sifted counting function $Q_S(X; z) = Q_{10,S}(X; z)$. -/
noncomputable abbrev decimalSiftedCount (S : Finset ℕ) (X z : ℝ) : ℕ :=
  siftedCount 10 S X z

/-- Trivial upper bound `siftedCount b S X z ≤ ⌊X⌋₊`. -/
theorem siftedCount_le_floor (b : ℕ) (S : Finset ℕ) (X z : ℝ) :
    siftedCount b S X z ≤ ⌊X⌋₊ := by
  rw [siftedCount_def]
  calc ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
        ∀ p ∈ primesUpTo z, ¬ (p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d)).card
      ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊X⌋₊ := by rw [Nat.card_Icc]; omega

private lemma not_prime_sq_dvd_of_squarefree {p m : ℕ} (hp : p.Prime) (hm : Squarefree m) :
    ¬ p ^ 2 ∣ m := by
  rw [sq]
  exact Nat.squarefree_iff_prime_squarefree.mp hm p hp

private lemma exists_prime_sq_dvd_of_not_squarefree {m : ℕ} (hm : ¬ Squarefree m) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hm
  push Not at hm
  rcases hm with ⟨p, hp, hdvd⟩
  exact ⟨p, hp, by rwa [sq]⟩

private lemma filter_sqf_subset_sifted (b : ℕ) (S : Finset ℕ) (X z : ℝ) :
    ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)) ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
        ∀ p ∈ primesUpTo z, ¬ (p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d) := fun n hn ↦ by
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun p hpz hbad ↦ ?_⟩
  have hp : p.Prime := (mem_primesUpTo_iff.mp hpz).1
  rcases hbad with hndvd | ⟨d, hdS, hddvd⟩
  · exact not_prime_sq_dvd_of_squarefree hp hn.2.1 hndvd
  · exact not_prime_sq_dvd_of_squarefree hp (hn.2.2 d hdS) hddvd

/-- Every integer counted by `simultaneousSquarefreeCount b S X` is also counted by the
`z`-sifted function `siftedCount b S X z`. -/
theorem simultaneousSquarefreeCount_le_siftedCount (b : ℕ) (S : Finset ℕ) (X z : ℝ) :
    simultaneousSquarefreeCount b S X ≤ siftedCount b S X z := by
  rw [simultaneousSquarefreeCount_def, siftedCount_def]
  exact Finset.card_le_card (filter_sqf_subset_sifted b S X z)

/-! ### Counting the `z`-Sifted Set via CRT -/

/-- Quantitative Chinese Remainder counting bound for the `z`-sifted set: for every `b : ℕ`,
`S : Finset ℕ`, `X ≥ 0`, and `z : ℝ`,
`|(siftedCount b S X z : ℝ) - truncatedEulerProduct b z S * X| ≤ primorialSqReal z`. -/
theorem abs_siftedCount_sub_truncatedEulerProduct_mul_le (b : ℕ) (S : Finset ℕ)
    {X : ℝ} (hX : 0 ≤ X) (z : ℝ) :
    |(siftedCount b S X z : ℝ) - truncatedEulerProduct b z S * X| ≤
      (primorialSqReal z : ℝ) := by
  let I := (primesUpTo z).attach
  let M : {p : ℕ // p ∈ primesUpTo z} → ℕ := fun q ↦ q.1 ^ 2
  let instNeZero : ∀ q : {p : ℕ // p ∈ primesUpTo z}, NeZero (M q) := fun q ↦
    ⟨(pow_pos (mem_primesUpTo_iff.mp q.2).1.pos 2).ne'⟩
  let A : ∀ q : {p : ℕ // p ∈ primesUpTo z}, Finset (ZMod (M q)) :=
    fun q ↦ (@badResidueZMod q.1 b (instNeZero q) S)ᶜ
  let G := @crtResidueFinset _ I M instNeZero A
  let Mz : ℕ := ∏ q ∈ I, M q
  have hMz_eq : Mz = primorialSqReal z := by
    change (∏ q ∈ (primesUpTo z).attach, q.1 ^ 2) = primorialSqReal z
    rw [Finset.prod_attach (primesUpTo z) fun p ↦ p ^ 2, primorialSqReal_eq_prod_sq]
  have hMz_pos : 0 < Mz := hMz_eq ▸ primorialSqReal_pos z
  have hM_pair : (I : Set {p : ℕ // p ∈ primesUpTo z}).Pairwise
      fun q₁ q₂ ↦ (M q₁).Coprime (M q₂) := fun q₁ _ q₂ _ hne ↦
    ((Nat.coprime_primes (mem_primesUpTo_iff.mp q₁.2).1 (mem_primesUpTo_iff.mp q₂.2).1).mpr
      fun h ↦ hne (Subtype.ext h)).pow 2 2
  have hG_card : G.card = ∏ p ∈ primesUpTo z, (p ^ 2 - localObstructionCount p b S) := by
    have h1 := @card_crtResidueFinset _ I M instNeZero hM_pair A
    change G.card = ∏ q ∈ I, (A q).card at h1
    have h2 : (∏ q ∈ I, (A q).card) =
        ∏ q ∈ (primesUpTo z).attach, (q.1 ^ 2 - localObstructionCount q.1 b S) :=
      Finset.prod_congr rfl fun q _ ↦ @card_compl_badResidueZMod q.1 b (instNeZero q) S
    rw [h1, h2, Finset.prod_attach (primesUpTo z) fun p ↦ p ^ 2 - localObstructionCount p b S]
  have hsift_eq : siftedCount b S X z =
      ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod Mz) ∈ G).card := by
    rw [siftedCount_def]
    congr 1; ext n; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
    rw [show ((n : ZMod Mz) ∈ G) ↔ ∀ q (hq : q ∈ I),
        ZMod.castHom (Finset.dvd_prod_of_mem M hq) (ZMod (M q)) (n : ZMod Mz) ∈ A q from
      @mem_crtResidueFinset _ I M instNeZero A (n : ZMod Mz)]
    constructor
    · intro hn q hq
      let _ : NeZero (q.1 ^ 2) := instNeZero q
      rw [map_natCast]
      change (n : ZMod (q.1 ^ 2)) ∈ (badResidueZMod q.1 b S)ᶜ
      rw [Finset.mem_compl, natCast_mem_badResidueZMod]
      exact hn q.1 q.2
    · intro hn p hp
      let q : {x : ℕ // x ∈ primesUpTo z} := ⟨p, hp⟩
      let _ : NeZero (p ^ 2) := instNeZero q
      have hq := hn q (Finset.mem_attach _ q)
      rw [map_natCast] at hq
      change (n : ZMod (p ^ 2)) ∈ (badResidueZMod p b S)ᶜ at hq
      rwa [Finset.mem_compl, natCast_mem_badResidueZMod] at hq
  have hcount := abs_card_filter_zmod_mem_sub_le hMz_pos G hX
  rw [← hsift_eq, show (Mz : ℝ) = (primorialSqReal z : ℝ) from congrArg Nat.cast hMz_eq] at hcount
  have hmain : (G.card : ℝ) * (X / (primorialSqReal z : ℝ)) = truncatedEulerProduct b z S * X := by
    rw [show (G.card : ℝ) * (X / (primorialSqReal z : ℝ)) =
      ((G.card : ℝ) / (primorialSqReal z : ℝ)) * X by ring, hG_card,
      prod_sq_sub_localObstructionCount_div_primorialSqReal]
  have hG_le : G.card ≤ primorialSqReal z := by
    rw [hG_card, primorialSqReal_eq_prod_sq]
    exact Finset.prod_le_prod fun p _ ↦ Nat.sub_le _ _
  rw [hmain] at hcount
  exact hcount.trans (by exact_mod_cast hG_le)

/-- Base-`10` `z`-sifted counting error bound: for every `S : Finset ℕ`, `X ≥ 0`, and `z : ℝ`,
`|(decimalSiftedCount S X z : ℝ) - decimalTruncatedEulerProduct z S * X| ≤ primorialSqReal z`. -/
theorem abs_decimalSiftedCount_sub_le (S : Finset ℕ) {X : ℝ} (hX : 0 ≤ X) (z : ℝ) :
    |(decimalSiftedCount S X z : ℝ) - decimalTruncatedEulerProduct z S * X| ≤
      (primorialSqReal z : ℝ) :=
  abs_siftedCount_sub_truncatedEulerProduct_mul_le 10 S hX z

/-- Uniform `O(M(z))` counting bound for the base-`10` `z`-sifted set across all digit subsets
`S`, all `X ≥ 1`, and all `z ≥ 2`. -/
theorem decimalSiftedCount_sub_uniform_le :
    ∃ K > 0, ∀ S : Finset ℕ, ∀ X : ℝ, 1 ≤ X → ∀ z : ℝ, 2 ≤ z →
      |(decimalSiftedCount S X z : ℝ) - decimalTruncatedEulerProduct z S * X| ≤
        K * (primorialSqReal z : ℝ) := by
  refine ⟨1, one_pos, fun S X hX z _ ↦ ?_⟩
  rw [one_mul]
  exact abs_decimalSiftedCount_sub_le S (zero_le_one.trans hX) z

/-- For fixed `b`, `S`, and `z`, `(siftedCount b S X z : ℝ) - truncatedEulerProduct b z S * X`
is `O(primorialSqReal z)` as `X → ∞`. -/
theorem isBigO_siftedCount_sub (b : ℕ) (S : Finset ℕ) (z : ℝ) :
    (fun X : ℝ ↦ (siftedCount b S X z : ℝ) - truncatedEulerProduct b z S * X) =O[Filter.atTop]
      (fun _ : ℝ ↦ (primorialSqReal z : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show |(primorialSqReal z : ℝ)| = (primorialSqReal z : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg (primorialSqReal z))]
  exact abs_siftedCount_sub_truncatedEulerProduct_mul_le b S hX z

/-- For fixed `S` and `z`, `(decimalSiftedCount S X z : ℝ) - decimalTruncatedEulerProduct z S * X`
is `O(primorialSqReal z)` as `X → ∞`. -/
theorem isBigO_decimalSiftedCount_sub (S : Finset ℕ) (z : ℝ) :
    (fun X : ℝ ↦
      (decimalSiftedCount S X z : ℝ) - decimalTruncatedEulerProduct z S * X) =O[Filter.atTop]
      (fun _ : ℝ ↦ (primorialSqReal z : ℝ)) :=
  isBigO_siftedCount_sub 10 S z

end SiftedCounting

/-! ### Bounding the Contribution of Large Prime Squares -/

section LargePrimeSquares

private lemma sum_nat_gt_one_div_sq_le_inv {N : ℕ} (hN : 1 ≤ N) (P : Finset ℕ)
    (hP : ∀ n ∈ P, N < n) :
    (∑ n ∈ P, 1 / (n : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  let K : ℕ := P.sup id + 1
  let g : ℕ → ℕ := fun n ↦ n - (N + 1)
  have hg_inj : Set.InjOn g P := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have h1 := hP n₁ hn₁; have h2 := hP n₂ hn₂; dsimp only [g] at heq; omega
  have himg : P.image g ⊆ Finset.range K := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨n, hnP, rfl⟩
    have hn_sup : n ≤ P.sup id := Finset.le_sup (f := id) hnP
    have hn_gt := hP n hnP
    rw [Finset.mem_range]; dsimp only [g, K]; omega
  have hsum_le_range :
      (∑ n ∈ P, 1 / (n : ℝ) ^ 2) ≤ ∑ k ∈ Finset.range K, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2 := by
    have heq_sum : (∑ m ∈ P.image g, 1 / ((N + 1 + m : ℕ) : ℝ) ^ 2) =
        ∑ n ∈ P, 1 / (n : ℝ) ^ 2 := by
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun n hnP ↦ ?_
      have hn_gt := hP n hnP; rw [show N + 1 + g n = n by dsimp only [g]; omega]
    rw [← heq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  have htele_step : ∀ k : ℕ, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
      1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ) := fun k ↦ by
    have ha_pos : 0 < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
    rw [show ((N + 1 + k : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 by push_cast; ring,
      show ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 by push_cast; ring,
      div_sub_div _ _ ha_pos.ne' (by linarith),
      div_le_div_iff₀ (by positivity) (mul_pos ha_pos (by linarith))]
    nlinarith
  calc (∑ n ∈ P, 1 / (n : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range K, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2 := hsum_le_range
    _ ≤ ∑ k ∈ Finset.range K, (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ htele_step k
    _ = 1 / ((N + 0 : ℕ) : ℝ) - 1 / ((N + K : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((N + k : ℕ) : ℝ)) K
    _ ≤ 1 / (N : ℝ) := by
        rw [Nat.add_zero]; linarith [show (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) by positivity]

private lemma sum_nat_gt_real_one_div_sq_le {z : ℝ} (hz : 2 ≤ z) (P : Finset ℕ)
    (hP : ∀ n ∈ P, z < (n : ℝ)) :
    (∑ n ∈ P, 1 / (n : ℝ) ^ 2) ≤ 2 / z := by
  let N : ℕ := ⌊z⌋₊
  have hz0 : 0 ≤ z := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor hz
  have hN1 : 1 ≤ N := by omega
  have hP_nat : ∀ n ∈ P, N < n := fun n hnP ↦ by
    by_contra! hle
    linarith [hP n hnP, (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hle), Nat.floor_le hz0]
  have h1 := sum_nat_gt_one_div_sq_le_inv hN1 P hP_nat
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN1
  have h2 : 1 / (N : ℝ) ≤ 2 / z := by
    rw [div_le_div_iff₀ hN_pos (by linarith)]
    linarith [Nat.lt_floor_add_one z, (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1)]
  exact h1.trans h2

private lemma card_filter_sq_dvd_add_le {p b d : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ b)
    {X : ℝ} (hX : 0 ≤ X) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ p ^ 2 ∣ b * n + d).card : ℝ) ≤
      X / (p : ℝ) ^ 2 + 1 := by
  let _ : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hu : IsUnit (b : ZMod (p ^ 2)) := isUnit_natCast_zmod_sq_of_prime_of_not_dvd hp hndvd
  let a : ZMod (p ^ 2) := -(d : ZMod (p ^ 2)) * ↑hu.unit⁻¹
  have hsub : ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ p ^ 2 ∣ b * n + d) ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod (p ^ 2)) = a := fun n hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hz0 : ((b * n + d : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff (b * n + d) (p ^ 2)).mpr hn.2
    push_cast at hz0
    have hbx := eq_neg_of_add_eq_zero_left hz0
    calc (n : ZMod (p ^ 2))
        = (n : ZMod (p ^ 2)) * ((↑hu.unit : ZMod (p ^ 2)) * ↑hu.unit⁻¹) := by
            rw [Units.mul_inv, mul_one]
      _ = ((b : ZMod (p ^ 2)) * (n : ZMod (p ^ 2))) * ↑hu.unit⁻¹ := by
            rw [IsUnit.unit_spec hu]; ring
      _ = a := by rw [hbx]
  have hres := residueCountInIcc_le_div_add_one (pow_pos hp.pos 2) a hX
  rw [Nat.cast_pow, residueCountInIcc_def] at hres
  exact (show _ ≤ _ by exact_mod_cast Finset.card_le_card hsub).trans hres

/-- General base-`b` bound on the contribution of prime squares `p ^ 2` with `p > z`: for any
`b ≥ 1`, `S ⊆ baseDigits b`, `z ≥ 2` such that no prime `p > z` divides `b`, and `X ≥ 1`,
`|(simultaneousSquarefreeCount b S X : ℝ) - (siftedCount b S X z : ℝ)| ≤`
`max 2 (Real.sqrt (2 * b)) * (S.card + 1) * (X / z + Real.sqrt X)`. -/
theorem abs_simultaneousSquarefreeCount_sub_siftedCount_le {b : ℕ} (hb : 1 ≤ b)
    {S : Finset ℕ} (hS : S ⊆ baseDigits b) {z : ℝ} (hz : 2 ≤ z)
    (hndvd : ∀ p : ℕ, p.Prime → z < (p : ℝ) → ¬ p ∣ b) {X : ℝ} (hX : 1 ≤ X) :
    |(simultaneousSquarefreeCount b S X : ℝ) - (siftedCount b S X z : ℝ)| ≤
      max 2 (Real.sqrt (2 * (b : ℝ))) * ((S.card : ℝ) + 1) * (X / z + Real.sqrt X) := by
  classical
  have hX0 : 0 ≤ X := by linarith
  have hle_cnt := simultaneousSquarefreeCount_le_siftedCount b S X z
  rw [show |(simultaneousSquarefreeCount b S X : ℝ) - (siftedCount b S X z : ℝ)| =
      ((siftedCount b S X z - simultaneousSquarefreeCount b S X : ℕ) : ℝ) by
    rw [Nat.cast_sub hle_cnt, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_cnt))]]
  let F_sift := (Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
    ∀ p ∈ primesUpTo z, ¬ (p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d)
  let F_sqf := (Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
    Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)
  have hdiff_card : siftedCount b S X z - simultaneousSquarefreeCount b S X =
      (F_sift \ F_sqf).card := by
    have hadd : (F_sift \ F_sqf).card + F_sqf.card = F_sift.card :=
      Finset.card_sdiff_add_card_eq_card (filter_sqf_subset_sifted b S X z)
    rw [siftedCount_def, simultaneousSquarefreeCount_def]
    change F_sift.card - F_sqf.card = (F_sift \ F_sqf).card; omega
  rw [hdiff_card]
  let Phi := (Finset.Icc 1 ⌊Real.sqrt (2 * (b : ℝ) * X)⌋₊).filter fun p : ℕ ↦
    p.Prime ∧ z < (p : ℝ)
  let badForP : ℕ → Finset ℕ := fun p ↦
    ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ p ^ 2 ∣ n) ∪
      S.biUnion fun d ↦ (Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ p ^ 2 ∣ b * n + d
  have hcover : F_sift \ F_sqf ⊆ Phi.biUnion badForP := fun n hn ↦ by
    rcases Finset.mem_sdiff.mp hn with ⟨hn_sift, hn_nsqf⟩
    rcases Finset.mem_filter.mp hn_sift with ⟨hn_icc, hn_low⟩
    have hn_not : ¬ (Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)) := fun h ↦
      hn_nsqf (Finset.mem_filter.mpr ⟨hn_icc, h⟩)
    have hex : ∃ p : ℕ, p.Prime ∧ (p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ b * n + d) := by
      by_cases hsn : Squarefree n
      · have hnotd : ¬ ∀ d ∈ S, Squarefree (b * n + d) := fun hd ↦ hn_not ⟨hsn, hd⟩
        push Not at hnotd; rcases hnotd with ⟨d, hdS, hnsd⟩
        rcases exists_prime_sq_dvd_of_not_squarefree hnsd with ⟨p, hp, hdvd⟩
        exact ⟨p, hp, Or.inr ⟨d, hdS, hdvd⟩⟩
      · rcases exists_prime_sq_dvd_of_not_squarefree hsn with ⟨p, hp, hdvd⟩
        exact ⟨p, hp, Or.inl hdvd⟩
    rcases hex with ⟨p, hp, hbad⟩
    have hpz : z < (p : ℝ) := by
      by_contra! hlez; exact hn_low p (mem_primesUpTo_iff.mpr ⟨hp, hlez⟩) hbad
    rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnX⟩
    have hpsq_nat : p ^ 2 ≤ b * (⌊X⌋₊ + 1) := by
      rcases hbad with hndvd | ⟨d, hdS, hddvd⟩
      · exact (Nat.le_of_dvd hn1 hndvd).trans
          (hnX.trans ((by omega : ⌊X⌋₊ ≤ 1 * (⌊X⌋₊ + 1)).trans (Nat.mul_le_mul_right _ hb)))
      · have hdb : d < b := mem_baseDigits.mp (hS hdS)
        have hpos_bnd : 0 < b * n + d := by have := Nat.mul_le_mul hb hn1; omega
        calc p ^ 2 ≤ b * n + d := Nat.le_of_dvd hpos_bnd hddvd
          _ ≤ b * ⌊X⌋₊ + b := Nat.add_le_add (Nat.mul_le_mul_left b hnX) hdb.le
          _ = b * (⌊X⌋₊ + 1) := by ring
    have hpsq_real : (p : ℝ) ^ 2 ≤ 2 * (b : ℝ) * X := by
      have hcast : ((p ^ 2 : ℕ) : ℝ) ≤ ((b * (⌊X⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hpsq_nat
      push_cast at hcast
      have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt (2 * (b : ℝ) * X) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg p)]; exact Real.sqrt_le_sqrt hpsq_real
    have hp_phi : p ∈ Phi := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_floor hp_le_sqrt⟩, hp, hpz⟩
    rw [Finset.mem_biUnion]
    refine ⟨p, hp_phi, Finset.mem_union.mpr ?_⟩
    rcases hbad with hndvd | ⟨d, hdS, hddvd⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn_icc, hndvd⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨d, hdS, Finset.mem_filter.mpr ⟨hn_icc, hddvd⟩⟩)
  have hinner_le : ∀ p ∈ Phi,
      ((badForP p).card : ℝ) ≤ ((S.card : ℝ) + 1) * (X / (p : ℝ) ^ 2 + 1) := fun p hp_phi ↦ by
    rcases (Finset.mem_filter.mp hp_phi).2 with ⟨hp, hpz⟩
    have hp_ndvd1 : ¬ p ∣ 1 := fun hd1 ↦ by
      have := hp.two_le; have := Nat.le_of_dvd one_pos hd1; omega
    have h0_le : (((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ p ^ 2 ∣ n).card : ℝ) ≤
        X / (p : ℝ) ^ 2 + 1 := by
      simpa using card_filter_sq_dvd_add_le (b := 1) (d := 0) hp hp_ndvd1 hX0
    have hd_le : ∀ d ∈ S, (((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ p ^ 2 ∣ b * n + d).card : ℝ) ≤
        X / (p : ℝ) ^ 2 + 1 := fun d _ ↦ card_filter_sq_dvd_add_le hp (hndvd p hp hpz) hX0
    have hcard_r : ((badForP p).card : ℝ) ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ p ^ 2 ∣ n).card : ℝ) +
          ∑ d ∈ S, (((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ p ^ 2 ∣ b * n + d).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    calc ((badForP p).card : ℝ)
        ≤ (X / (p : ℝ) ^ 2 + 1) + ∑ _d ∈ S, (X / (p : ℝ) ^ 2 + 1) :=
          hcard_r.trans (add_le_add h0_le (Finset.sum_le_sum hd_le))
      _ = ((S.card : ℝ) + 1) * (X / (p : ℝ) ^ 2 + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_phi : ((F_sift \ F_sqf).card : ℝ) ≤
      ((S.card : ℝ) + 1) * (X * (∑ p ∈ Phi, 1 / (p : ℝ) ^ 2) + (Phi.card : ℝ)) := by
    have hc2 : ((F_sift \ F_sqf).card : ℝ) ≤ ∑ p ∈ Phi, ((badForP p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc ((F_sift \ F_sqf).card : ℝ)
        ≤ ∑ p ∈ Phi, ((S.card : ℝ) + 1) * (X / (p : ℝ) ^ 2 + 1) :=
          hc2.trans (Finset.sum_le_sum hinner_le)
      _ = ((S.card : ℝ) + 1) * ∑ p ∈ Phi, (X * (1 / (p : ℝ) ^ 2) + 1) := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((S.card : ℝ) + 1) * (X * (∑ p ∈ Phi, 1 / (p : ℝ) ^ 2) + (Phi.card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have htail_sq : (∑ p ∈ Phi, 1 / (p : ℝ) ^ 2) ≤ 2 / z :=
    sum_nat_gt_real_one_div_sq_le hz Phi fun p hp ↦ (Finset.mem_filter.mp hp).2.2
  have hcard_phi : (Phi.card : ℝ) ≤ Real.sqrt (2 * (b : ℝ)) * Real.sqrt X := by
    have hc_nat : Phi.card ≤ ⌊Real.sqrt (2 * (b : ℝ) * X)⌋₊ :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have hc_r : (Phi.card : ℝ) ≤ Real.sqrt (2 * (b : ℝ) * X) :=
      (Nat.cast_le.mpr hc_nat).trans (Nat.floor_le (Real.sqrt_nonneg _))
    rwa [Real.sqrt_mul (by positivity)] at hc_r
  let M_const := max 2 (Real.sqrt (2 * (b : ℝ)))
  have hinner_comb :
      X * (∑ p ∈ Phi, 1 / (p : ℝ) ^ 2) + (Phi.card : ℝ) ≤ M_const * (X / z + Real.sqrt X) := by
    have hXz : X * (∑ p ∈ Phi, 1 / (p : ℝ) ^ 2) ≤ 2 * (X / z) := by
      calc X * (∑ p ∈ Phi, 1 / (p : ℝ) ^ 2) ≤ X * (2 / z) :=
            mul_le_mul_of_nonneg_left htail_sq hX0
        _ = 2 * (X / z) := by ring
    have h1 : 2 * (X / z) ≤ M_const * (X / z) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hX0 (by linarith))
    have h2 : Real.sqrt (2 * (b : ℝ)) * Real.sqrt X ≤ M_const * Real.sqrt X :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg X)
    linarith
  calc ((F_sift \ F_sqf).card : ℝ)
      ≤ ((S.card : ℝ) + 1) * (X * (∑ p ∈ Phi, 1 / (p : ℝ) ^ 2) + (Phi.card : ℝ)) := hsum_phi
    _ ≤ ((S.card : ℝ) + 1) * (M_const * (X / z + Real.sqrt X)) :=
        mul_le_mul_of_nonneg_left hinner_comb (by positivity)
    _ = M_const * ((S.card : ℝ) + 1) * (X / z + Real.sqrt X) := by ring

private lemma not_dvd_ten_of_prime_gt {z : ℝ} (hz : 5 ≤ z) {p : ℕ} (hp : p.Prime)
    (hpz : z < (p : ℝ)) : ¬ p ∣ 10 := by
  intro hdvd
  have h5 : 5 < p := by exact_mod_cast lt_of_le_of_lt hz hpz
  have hp6 : 6 ≤ p := by omega
  have hp10 : p ≤ 10 := Nat.le_of_dvd (by omega) hdvd
  interval_cases p <;> revert hp hdvd <;> decide

/-- Explicit base-`10` large prime-square bound with constant `5`: for every `S ⊆ decimalDigits`,
`z ≥ 5`, and `X ≥ 1`,
`|(decimalSimultaneousSquarefreeCount S X : ℝ) - (decimalSiftedCount S X z : ℝ)| ≤`
`5 * (S.card + 1) * (X / z + Real.sqrt X)`. -/
theorem abs_decimalSimultaneousSquarefreeCount_sub_siftedCount_le_five
    {S : Finset ℕ} (hS : S ⊆ decimalDigits) {z : ℝ} (hz : 5 ≤ z) {X : ℝ} (hX : 1 ≤ X) :
    |(decimalSimultaneousSquarefreeCount S X : ℝ) - (decimalSiftedCount S X z : ℝ)| ≤
      5 * ((S.card : ℝ) + 1) * (X / z + Real.sqrt X) := by
  have hgen := abs_simultaneousSquarefreeCount_sub_siftedCount_le (by norm_num : 1 ≤ 10) hS
    (by linarith) (fun _ hp hpz ↦ not_dvd_ten_of_prime_gt hz hp hpz) hX
  have hsqrt20 : Real.sqrt (2 * (10 : ℝ)) ≤ 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hmax : max 2 (Real.sqrt (2 * (10 : ℝ))) ≤ 5 := max_le (by norm_num) hsqrt20
  have hfac_nn : 0 ≤ ((S.card : ℝ) + 1) * (X / z + Real.sqrt X) :=
    mul_nonneg (by positivity) (add_nonneg (div_nonneg (by linarith) (by linarith))
      (Real.sqrt_nonneg X))
  calc |(decimalSimultaneousSquarefreeCount S X : ℝ) - (decimalSiftedCount S X z : ℝ)|
      ≤ max 2 (Real.sqrt (2 * (10 : ℝ))) * (((S.card : ℝ) + 1) * (X / z + Real.sqrt X)) := by
        linarith
    _ ≤ 5 * (((S.card : ℝ) + 1) * (X / z + Real.sqrt X)) :=
        mul_le_mul_of_nonneg_right hmax hfac_nn
    _ = 5 * ((S.card : ℝ) + 1) * (X / z + Real.sqrt X) := by ring

/-- Uniform large prime-square bound in base `10`: there exists an absolute constant `K > 0`
such that for all `S ⊆ decimalDigits`, all `z ≥ 5`, and all `X ≥ 1`,
`|(decimalSimultaneousSquarefreeCount S X : ℝ) - (decimalSiftedCount S X z : ℝ)| ≤`
`K * (S.card + 1) * (X / z + Real.sqrt X)`. -/
theorem abs_decimalSimultaneousSquarefreeCount_sub_siftedCount_le :
    ∃ K > 0, ∀ S ⊆ decimalDigits, ∀ z : ℝ, 5 ≤ z → ∀ X : ℝ, 1 ≤ X →
      |(decimalSimultaneousSquarefreeCount S X : ℝ) - (decimalSiftedCount S X z : ℝ)| ≤
        K * ((S.card : ℝ) + 1) * (X / z + Real.sqrt X) :=
  ⟨5, by positivity, fun _ hS _ hz _ hX ↦
    abs_decimalSimultaneousSquarefreeCount_sub_siftedCount_le_five hS hz hX⟩

/-- Asymptotic `O((S.card + 1) * (X / z + √X))` formulation of the general base-`b` large
prime-square tail bound as `X → ∞`. -/
theorem isBigO_simultaneousSquarefreeCount_sub_siftedCount {b : ℕ} (hb : 1 ≤ b)
    {S : Finset ℕ} (hS : S ⊆ baseDigits b) {z : ℝ} (hz : 2 ≤ z)
    (hndvd : ∀ p : ℕ, p.Prime → z < (p : ℝ) → ¬ p ∣ b) :
    (fun X : ℝ ↦
      (simultaneousSquarefreeCount b S X : ℝ) - (siftedCount b S X z : ℝ)) =O[Filter.atTop]
      (fun X : ℝ ↦ ((S.card : ℝ) + 1) * (X / z + Real.sqrt X)) := by
  refine Asymptotics.IsBigO.of_bound (max 2 (Real.sqrt (2 * (b : ℝ)))) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  have hrhs_nn : 0 ≤ ((S.card : ℝ) + 1) * (X / z + Real.sqrt X) :=
    mul_nonneg (by positivity) (add_nonneg (div_nonneg (by linarith) (by linarith))
      (Real.sqrt_nonneg X))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn, ← mul_assoc]
  exact abs_simultaneousSquarefreeCount_sub_siftedCount_le hb hS hz hndvd hX

/-- Asymptotic `O((S.card + 1) * (X / z + √X))` formulation of the base-`10` large prime-square
tail bound for fixed `S ⊆ decimalDigits` and `z ≥ 5` as `X → ∞`. -/
theorem isBigO_decimalSimultaneousSquarefreeCount_sub_siftedCount
    {S : Finset ℕ} (hS : S ⊆ decimalDigits) {z : ℝ} (hz : 5 ≤ z) :
    (fun X : ℝ ↦
      (decimalSimultaneousSquarefreeCount S X : ℝ) -
        (decimalSiftedCount S X z : ℝ)) =O[Filter.atTop]
      (fun X : ℝ ↦ ((S.card : ℝ) + 1) * (X / z + Real.sqrt X)) :=
  isBigO_simultaneousSquarefreeCount_sub_siftedCount (by norm_num : 1 ≤ 10) hS (by linarith)
    fun _ hp hpz ↦ not_dvd_ten_of_prime_gt hz hp hpz

end LargePrimeSquares

/-! ### Asymptotics for `Q_{b,S}(X)` and `Q_S(X)` -/

section SimultaneousSquarefreeAsymptotics

private lemma primorialSqReal_le_pow_two_mul_floor {z : ℝ} (hz : 1 ≤ z) :
    (primorialSqReal z : ℝ) ≤ z ^ (2 * ⌊z⌋₊) := by
  have hz0 : 0 ≤ z := by linarith
  have hnat : primorialSqReal z ≤ ⌊z⌋₊ ^ (2 * (primesUpTo z).card) := by
    rw [primorialSqReal_eq_prod_sq]
    calc (∏ p ∈ primesUpTo z, p ^ 2)
        ≤ ∏ _p ∈ primesUpTo z, ⌊z⌋₊ ^ 2 :=
          Finset.prod_le_prod fun p hp ↦
            Nat.pow_le_pow_left (Nat.le_floor (mem_primesUpTo_iff.mp hp).2) 2
      _ = (⌊z⌋₊ ^ 2) ^ (primesUpTo z).card := by rw [Finset.prod_const]
      _ = ⌊z⌋₊ ^ (2 * (primesUpTo z).card) := by rw [← pow_mul]
  have hcard : (primesUpTo z).card ≤ ⌊z⌋₊ := by
    rw [primesUpTo_def]
    calc ((Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime).card
        ≤ (Finset.Icc 1 ⌊z⌋₊).card := Finset.card_filter_le _ _
      _ = ⌊z⌋₊ := by rw [Nat.card_Icc]; omega
  have hcast : (primorialSqReal z : ℝ) ≤ (⌊z⌋₊ : ℝ) ^ (2 * (primesUpTo z).card) := by
    exact_mod_cast hnat
  calc (primorialSqReal z : ℝ)
      ≤ (⌊z⌋₊ : ℝ) ^ (2 * (primesUpTo z).card) := hcast
    _ ≤ z ^ (2 * (primesUpTo z).card) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hz0) _
    _ ≤ z ^ (2 * ⌊z⌋₊) := pow_le_pow_right₀ hz (Nat.mul_le_mul_left 2 hcard)

private lemma sqrt_X_and_primorialSqReal_le_div_sqrt_log {X : ℝ} (hX : 3 ≤ X)
    (ht64 : 64 ≤ Real.sqrt (Real.log X)) :
    Real.sqrt X ≤ X / Real.sqrt (Real.log X) ∧
      (primorialSqReal (⌊Real.sqrt (Real.log X)⌋₊ : ℝ) : ℝ) ≤
        X / Real.sqrt (Real.log X) := by
  set t := Real.sqrt (Real.log X)
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have ht_pos : 0 < t := by linarith
  have hexp_half_sq : Real.exp (t ^ 2 / 2) ^ 2 = X := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (t ^ 2 / 2) = t ^ 2 by ring,
      Real.sq_sqrt hlog_pos.le, Real.exp_log hX_pos]
  have hexp_eq_sqrt : Real.exp (t ^ 2 / 2) = Real.sqrt X := by
    rw [← hexp_half_sq, Real.sqrt_sq (Real.exp_pos _).le]
  have ht_le_sqrtX : t ≤ Real.sqrt X := by
    linarith [show t ≤ t ^ 2 / 2 + 1 by nlinarith, Real.add_one_le_exp (t ^ 2 / 2)]
  have hsqrtX_le_div : Real.sqrt X ≤ X / t := by
    rw [le_div_iff₀ ht_pos]
    exact (mul_le_mul_of_nonneg_left ht_le_sqrtX (Real.sqrt_nonneg X)).trans_eq
      (Real.mul_self_sqrt hX_pos.le)
  refine ⟨hsqrtX_le_div, ?_⟩
  set N := ⌊t⌋₊
  set z : ℝ := (N : ℝ)
  have hz_le_t : z ≤ t := Nat.floor_le ht_pos.le
  have hz1 : 1 ≤ z := by linarith [Nat.lt_floor_add_one t]
  have hz_pos : 0 < z := by linarith
  have hprim_pow : (primorialSqReal z : ℝ) ≤ z ^ (2 * N) := by
    have h := primorialSqReal_le_pow_two_mul_floor hz1
    rwa [Nat.floor_natCast N] at h
  have hpow_exp : z ^ (2 * N) = Real.exp (2 * z * Real.log z) := by
    rw [show z ^ (2 * N) = Real.exp (Real.log z) ^ (2 * N) by rw [Real.exp_log hz_pos],
      ← Real.exp_nat_mul]
    congr 1; dsimp only [z]; push_cast; ring
  set s := Real.sqrt t
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg t
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hs8 : 8 ≤ s := by nlinarith
  have hlog_t : Real.log t ≤ 2 * s := by
    have hlog_s := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    have hlog_ts : Real.log t = 2 * Real.log s := by rw [← hs_sq, Real.log_pow]; norm_num
    linarith
  have hexp_arg : 2 * z * Real.log z ≤ t ^ 2 / 2 := by
    have hlog_z_le : Real.log z ≤ Real.log t := Real.log_le_log hz_pos hz_le_t
    have hlog_z_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
    have h1 : 2 * z * Real.log z ≤ 2 * t * Real.log z := by nlinarith
    have h2 : 2 * t * Real.log z ≤ 2 * t * Real.log t := by nlinarith
    have h3 : 2 * t * Real.log t ≤ 4 * t * s := by nlinarith
    have h4 : 4 * t * s ≤ t ^ 2 / 2 := by nlinarith
    linarith
  calc (primorialSqReal z : ℝ)
      ≤ z ^ (2 * N) := hprim_pow
    _ = Real.exp (2 * z * Real.log z) := hpow_exp
    _ ≤ Real.exp (t ^ 2 / 2) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.sqrt X := hexp_eq_sqrt
    _ ≤ X / t := hsqrtX_le_div

private theorem simultaneousSquarefreeCount_asymptotic_uniform {b : ℕ} (hb : 2 ≤ b) :
    ∃ K > 0, ∀ S ⊆ baseDigits b, ∀ X : ℝ, 3 ≤ X →
      |(simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X| ≤
        K * (X / Real.sqrt (Real.log X)) := by
  let T₀ : ℝ := max (max (b : ℝ) 7 + 1) 64
  let C_b : ℝ := max 2 (Real.sqrt (2 * (b : ℝ))) * ((b : ℝ) + 1)
  let K : ℝ := max T₀ (3 * C_b + 1 + 4 * ((b : ℝ) + 1))
  have hT₀_ge : 64 ≤ T₀ := le_max_right _ _
  refine ⟨K, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64) (hT₀_ge.trans (le_max_left _ _)),
    fun S hS X hX ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have ht_pos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  set t := Real.sqrt (Real.log X)
  have hdiv_pos : 0 < X / t := div_pos (by linarith) ht_pos
  by_cases ht : t < T₀
  · have hQ0 : 0 ≤ (simultaneousSquarefreeCount b S X : ℝ) := Nat.cast_nonneg _
    have hQX : (simultaneousSquarefreeCount b S X : ℝ) ≤ X :=
      (Nat.cast_le.mpr (simultaneousSquarefreeCount_le_floor b S X)).trans (Nat.floor_le hX0)
    have hC0 : 0 ≤ eulerProductConst b S * X := mul_nonneg (eulerProductConst_nonneg b S) hX0
    have hCX : eulerProductConst b S * X ≤ X :=
      (mul_le_mul_of_nonneg_right (eulerProductConst_le_one b S) hX0).trans_eq (one_mul X)
    have habs_X : |(simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X| ≤ X :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |(simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X|
        ≤ X := habs_X
      _ = t * (X / t) := (mul_div_cancel₀ _ ht_pos.ne').symm
      _ ≤ K * (X / t) := mul_le_mul_of_nonneg_right (ht.le.trans (le_max_left _ _)) hdiv_pos.le
  · push Not at ht
    have ht64 : 64 ≤ t := hT₀_ge.trans ht
    set z : ℝ := (⌊t⌋₊ : ℝ)
    have hz_ge_max : max (b : ℝ) 7 ≤ z := by
      linarith [(le_max_left _ _).trans ht, Nat.lt_floor_add_one t]
    have hbz : (b : ℝ) ≤ z := (le_max_left _ _).trans hz_ge_max
    have hz2 : 2 ≤ z := by linarith [(le_max_right _ _).trans hz_ge_max]
    have hz_half : t / 2 ≤ z := by linarith [Nat.lt_floor_add_one t]
    have hcard_S : (S.card : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS).trans_eq (card_baseDigits b)
    have hndvd : ∀ p : ℕ, p.Prime → z < (p : ℝ) → ¬ p ∣ b := fun p _ hpz hdvd ↦ by
      have : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd
      linarith
    have hXz_le : X / z ≤ 2 * (X / t) := by
      calc X / z ≤ X / (t / 2) := div_le_div_of_nonneg_left hX0 (by linarith) hz_half
        _ = 2 * (X / t) := by ring
    rcases sqrt_X_and_primorialSqReal_le_div_sqrt_log hX ht64 with ⟨hsqrt_le, hprim_le⟩
    have hA := abs_simultaneousSquarefreeCount_sub_siftedCount_le
      (by omega : 1 ≤ b) hS hz2 hndvd (by linarith : 1 ≤ X)
    have hA' : |(simultaneousSquarefreeCount b S X : ℝ) - (siftedCount b S X z : ℝ)| ≤
        3 * C_b * (X / t) := by
      have hc_le : max 2 (Real.sqrt (2 * (b : ℝ))) * ((S.card : ℝ) + 1) ≤ C_b :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc |(simultaneousSquarefreeCount b S X : ℝ) - (siftedCount b S X z : ℝ)|
          ≤ C_b * (X / z + Real.sqrt X) :=
            hA.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))
        _ ≤ C_b * (2 * (X / t) + X / t) :=
            mul_le_mul_of_nonneg_left (add_le_add hXz_le hsqrt_le) (by positivity)
        _ = 3 * C_b * (X / t) := by ring
    have hB : |(siftedCount b S X z : ℝ) - truncatedEulerProduct b z S * X| ≤ X / t :=
      (abs_siftedCount_sub_truncatedEulerProduct_mul_le b S hX0 z).trans hprim_le
    have hC_raw := abs_eulerProductConst_sub_truncatedEulerProduct_le
      (by omega : 0 < b) S (max_le hbz hz2)
    have hC : |truncatedEulerProduct b z S * X - eulerProductConst b S * X| ≤
        4 * ((b : ℝ) + 1) * (X / t) := by
      rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hX0]
      calc |eulerProductConst b S - truncatedEulerProduct b z S| * X
          ≤ (2 * ((S.card : ℝ) + 1) / z) * X := mul_le_mul_of_nonneg_right hC_raw hX0
        _ = 2 * ((S.card : ℝ) + 1) * (X / z) := by ring
        _ ≤ 2 * ((b : ℝ) + 1) * (2 * (X / t)) :=
            mul_le_mul (by linarith) hXz_le (by positivity) (by positivity)
        _ = 4 * ((b : ℝ) + 1) * (X / t) := by ring
    have h1 := abs_sub_le (simultaneousSquarefreeCount b S X : ℝ)
      (siftedCount b S X z : ℝ) (eulerProductConst b S * X)
    have h2 := abs_sub_le (siftedCount b S X z : ℝ)
      (truncatedEulerProduct b z S * X) (eulerProductConst b S * X)
    calc |(simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X|
        ≤ 3 * C_b * (X / t) + X / t + 4 * ((b : ℝ) + 1) * (X / t) := by linarith
      _ = (3 * C_b + 1 + 4 * ((b : ℝ) + 1)) * (X / t) := by ring
      _ ≤ K * (X / t) := mul_le_mul_of_nonneg_right (le_max_right _ _) hdiv_pos.le

/-- Quantitative asymptotic for $Q_{b,S}(X)$ in any base `b ≥ 2`: for every digit subset
`S ⊆ baseDigits b`, there exists `K > 0` such that for all `X ≥ 3`,
`|(simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X| ≤`
`K * (X / Real.sqrt (Real.log X))`. -/
theorem simultaneousSquarefreeCount_asymptotic {b : ℕ} (hb : 2 ≤ b)
    {S : Finset ℕ} (hS : S ⊆ baseDigits b) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      |(simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X| ≤
        K * (X / Real.sqrt (Real.log X)) := by
  rcases simultaneousSquarefreeCount_asymptotic_uniform hb with ⟨K, hK, hbound⟩
  exact ⟨K, hK, hbound S hS⟩

/-- Big-`O` asymptotic `Q_{b,S}(X) - C_b(S) * X = O(X / √(log X))` as `X → ∞` for any base
`b ≥ 2` and `S ⊆ baseDigits b`. -/
theorem isBigO_simultaneousSquarefreeCount {b : ℕ} (hb : 2 ≤ b)
    {S : Finset ℕ} (hS : S ⊆ baseDigits b) :
    (fun X : ℝ ↦ (simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X)
      =O[Filter.atTop] (fun X : ℝ ↦ X / Real.sqrt (Real.log X)) := by
  rcases simultaneousSquarefreeCount_asymptotic hb hS with ⟨K, -, hbound⟩
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX
  have hX0 : 0 ≤ X := by linarith
  have hrhs_nn : 0 ≤ X / Real.sqrt (Real.log X) :=
    div_nonneg hX0 (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  exact hbound X hX

/-- Quantitative asymptotic for the decimal simultaneous square-free counting function $Q_S(X)$
valid for all `X ≥ 3` and any `S ⊆ decimalDigits`. -/
theorem decimalSimultaneousSquarefreeCount_asymptotic {S : Finset ℕ}
    (hS : S ⊆ decimalDigits) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      |(decimalSimultaneousSquarefreeCount S X : ℝ) - decimalEulerProductConst S * X| ≤
        K * (X / Real.sqrt (Real.log X)) :=
  simultaneousSquarefreeCount_asymptotic (by norm_num : 2 ≤ 10) hS

/-- Big-`O` asymptotic `Q_S(X) - C(S) * X = O(X / √(log X))` as `X → ∞` for any
`S ⊆ decimalDigits`. -/
theorem isBigO_decimalSimultaneousSquarefreeCount {S : Finset ℕ}
    (hS : S ⊆ decimalDigits) :
    (fun X : ℝ ↦
      (decimalSimultaneousSquarefreeCount S X : ℝ) - decimalEulerProductConst S * X)
      =O[Filter.atTop] (fun X : ℝ ↦ X / Real.sqrt (Real.log X)) :=
  isBigO_simultaneousSquarefreeCount (by norm_num : 2 ≤ 10) hS

end SimultaneousSquarefreeAsymptotics

/-! ### Quantitative Inclusion-Exclusion Asymptotic and Positivity of `c_dead(b)` -/

section PositivityAndMainTheorems

private theorem deadEndCount_sub_deadEndDensity_mul_le {b : ℕ} (hb : 2 ≤ b) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      |(deadEndCount b X : ℝ) - deadEndDensity b * X| ≤
        K * (X / Real.sqrt (Real.log X)) := by
  rcases simultaneousSquarefreeCount_asymptotic_uniform hb with ⟨K₀, hK₀, hQ⟩
  let N_pow : ℝ := ((baseDigits b).powerset.card : ℝ)
  have hN_pos : 0 < N_pow := by
    dsimp only [N_pow]
    exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
  refine ⟨N_pow * K₀, mul_pos hN_pos hK₀, fun X hX ↦ ?_⟩
  have hdiff : (deadEndCount b X : ℝ) - deadEndDensity b * X =
      ∑ S ∈ (baseDigits b).powerset,
        (-1 : ℝ) ^ S.card *
          ((simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X) := by
    rw [deadEndCount_real_eq_sum_powerset, deadEndDensity_def, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hdiff]
  calc |∑ S ∈ (baseDigits b).powerset,
        (-1 : ℝ) ^ S.card *
          ((simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X)|
      ≤ ∑ S ∈ (baseDigits b).powerset,
          |(-1 : ℝ) ^ S.card *
            ((simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ (baseDigits b).powerset,
          |(simultaneousSquarefreeCount b S X : ℝ) - eulerProductConst b S * X| := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ _S ∈ (baseDigits b).powerset, (K₀ * (X / Real.sqrt (Real.log X))) :=
        Finset.sum_le_sum fun S hS ↦ hQ S (Finset.mem_powerset.mp hS) X hX
    _ = (N_pow * K₀) * (X / Real.sqrt (Real.log X)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private noncomputable def largePrimeSeq (b : ℕ) : ℕ → ℕ
  | 0 => (Nat.exists_infinite_primes (b + 1)).choose
  | i + 1 => (Nat.exists_infinite_primes (largePrimeSeq b i + 1)).choose

private lemma largePrimeSeq_prime (b : ℕ) : ∀ i : ℕ, (largePrimeSeq b i).Prime
  | 0 => (Nat.exists_infinite_primes (b + 1)).choose_spec.2
  | i + 1 => (Nat.exists_infinite_primes (largePrimeSeq b i + 1)).choose_spec.2

private lemma lt_largePrimeSeq_succ (b i : ℕ) :
    largePrimeSeq b i < largePrimeSeq b (i + 1) :=
  (Nat.exists_infinite_primes (largePrimeSeq b i + 1)).choose_spec.1

private lemma strictMono_largePrimeSeq (b : ℕ) : StrictMono (largePrimeSeq b) :=
  strictMono_nat_of_lt_succ (lt_largePrimeSeq_succ b)

private lemma lt_largePrimeSeq (b i : ℕ) : b < largePrimeSeq b i := by
  have h0 : b < largePrimeSeq b 0 :=
    (Nat.exists_infinite_primes (b + 1)).choose_spec.1
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact h0
  · exact h0.trans (strictMono_largePrimeSeq b hi)

private lemma sum_primesUpTo_one_div_sq_le (y : ℝ) :
    (∑ r ∈ primesUpTo y, 1 / (r : ℝ) ^ 2) ≤ 511 / 900 := by
  classical
  rw [(Finset.sum_filter_add_sum_filter_not (primesUpTo y)
    (fun r : ℕ ↦ r ≤ 6) (fun r : ℕ ↦ 1 / (r : ℝ) ^ 2)).symm]
  have hlow_sub : (primesUpTo y).filter (fun r : ℕ ↦ r ≤ 6) ⊆ ({2, 3, 5} : Finset ℕ) :=
    fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hry, hr6⟩
      have hrp : r.Prime := (mem_primesUpTo_iff.mp hry).1
      have := hrp.two_le
      interval_cases r <;> revert hrp <;> decide
  have hlow : (∑ r ∈ (primesUpTo y).filter (fun r : ℕ ↦ r ≤ 6), 1 / (r : ℝ) ^ 2) ≤ 361 / 900 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hlow_sub fun _ _ _ ↦ by positivity).trans
      (by norm_num)
  have hhigh : (∑ r ∈ (primesUpTo y).filter (fun r : ℕ ↦ ¬ r ≤ 6), 1 / (r : ℝ) ^ 2) ≤
      1 / (6 : ℝ) :=
    sum_nat_gt_one_div_sq_le_inv (by norm_num : 1 ≤ 6) _ fun r hr ↦ by
      have := (Finset.mem_filter.mp hr).2; omega
  linarith

private lemma exists_deadEnd_congruence {b : ℕ} (hb : 2 ≤ b) :
    ∃ M : ℕ, 4 ≤ M ∧ ∃ a₀ : ZMod M,
      (∀ n : ℕ, (n : ZMod M) = a₀ → Squarefree n → PaperLib.Nat.IsSquarefreeDeadEnd b n) ∧
      (∀ n r : ℕ, (n : ZMod M) = a₀ → r.Prime → r ^ 2 ∣ n → M.Coprime (r ^ 2)) := by
  classical
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hq_le_b : q ≤ b := Nat.le_of_dvd (by omega) hq_dvd
  let P : Fin b → ℕ := fun j ↦ if j.val = 0 then q else largePrimeSeq b (j.val - 1)
  have hP_prime : ∀ j : Fin b, (P j).Prime := fun j ↦ by
    dsimp only [P]; split_ifs with hj
    · exact hq_prime
    · exact largePrimeSeq_prime b (j.val - 1)
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    dsimp only [P] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso; have := lt_largePrimeSeq b (j.val - 1); omega
    · exfalso; have := lt_largePrimeSeq b (i.val - 1); omega
    · have := (strictMono_largePrimeSeq b).injective hij; exact Fin.ext (by omega)
  let M_j : Fin b → ℕ := fun j ↦ P j ^ 2
  let instNeZeroMj : ∀ j : Fin b, NeZero (M_j j) := fun j ↦ ⟨(pow_pos (hP_prime j).pos 2).ne'⟩
  have hMj_coprime : Pairwise fun i j : Fin b ↦ (M_j i).Coprime (M_j j) := fun i j hij ↦
    ((Nat.coprime_primes (hP_prime i) (hP_prime j)).mpr (hP_inj.ne hij)).pow 2 2
  have hP_gt_of_ne : ∀ j : Fin b, j.val ≠ 0 → b < P j := fun j hj ↦ by
    dsimp only [P]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact lt_largePrimeSeq b (j.val - 1)
  have hP_ndvd_of_ne : ∀ j : Fin b, j.val ≠ 0 → ¬ P j ∣ b := fun j hj hdvd ↦ by
    have := Nat.le_of_dvd (by omega) hdvd; have := hP_gt_of_ne j hj; omega
  let target : ∀ j : Fin b, ZMod (M_j j) := fun j ↦
    if hj : j.val = 0 then (P j : ZMod (M_j j))
    else -(j.val : ZMod (M_j j)) *
      ↑(isUnit_natCast_zmod_sq_of_prime_of_not_dvd (hP_prime j) (hP_ndvd_of_ne j hj)).unit⁻¹
  let A : ∀ j : Fin b, Finset (ZMod (M_j j)) := fun j ↦ {target j}
  let M : ℕ := ∏ j : Fin b, M_j j
  have hcard_crt : (@crtResidueFinset _ Finset.univ M_j instNeZeroMj A).card = 1 := by
    rw [@card_crtResidueFinset_fin b M_j instNeZeroMj hMj_coprime A]
    exact Finset.prod_eq_one fun _ _ ↦ Finset.card_singleton _
  obtain ⟨a₀, ha₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (@crtResidueFinset _
    Finset.univ M_j instNeZeroMj A).card)
  have ha₀_proj : ∀ (n : ℕ) (j : Fin b), (n : ZMod M) = a₀ → (n : ZMod (M_j j)) = target j :=
    fun n j hn ↦ by
      have hmem := (@mem_crtResidueFinset _ Finset.univ M_j instNeZeroMj A a₀).mp
        ha₀_mem j (Finset.mem_univ j)
      rw [Finset.mem_singleton] at hmem
      have hcast := congrArg (ZMod.castHom
        (Finset.dvd_prod_of_mem M_j (Finset.mem_univ j)) (ZMod (M_j j))) hn
      rwa [map_natCast, hmem] at hcast
  let j₀ : Fin b := ⟨0, by omega⟩
  have hM_ge_four : 4 ≤ M := by
    have hM_pos : 0 < M := Finset.prod_pos fun j _ ↦ pow_pos (hP_prime j).pos 2
    have h4 : 4 ≤ M_j j₀ := by have := (hP_prime j₀).two_le; dsimp only [M_j]; nlinarith
    exact h4.trans (Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem M_j (Finset.mem_univ j₀)))
  have hnot_pj_sq_dvd : ∀ (n : ℕ) (j : Fin b), (n : ZMod M) = a₀ → ¬ P j ^ 2 ∣ n :=
    fun n j hn hdvd ↦ by
      have hproj := ha₀_proj n j hn
      rw [(ZMod.natCast_eq_zero_iff n (P j ^ 2)).mpr hdvd] at hproj
      dsimp only [target] at hproj
      split_ifs at hproj with hj
      · have hp_dvd := (ZMod.natCast_eq_zero_iff (P j) (P j ^ 2)).mp hproj.symm
        have := (hP_prime j).two_le; have := Nat.le_of_dvd (by omega) hp_dvd; nlinarith
      · set hu := isUnit_natCast_zmod_sq_of_prime_of_not_dvd (hP_prime j) (hP_ndvd_of_ne j hj)
        have hmul := congrArg (fun x : ZMod (M_j j) ↦ x * (↑hu.unit : ZMod (M_j j))) hproj.symm
        simp only [mul_assoc, Units.inv_mul, mul_one, zero_mul, neg_eq_zero] at hmul
        have hd_dvd := (ZMod.natCast_eq_zero_iff j.val (P j ^ 2)).mp hmul
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hd_dvd
        have := hP_gt_of_ne j hj; have := j.isLt; have := Nat.le_self_pow two_ne_zero (P j)
        omega
  refine ⟨M, hM_ge_four, a₀, ?_, ?_⟩
  · intro n hn hsqf
    rw [PaperLib.Nat.isSquarefreeDeadEnd_iff]
    refine ⟨hsqf, fun d hdb ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hproj := ha₀_proj n j₀ hn
      have hj₀_val : j₀.val = 0 := rfl
      have htarget0 : target j₀ = (P j₀ : ZMod (M_j j₀)) := by
        dsimp only [target]; exact dite_eq_left_iff.mpr fun h ↦ absurd hj₀_val h
      rw [htarget0] at hproj
      have hcast_q := congrArg
        (ZMod.castHom (dvd_pow_self (P j₀) two_ne_zero) (ZMod (P j₀))) hproj
      simp only [map_natCast, ZMod.natCast_self] at hcast_q
      have hPj_dvd_n : P j₀ ∣ n := (ZMod.natCast_eq_zero_iff n (P j₀)).mp hcast_q
      rw [show P j₀ = q by dsimp only [P]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj₀_val h]
        at hPj_dvd_n
      have hqsq_dvd : q ^ 2 ∣ b * n + 0 := by rw [add_zero, sq]; exact mul_dvd_mul hq_dvd hPj_dvd_n
      exact fun hsq0 ↦ not_prime_sq_dvd_of_squarefree hq_prime hsq0 hqsq_dvd
    · let jd : Fin b := ⟨d, hdb⟩
      have hjd_ne : jd.val ≠ 0 := Nat.ne_of_gt hd_pos
      have hproj := ha₀_proj n jd hn
      have htarget_d : target jd = -(jd.val : ZMod (M_j jd)) *
          ↑(isUnit_natCast_zmod_sq_of_prime_of_not_dvd (hP_prime jd)
            (hP_ndvd_of_ne jd hjd_ne)).unit⁻¹ := by
        dsimp only [target]
        split_ifs with h
        · exact absurd h hjd_ne
        · rfl
      rw [htarget_d] at hproj
      set hu := isUnit_natCast_zmod_sq_of_prime_of_not_dvd (hP_prime jd) (hP_ndvd_of_ne jd hjd_ne)
      have hbn : (b : ZMod (M_j jd)) * (n : ZMod (M_j jd)) + (d : ZMod (M_j jd)) = 0 := by
        have hmul : (b : ZMod (M_j jd)) * (-(d : ZMod (M_j jd)) * ↑hu.unit⁻¹) =
            -(d : ZMod (M_j jd)) := by
          calc (b : ZMod (M_j jd)) * (-(d : ZMod (M_j jd)) * ↑hu.unit⁻¹)
              = -(d : ZMod (M_j jd)) * ((b : ZMod (M_j jd)) * ↑hu.unit⁻¹) := by ring
            _ = -(d : ZMod (M_j jd)) * ((↑hu.unit : ZMod (M_j jd)) * ↑hu.unit⁻¹) := by
                rw [IsUnit.unit_spec hu]
            _ = -(d : ZMod (M_j jd)) := by rw [Units.mul_inv, mul_one]
        rw [hproj]
        change (b : ZMod (M_j jd)) * (-(d : ZMod (M_j jd)) * ↑hu.unit⁻¹) + (d : ZMod (M_j jd)) = 0
        rw [hmul, neg_add_cancel]
      have hdvd_bnd : P jd ^ 2 ∣ b * n + d :=
        (ZMod.natCast_eq_zero_iff (b * n + d) (P jd ^ 2)).mp (by push_cast; exact hbn)
      exact fun hsqd ↦ not_prime_sq_dvd_of_squarefree (hP_prime jd) hsqd hdvd_bnd
  · intro n r hn hr hr_sq_dvd
    have hr_ndvd_M : ¬ r ∣ M := fun hrM ↦ by
      have hdvd_prod : ∀ s : Finset (Fin b), r ∣ ∏ j ∈ s, M_j j → ∃ j ∈ s, r ∣ M_j j := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          intro h1; have := hr.two_le; have := Nat.le_of_dvd one_pos (by simpa using h1); omega
        | insert j s hj ih =>
          rw [Finset.prod_insert hj, hr.dvd_mul]; rintro (h1 | h2)
          · exact ⟨j, Finset.mem_insert_self j s, h1⟩
          · rcases ih h2 with ⟨k, hk, h3⟩; exact ⟨k, Finset.mem_insert_of_mem hk, h3⟩
      obtain ⟨j, -, hr_dvd_Mj⟩ := hdvd_prod Finset.univ hrM
      have hr_eq : r = P j :=
        (Nat.prime_dvd_prime_iff_eq hr (hP_prime j)).mp (hr.dvd_of_dvd_pow hr_dvd_Mj)
      exact hnot_pj_sq_dvd n j hn (hr_eq ▸ hr_sq_dvd)
    exact ((hr.coprime_iff_not_dvd.mpr hr_ndvd_M).pow_left 2).symm

/-- For every base `b ≥ 2`, the asymptotic dead-end density constant `deadEndDensity b` is
strictly positive. -/
theorem deadEndDensity_pos {b : ℕ} (hb : 2 ≤ b) : 0 < deadEndDensity b := by
  classical
  obtain ⟨M, hM4, a₀, hdead, hcop_fn⟩ := exists_deadEnd_congruence hb
  have hM_pos : 0 < M := by omega
  have hM_r_pos : 0 < (M : ℝ) := by exact_mod_cast hM_pos
  have hM4_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
  have hlower : ∀ X : ℝ, 1 ≤ X →
      (389 / (900 * (M : ℝ))) * X - Real.sqrt X - 1 ≤ (deadEndCount b X : ℝ) := fun X hX ↦ by
    have hX0 : 0 ≤ X := by linarith
    let T_all := (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) = a₀
    let T_good := (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) = a₀ ∧ Squarefree n
    let T_bad := (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) = a₀ ∧ ¬ Squarefree n
    have hall_le : T_all.card ≤ T_good.card + T_bad.card := by
      have hsub : T_all ⊆ T_good ∪ T_bad := fun n hn ↦ by
        rw [Finset.mem_union]; have hn' := Finset.mem_filter.mp hn
        by_cases hsq : Squarefree n
        · exact Or.inl (Finset.mem_filter.mpr ⟨hn'.1, hn'.2, hsq⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hn'.1, hn'.2, hsq⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hgood_le : T_good.card ≤ deadEndCount b X := by
      rw [deadEndCount_def]; refine Finset.card_le_card fun n hn ↦ ?_
      rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hdead n hn.2.1 hn.2.2⟩
    have hall_low : X / (M : ℝ) - 1 ≤ (T_all.card : ℝ) := by
      simpa [residueCountInIcc_def] using div_sub_one_le_residueCountInIcc hM_pos a₀ hX0
    let R_bad := (primesUpTo (Real.sqrt X)).filter fun r : ℕ ↦ M.Coprime (r ^ 2)
    let badForR : ℕ → Finset ℕ := fun r ↦
      (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) = a₀ ∧ r ^ 2 ∣ n
    have hbad_cover : T_bad ⊆ R_bad.biUnion badForR := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hn_icc, hna₀, hnsq⟩
      rcases exists_prime_sq_dvd_of_not_squarefree hnsq with ⟨r, hr, hrdvd⟩
      rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnX⟩
      have hrsq_le : (r : ℝ) ^ 2 ≤ X := by
        have hcast : ((r ^ 2 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
          exact_mod_cast (Nat.le_of_dvd hn1 hrdvd).trans hnX
        push_cast at hcast; exact hcast.trans (Nat.floor_le hX0)
      have hr_sqrt : (r : ℝ) ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg r)]; exact Real.sqrt_le_sqrt hrsq_le
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr
        ⟨mem_primesUpTo_iff.mpr ⟨hr, hr_sqrt⟩, hcop_fn n r hna₀ hr hrdvd⟩,
        Finset.mem_filter.mpr ⟨hn_icc, hna₀, hrdvd⟩⟩
    have hbad_r_le : ∀ r ∈ R_bad,
        ((badForR r).card : ℝ) ≤ (X / (M : ℝ)) * (1 / (r : ℝ) ^ 2) + 1 := fun r hr_mem ↦ by
      rcases Finset.mem_filter.mp hr_mem with ⟨hry, hcop⟩
      have hr : r.Prime := (mem_primesUpTo_iff.mp hry).1
      let e := ZMod.chineseRemainder hcop
      let c_r : ZMod (M * r ^ 2) := e.symm (a₀, 0)
      have hsub_r : badForR r ⊆
          (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod (M * r ^ 2)) = c_r := fun n hn ↦ by
        rw [Finset.mem_filter] at hn ⊢; refine ⟨hn.1, ?_⟩
        have he : e (n : ZMod (M * r ^ 2)) = (a₀, 0) := by
          rw [map_natCast]; exact Prod.ext hn.2.1 ((ZMod.natCast_eq_zero_iff n (r ^ 2)).mpr hn.2.2)
        calc (n : ZMod (M * r ^ 2)) = e.symm (e (n : ZMod (M * r ^ 2))) :=
              (e.symm_apply_apply _).symm
          _ = c_r := congrArg e.symm he
      have hres := residueCountInIcc_le_div_add_one (mul_pos hM_pos (pow_pos hr.pos 2)) c_r hX0
      rw [residueCountInIcc_def, show X / ((M * r ^ 2 : ℕ) : ℝ) + 1 =
        (X / (M : ℝ)) * (1 / (r : ℝ) ^ 2) + 1 by push_cast; ring] at hres
      exact (show _ ≤ _ by exact_mod_cast Finset.card_le_card hsub_r).trans hres
    have hTbad_le : (T_bad.card : ℝ) ≤ (X / (M : ℝ)) * (511 / 900) + Real.sqrt X := by
      have hc2 : (T_bad.card : ℝ) ≤ ∑ r ∈ R_bad, ((badForR r).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_cover).trans Finset.card_biUnion_le
      have hsum_R : (∑ r ∈ R_bad, 1 / (r : ℝ) ^ 2) ≤ 511 / 900 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity).trans (sum_primesUpTo_one_div_sq_le (Real.sqrt X))
      have hcard_R : (R_bad.card : ℝ) ≤ Real.sqrt X := by
        have hc_nat : R_bad.card ≤ ⌊Real.sqrt X⌋₊ := by
          dsimp only [R_bad]
          rw [primesUpTo_def]
          exact (Finset.card_filter_le _ _).trans
            ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))
        exact (Nat.cast_le.mpr hc_nat).trans (Nat.floor_le (Real.sqrt_nonneg X))
      calc (T_bad.card : ℝ)
          ≤ ∑ r ∈ R_bad, ((X / (M : ℝ)) * (1 / (r : ℝ) ^ 2) + 1) :=
            hc2.trans (Finset.sum_le_sum hbad_r_le)
        _ = (X / (M : ℝ)) * (∑ r ∈ R_bad, 1 / (r : ℝ) ^ 2) + (R_bad.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (X / (M : ℝ)) * (511 / 900) + Real.sqrt X :=
            add_le_add (mul_le_mul_of_nonneg_left hsum_R (div_nonneg hX0 hM_r_pos.le)) hcard_R
    have hall_le_r : (T_all.card : ℝ) ≤ (deadEndCount b X : ℝ) + (T_bad.card : ℝ) := by
      exact_mod_cast hall_le.trans (Nat.add_le_add_right hgood_le _)
    have hmain_alg : X / (M : ℝ) - 1 - ((X / (M : ℝ)) * (511 / 900) + Real.sqrt X) =
        (389 / (900 * (M : ℝ))) * X - Real.sqrt X - 1 := by ring
    linarith
  rcases deadEndCount_sub_deadEndDensity_mul_le hb with ⟨K, hK_pos, hasymp⟩
  let t : ℝ := (4000 * max K 1) * (M : ℝ)
  have ht_ge_4000M : 4000 * (M : ℝ) ≤ t := by dsimp only [t]; nlinarith [le_max_right K 1]
  have ht_ge_4000KM : 4000 * K * (M : ℝ) ≤ t := by dsimp only [t]; nlinarith [le_max_left K 1]
  have ht_ge_16 : 16 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  let X : ℝ := Real.exp (t ^ 2)
  have hX_pos : 0 < X := Real.exp_pos _
  have hX_ge_3 : 3 ≤ X := by nlinarith [Real.add_one_le_exp (t ^ 2)]
  have hsqrt_logX : Real.sqrt (Real.log X) = t := by
    dsimp only [X]; rw [Real.log_exp, Real.sqrt_sq ht_pos.le]
  have hsqrtX_ge_t : t ≤ Real.sqrt X := by
    have hsq : Real.exp (t ^ 2 / 2) ^ 2 = X := by
      dsimp only [X]; rw [← Real.exp_nat_mul, show (2 : ℕ) * (t ^ 2 / 2) = t ^ 2 by ring]
    have hsqrtX_eq : Real.sqrt X = Real.exp (t ^ 2 / 2) := by
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsqrtX_eq]; exact (by nlinarith : t ≤ t ^ 2 / 2 + 1).trans (Real.add_one_le_exp (t ^ 2 / 2))
  have hsqrtX_pos : 0 < Real.sqrt X := lt_of_lt_of_le ht_pos hsqrtX_ge_t
  have hsqrtX_bound : Real.sqrt X ≤ (1 / (4000 * (M : ℝ))) * X := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc Real.sqrt X * (4000 * (M : ℝ))
        ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left (ht_ge_4000M.trans hsqrtX_ge_t) hsqrtX_pos.le
      _ = X := Real.mul_self_sqrt hX_pos.le
  have hone_bound : 1 ≤ (1 / (4000 * (M : ℝ))) * X :=
    (by linarith : (1 : ℝ) ≤ Real.sqrt X).trans hsqrtX_bound
  have herr_bound : K * (X / t) ≤ (1 / (4000 * (M : ℝ))) * X := by
    rw [show K * (X / t) = (K / t) * X by ring]
    refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
    rw [div_le_div_iff₀ ht_pos (by positivity)]; linarith
  have hasymp_X := hasymp X hX_ge_3
  rw [hsqrt_logX] at hasymp_X
  have hlow_X := hlower X (by linarith)
  have hupper_D : (deadEndCount b X : ℝ) - K * (X / t) ≤ deadEndDensity b * X := by
    linarith [(abs_sub_le_iff.mp hasymp_X).1]
  have hexp_lhs : (389 / (900 * (M : ℝ)) - 3 / (4000 * (M : ℝ))) * X =
      (389 / (900 * (M : ℝ))) * X - 3 * ((1 / (4000 * (M : ℝ))) * X) := by ring
  have hpos_mul : (389 / (900 * (M : ℝ)) - 3 / (4000 * (M : ℝ))) * X ≤ deadEndDensity b * X := by
    linarith
  have hcoef_pos : 0 < 389 / (900 * (M : ℝ)) - 3 / (4000 * (M : ℝ)) := by
    rw [show 389 / (900 * (M : ℝ)) - 3 / (4000 * (M : ℝ)) = 15533 / (36000 * (M : ℝ)) by ring]
    positivity
  exact (mul_pos_iff_of_pos_right hX_pos).mp
    (lt_of_lt_of_le (mul_pos hcoef_pos hX_pos) hpos_mul)

/-- The decimal dead-end density constant `decimalDeadEndDensity` is strictly positive. -/
theorem decimalDeadEndDensity_pos : 0 < decimalDeadEndDensity :=
  deadEndDensity_pos (by norm_num : 2 ≤ 10)

private lemma tendsto_sqrt_log_atTop :
    Tendsto (fun X : ℝ ↦ Real.sqrt (Real.log X)) Filter.atTop Filter.atTop := by
  have hsqrt : Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨max 0 B ^ 2, fun y hy ↦ ?_⟩
    have h1 : max 0 B ≤ Real.sqrt y := by
      rw [← Real.sqrt_sq (le_max_left 0 B)]
      exact Real.sqrt_le_sqrt hy
    exact (le_max_right 0 B).trans h1
  exact hsqrt.comp Real.tendsto_log_atTop

/-- Main base-`b` dead-end asymptotic: for every integer base `b ≥ 2`, the density constant
`deadEndDensity b` is strictly positive and there exists `K > 0` such that for all `X ≥ 3`,
`|(deadEndCount b X : ℝ) - deadEndDensity b * X| ≤ K * (X / Real.sqrt (Real.log X))`. -/
theorem deadEndCount_asymptotic {b : ℕ} (hb : 2 ≤ b) :
    0 < deadEndDensity b ∧
      ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
        |(deadEndCount b X : ℝ) - deadEndDensity b * X| ≤
          K * (X / Real.sqrt (Real.log X)) :=
  ⟨deadEndDensity_pos hb, deadEndCount_sub_deadEndDensity_mul_le hb⟩

/-- Big-`O` asymptotic `D_b(X) - c_dead(b) * X = O(X / √(log X))` as `X → ∞` for every base
`b ≥ 2`. -/
theorem isBigO_deadEndCount {b : ℕ} (hb : 2 ≤ b) :
    (fun X : ℝ ↦ (deadEndCount b X : ℝ) - deadEndDensity b * X) =O[Filter.atTop]
      (fun X : ℝ ↦ X / Real.sqrt (Real.log X)) := by
  rcases deadEndCount_sub_deadEndDensity_mul_le hb with ⟨K, -, hbound⟩
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX
  have hX0 : 0 ≤ X := by linarith
  have hrhs_nn : 0 ≤ X / Real.sqrt (Real.log X) := div_nonneg hX0 (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  exact hbound X hX

/-- Little-`o` asymptotic `D_b(X) - c_dead(b) * X = o(X)` as `X → ∞` for every base `b ≥ 2`. -/
theorem deadEndCount_asymptotic_isLittleO {b : ℕ} (hb : 2 ≤ b) :
    (fun X : ℝ ↦ (deadEndCount b X : ℝ) - deadEndDensity b * X) =o[Filter.atTop]
      (fun X : ℝ ↦ X) := by
  refine (isBigO_deadEndCount hb).trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have ht0 : Tendsto (fun X : ℝ ↦ (1 : ℝ) / Real.sqrt (Real.log X))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_log_atTop
    refine ht0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX
    have hX_ne : X ≠ 0 := by linarith
    field_simp [hX_ne]
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX hX0
    linarith

/-- Natural density convergence `(deadEndCount b X : ℝ) / X → deadEndDensity b` as `X → ∞`
for every base `b ≥ 2`. -/
theorem tendsto_deadEndCount_div {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun X : ℝ ↦ (deadEndCount b X : ℝ) / X) Filter.atTop
      (𝓝 (deadEndDensity b)) := by
  have h_little := (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX hX0
    linarith)).mp (deadEndCount_asymptotic_isLittleO hb)
  have h_add := h_little.add (tendsto_const_nhds (x := deadEndDensity b))
  rw [zero_add] at h_add
  refine h_add.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX
  have hX_ne : X ≠ 0 := by linarith
  field_simp [hX_ne]
  ring

/-- Main decimal dead-end asymptotic: `decimalDeadEndDensity > 0` and there exists `K > 0` such
that for all `X ≥ 3`,
`|(decimalDeadEndCount X : ℝ) - decimalDeadEndDensity * X| ≤ K * (X / Real.sqrt (Real.log X))`. -/
theorem decimalDeadEndCount_asymptotic :
    0 < decimalDeadEndDensity ∧
      ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
        |(decimalDeadEndCount X : ℝ) - decimalDeadEndDensity * X| ≤
          K * (X / Real.sqrt (Real.log X)) :=
  deadEndCount_asymptotic (by norm_num : 2 ≤ 10)

/-- Big-`O` asymptotic `D(X) - c_dead * X = O(X / √(log X))` as `X → ∞` in base `10`. -/
theorem isBigO_decimalDeadEndCount :
    (fun X : ℝ ↦ (decimalDeadEndCount X : ℝ) - decimalDeadEndDensity * X) =O[Filter.atTop]
      (fun X : ℝ ↦ X / Real.sqrt (Real.log X)) :=
  isBigO_deadEndCount (by norm_num : 2 ≤ 10)

/-- Little-`o` asymptotic `D(X) - c_dead * X = o(X)` as `X → ∞` in base `10`. -/
theorem decimalDeadEndCount_asymptotic_isLittleO :
    (fun X : ℝ ↦ (decimalDeadEndCount X : ℝ) - decimalDeadEndDensity * X) =o[Filter.atTop]
      (fun X : ℝ ↦ X) :=
  deadEndCount_asymptotic_isLittleO (by norm_num : 2 ≤ 10)

/-- Natural density convergence `(decimalDeadEndCount X : ℝ) / X → decimalDeadEndDensity` as
`X → ∞` in base `10`. -/
theorem tendsto_decimalDeadEndCount_div :
    Tendsto (fun X : ℝ ↦ (decimalDeadEndCount X : ℝ) / X) Filter.atTop
      (𝓝 decimalDeadEndDensity) :=
  tendsto_deadEndCount_div (by norm_num : 2 ≤ 10)

end PositivityAndMainTheorems

end Papers.arxiv_2602_05095
