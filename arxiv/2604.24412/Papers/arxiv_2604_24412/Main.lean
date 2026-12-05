module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.Barrier
public import Papers.arxiv_2604_24412.FiniteH8Cert
public import Papers.arxiv_2604_24412.FiniteH8Shard0
public import Papers.arxiv_2604_24412.FiniteH8Shard1
public import Papers.arxiv_2604_24412.FiniteH8Shard2
public import Papers.arxiv_2604_24412.FiniteH8Shard3
public import Papers.arxiv_2604_24412.FiniteH8Shard4
public import Papers.arxiv_2604_24412.FiniteH8Shard5
public import Papers.arxiv_2604_24412.FiniteH8Shard6
public import Papers.arxiv_2604_24412.FiniteH8Shard7
public import Papers.arxiv_2604_24412.FiniteSmall4567
public import Papers.arxiv_2604_24412.Random

/-!
# Main Theorems for `arXiv:2604.24412v1`

This module combines the complement construction (`Complement.lean`), the probabilistic
construction for `h ≥ 9` (`Random.lean`), and the exhaustive finite certificates for `4 ≤ h ≤ 8`
(`FiniteSmall4567.lean`, `FiniteH8Cert.lean`, `FiniteH8Shard0..7.lean`) to prove the small-`h`
witness lemma, the main `(2h - 1)`-uniformity theorem for `h ≥ 4`, and the combined `h ≥ 3`
corollary of *"Note on polychromatic coloring of hereditary hypergraph families II"*
(`arXiv:2604.24412v1`).

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8`, `propertyK2_h8`, `propertyK3_h8`,
  `card_appendixFamily_h8`, `card_complementAux_h8`: assembled `h = 8` witness properties and
  exact cardinalities `|K_8| = 230726`, `|G_8| = 259588`.
- `Papers.arxiv_2604_24412.appendixWitnessFamily`: deterministic SplitMix64 family `K_h` for
  `4 ≤ h ≤ 8`.
- `Papers.arxiv_2604_24412.propertyK123_appendixWitnessFamily_small`,
  `Papers.arxiv_2604_24412.exists_K_of_four_le_le_eight`,
  `Papers.arxiv_2604_24412.exists_K_of_four_le`,
  `Papers.arxiv_2604_24412.exists_K_of_four_le_of_card`.
- `Papers.arxiv_2604_24412.exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring`,
  `Papers.arxiv_2604_24412.exists_two_mul_sub_one_uniform_isTwoColorable`,
  `Papers.arxiv_2604_24412.exists_two_mul_sub_one_uniform_hasPropertyB`:
  main `(2h - 1)`-uniformity theorem for every integer `h ≥ 4`.
- `Papers.arxiv_2604_24412.exists_two_mul_sub_one_uniform_of_three_le`: combined theorem for
  every integer `h ≥ 3`.

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`:
  - Lemma `\ref{lem:small}` (`propertyK123_appendixWitnessFamily_small`,
    `exists_K_of_four_le_le_eight`),
  - Theorem `\ref{thm:main}` (`exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring`,
    `exists_two_mul_sub_one_uniform_isTwoColorable`,
    `exists_two_mul_sub_one_uniform_hasPropertyB`),
  - Introduction corollary combining Theorems `\ref{thm:h3}` and `\ref{thm:main}`
    (`exists_two_mul_sub_one_uniform_of_three_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

section FastBitsetK3

private def poolSize : StarPool → ℕ
  | .lf => 0
  | .nd _ _ _ l r => 1 + poolSize l + poolSize r

private def poolGet : StarPool → ℕ → ℕ × ℕ
  | .lf, _ => (0, 0)
  | .nd u e _ _ _, 0 => (u, e)
  | .nd _ _ _ l r, i + 1 =>
    if i < poolSize l then poolGet l i else poolGet r (i - poolSize l)

private def flatPool : StarPool → StarPool
  | .lf => .lf
  | .nd u e _ l r => .nd u e (2 ^ 23 - 1) (flatPool l) (flatPool r)

private noncomputable def colOfPool (bit : ℕ) (p : StarPool) : ℕ × ℕ :=
  StarPool.rec (motive := fun _ ↦ ℕ × ℕ)
    (1, 0)
    (fun _ e _ _ _ ihl ihr ↦
      Prod.rec (motive := fun _ ↦ ℕ × ℕ) (fun pl ml ↦
        Prod.rec (motive := fun _ ↦ ℕ × ℕ) (fun pr mr ↦
          let b := bif Nat.beq (Nat.land e bit) 0 then 0 else 1
          (2 * pl * pr, b + 2 * (ml + pl * mr))) ihr) ihl)
    p

private noncomputable def buildPoolCols (p : StarPool) (k : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ ↦ List (ℕ × ℕ))
    []
    (fun j ih ↦ (j, (colOfPool (2 ^ j) p).2) :: ih)
    k

private noncomputable def coverCols (cols : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
    (fun rem act ↦ Nat.rec (motive := fun _ ↦ Bool)
      (bif Nat.beq act 0 then false else true) (fun _ _ ↦ true) rem)
    (fun kc _ ih rem act ↦
      Nat.rec (motive := fun _ ↦ Bool) (bif Nat.beq act 0 then false else true)
        (fun r _ ↦
          bif Nat.ble (kc.1 + 2) (r + 1) then true
          else bif Nat.beq act 0 then false
          else bif ih (r + 1) act then ih r (Nat.land act kc.2)
          else false)
        rem)
    cols

private lemma flatPool_allValid {f : ℕ → Bool} :
    ∀ p : StarPool, (flatPool p).allValid f 23 8 = p.allValid f 23 8
  | .lf => rfl
  | .nd u e _ l r => by
    change (bif checkPairValid f 23 8 u e then
        bif (flatPool l).allValid f 23 8 then (flatPool r).allValid f 23 8 else false
      else false) =
      (bif checkPairValid f 23 8 u e then
        bif l.allValid f 23 8 then r.allValid f 23 8 else false
      else false)
    rw [flatPool_allValid l, flatPool_allValid r]

private lemma land_mask23_eq {y : ℕ} (hy : y < 2 ^ 23) :
    Nat.land (2 ^ 23 - 1) y = y := by
  apply Nat.eq_of_testBit_eq
  intro m
  change ((2 ^ 23 - 1) &&& y).testBit m = y.testBit m
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hm : m < 23
  · simp [hm]
  · have hlt : y < 2 ^ m :=
      lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega))
    have hyf : y.testBit m = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
      decide
    simp [hm, hyf]

private lemma flatPool_any_of_idx {y : ℕ} (hy : y < 2 ^ 23) :
    ∀ {p : StarPool} {idx : ℕ}, idx < poolSize p →
      Nat.land (poolGet p idx).1 y = 0 →
      Nat.land (poolGet p idx).2 y = y →
      (flatPool p).any y = true
  | .lf, _, hidx, _, _ => absurd hidx (Nat.not_lt_zero _)
  | .nd u e _ l r, idx, hidx, hu0, hey => by
    have hor : Nat.beq (Nat.land (2 ^ 23 - 1) y) y = true :=
      Nat.beq_eq.mpr (land_mask23_eq hy)
    change (bif Nat.beq (Nat.land (2 ^ 23 - 1) y) y then
      bif (bif Nat.beq (Nat.land u y) 0 then Nat.beq (Nat.land e y) y else false) then true
      else bif (flatPool l).any y then true
      else (flatPool r).any y
    else false) = true
    rw [hor, Bool.cond_true]
    cases idx with
    | zero =>
      simp only [poolGet] at hu0 hey
      rw [Nat.beq_eq.mpr hu0, Nat.beq_eq.mpr hey]
      rfl
    | succ i =>
      simp only [poolGet] at hu0 hey
      by_cases hiL : i < poolSize l
      · simp only [hiL, ↓reduceIte] at hu0 hey
        have hl := flatPool_any_of_idx hy hiL hu0 hey
        rw [hl]
        cases (bif Nat.beq (Nat.land u y) 0 then Nat.beq (Nat.land e y) y else false) <;> rfl
      · simp only [hiL, ↓reduceIte] at hu0 hey
        have hiR : i - poolSize l < poolSize r := by simp only [poolSize] at hidx; omega
        have hr := flatPool_any_of_idx hy hiR hu0 hey
        rw [hr]
        cases (bif Nat.beq (Nat.land u y) 0 then Nat.beq (Nat.land e y) y else false) <;>
          cases (flatPool l).any y <;> rfl

private lemma colOfPool_fst (bit : ℕ) : ∀ p : StarPool, (colOfPool bit p).1 = 2 ^ poolSize p
  | .lf => rfl
  | .nd _ _ _ l r => by
    have hl := colOfPool_fst bit l
    have hr := colOfPool_fst bit r
    change 2 * (colOfPool bit l).1 * (colOfPool bit r).1 = 2 ^ (1 + poolSize l + poolSize r)
    rw [hl, hr]
    ring

private lemma colOfPool_snd_lt (bit : ℕ) : ∀ p : StarPool, (colOfPool bit p).2 < 2 ^ poolSize p
  | .lf => Nat.zero_lt_one
  | .nd _ e _ l r => by
    have hl_fst := colOfPool_fst bit l
    have hl := colOfPool_snd_lt bit l
    have hr := colOfPool_snd_lt bit r
    let b : ℕ := bif Nat.beq (Nat.land e bit) 0 then 0 else 1
    have hb : b ≤ 1 := by
      dsimp only [b]
      cases Nat.beq (Nat.land e bit) 0 <;> decide
    change b + 2 * ((colOfPool bit l).2 + (colOfPool bit l).1 * (colOfPool bit r).2) <
      2 ^ (1 + poolSize l + poolSize r)
    rw [hl_fst, show 2 ^ (1 + poolSize l + poolSize r) =
      2 * (2 ^ poolSize l * 2 ^ poolSize r) by ring]
    nlinarith

private lemma testBit_add_two_mul {b x : ℕ} (hb : b < 2) :
    (b + 2 * x).testBit 0 = decide (b = 1) ∧
      ∀ i : ℕ, (b + 2 * x).testBit (i + 1) = x.testBit i := by
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [pow_zero, Nat.div_one, decide_eq_decide]
    omega
  · intro i
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have hdiv : (b + 2 * x) / 2 ^ (i + 1) = x / 2 ^ i := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
        show b + 2 * x = b + x * 2 by ring,
        Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hb, zero_add]
    rw [hdiv]

private lemma testBit_split_pow {ml mr L i : ℕ} (hml : ml < 2 ^ L) :
    (ml + 2 ^ L * mr).testBit i =
      if i < L then ml.testBit i else mr.testBit (i - L) := by
  by_cases hi : i < L
  · simp only [hi, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have hsplit : 2 ^ L * mr = 2 ^ i * (2 * (2 ^ (L - 1 - i) * mr)) := by
      have hL : L = i + 1 + (L - 1 - i) := by omega
      conv_lhs => rw [hL]
      ring
    rw [hsplit, show ml + 2 ^ i * (2 * (2 ^ (L - 1 - i) * mr)) =
        ml + (2 * (2 ^ (L - 1 - i) * mr)) * 2 ^ i by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    omega
  · simp only [hi, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have hsplit : 2 ^ i = 2 ^ L * 2 ^ (i - L) := by
      rw [← pow_add, show L + (i - L) = i by omega]
    rw [hsplit, ← Nat.div_div_eq_div_mul,
      show ml + 2 ^ L * mr = ml + mr * 2 ^ L by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hml, zero_add]

private lemma testBit_colOfPool_snd (j : ℕ) :
    ∀ (p : StarPool) (idx : ℕ),
      ((colOfPool (2 ^ j) p).2).testBit idx =
        if idx < poolSize p then ((poolGet p idx).2).testBit j else false
  | .lf, _ => by simp [colOfPool, poolSize]
  | .nd u e orE l r, idx => by
    let b : ℕ := bif Nat.beq (Nat.land e (2 ^ j)) 0 then 0 else 1
    have hb_lt : b < 2 := by
      dsimp only [b]
      cases Nat.beq (Nat.land e (2 ^ j)) 0 <;> decide
    have hval : (colOfPool (2 ^ j) (.nd u e orE l r)).2 =
        b + 2 * ((colOfPool (2 ^ j) l).2 + 2 ^ poolSize l * (colOfPool (2 ^ j) r).2) := by
      change b + 2 * ((colOfPool (2 ^ j) l).2 +
        (colOfPool (2 ^ j) l).1 * (colOfPool (2 ^ j) r).2) = _
      rw [colOfPool_fst]
    rw [hval]
    obtain ⟨ht0, hts⟩ := testBit_add_two_mul hb_lt
    cases idx with
    | zero =>
      rw [ht0]
      simp only [poolSize, show 0 < 1 + poolSize l + poolSize r by omega, ↓reduceIte, poolGet]
      by_cases hland : Nat.beq (Nat.land e (2 ^ j)) 0 = true
      · have hb0 : b = 0 := by dsimp only [b]; rw [hland]; rfl
        rw [hb0]
        simp only [reduceCtorEq, decide_false]
        symm
        have hzero : e &&& 2 ^ j = 0 := Nat.beq_eq.mp hland
        have hm := congrArg (fun x : ℕ ↦ x.testBit j) hzero
        simpa [Nat.testBit_and] using hm
      · have hland_f : Nat.beq (Nat.land e (2 ^ j)) 0 = false := Bool.not_eq_true _ ▸ hland
        have hb1 : b = 1 := by dsimp only [b]; rw [hland_f]; rfl
        rw [hb1]; simp only [decide_true]
        symm
        by_contra hfalse
        rw [Bool.not_eq_true] at hfalse
        have hzero : Nat.land e (2 ^ j) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro m
          change (e &&& 2 ^ j).testBit m = (0 : ℕ).testBit m
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hmj : j = m
          · subst hmj; simp [hfalse]
          · simp [hmj]
        exact hland (Nat.beq_eq.mpr hzero)
    | succ i =>
      rw [hts i, testBit_split_pow (colOfPool_snd_lt (2 ^ j) l)]
      by_cases hiL : i < poolSize l
      · have hiTot : i + 1 < 1 + poolSize l + poolSize r := by omega
        simp only [hiL, ↓reduceIte, poolSize, hiTot, poolGet, testBit_colOfPool_snd j l i]
      · simp only [hiL, ↓reduceIte, poolSize, poolGet, testBit_colOfPool_snd j r (i - poolSize l)]
        by_cases hiTot : i + 1 < 1 + poolSize l + poolSize r
        · have hiR : i - poolSize l < poolSize r := by omega
          simp [hiTot, hiR]
        · have hiR : ¬ i - poolSize l < poolSize r := by omega
          simp [hiTot, hiR]

private lemma poolGet_disjoint {f : ℕ → Bool} {n h : ℕ} :
    ∀ {p : StarPool}, p.allValid f n h = true →
      ∀ {idx : ℕ}, idx < poolSize p →
        Nat.land (poolGet p idx).1 (poolGet p idx).2 = 0
  | .lf, _, _, hidx => absurd hidx (Nat.not_lt_zero _)
  | .nd u e _ l r, hv, idx, hidx => by
    change (bif checkPairValid f n h u e then
      bif l.allValid f n h then r.allValid f n h else false else false) = true at hv
    cases hpv : checkPairValid f n h u e
    · simp only [hpv, Bool.cond_false] at hv; exact Bool.noConfusion hv
    · simp only [hpv, Bool.cond_true] at hv
      cases hlv : l.allValid f n h
      · simp only [hlv, Bool.cond_false] at hv; exact Bool.noConfusion hv
      · simp only [hlv, Bool.cond_true] at hv
        cases idx with
        | zero =>
          simp only [poolGet]
          change (bif Nat.ble (u + 1) (1 <<< n) then
            bif Nat.beq (popcountGo n u) (h - 1) then
              bif Nat.beq (Nat.land u e) 0 then checkExtBits f u n e 1
              else false else false else false) = true at hpv
          cases hb1 : Nat.ble (u + 1) (1 <<< n)
          · simp only [hb1, Bool.cond_false] at hpv; exact Bool.noConfusion hpv
          · simp only [hb1, Bool.cond_true] at hpv
            cases hb2 : Nat.beq (popcountGo n u) (h - 1)
            · simp only [hb2, Bool.cond_false] at hpv; exact Bool.noConfusion hpv
            · simp only [hb2, Bool.cond_true] at hpv
              cases hb3 : Nat.beq (Nat.land u e) 0
              · simp only [hb3, Bool.cond_false] at hpv; exact Bool.noConfusion hpv
              · exact Nat.beq_eq.mp hb3
        | succ i =>
          simp only [poolGet]
          split_ifs with hiL
          · exact poolGet_disjoint hlv hiL
          · exact poolGet_disjoint hv (by simp only [poolSize] at hidx; omega)

private lemma testBit_mul_two_pow_false {q k j : ℕ} (hj : j < k) :
    (2 ^ k * q).testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hsplit : 2 ^ k * q = (2 * (2 ^ (k - 1 - j) * q)) * 2 ^ j := by
    have hk : k = j + 1 + (k - 1 - j) := by omega
    conv_lhs => rw [hk]
    ring
  rw [hsplit, Nat.mul_div_cancel _ (Nat.two_pow_pos j)]
  simp

private lemma testBit_add_pow_k {q k j : ℕ} (hj : k ≤ j) :
    (2 ^ (k + 1) * q + 2 ^ k).testBit j =
      if j = k then true else (2 ^ (k + 1) * q).testBit j := by
  by_cases heq : j = k
  · subst heq
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ (j + 1) * q + 2 ^ j = (2 * q + 1) * 2 ^ j := by ring
    rw [hsplit, Nat.mul_div_cancel _ (Nat.two_pow_pos j), decide_eq_true_eq]
    omega
  · simp only [heq, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have hsplit1 : 2 ^ (k + 1) * q + 2 ^ k = 2 ^ k + q * 2 ^ (k + 1) := by ring
    have hsplit2 : 2 ^ j = 2 ^ (k + 1) * 2 ^ (j - (k + 1)) := by
      rw [← pow_add, show k + 1 + (j - (k + 1)) = j by omega]
    have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [hsplit2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsplit1,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos (k + 1)),
      Nat.div_eq_of_lt hlt, zero_add,
      show 2 ^ (k + 1) * q = q * 2 ^ (k + 1) by ring,
      Nat.mul_div_cancel _ (Nat.two_pow_pos (k + 1))]

private lemma allMasksAll_of_coverCols {f : ℕ → Bool} {p : StarPool}
    (hval : p.allValid f 23 8 = true) :
    ∀ (k : ℕ), k ≤ 23 →
      ∀ (rem q act : ℕ),
        2 ^ k * q < 2 ^ 23 →
        (∀ idx : ℕ, act.testBit idx = true →
          idx < poolSize p ∧
            ∀ j : ℕ, k ≤ j → (2 ^ k * q).testBit j = true →
              ((poolGet p idx).2).testBit j = true) →
        coverCols (buildPoolCols p k) rem act = true →
        allMasksAll (fun y ↦ (flatPool p).any y) k rem (2 ^ k * q) = true
  | 0, _, rem, q, act, hlt, hact, hcov => by
    cases rem with
    | zero =>
      change (bif Nat.beq act 0 then false else true) = true at hcov
      cases hbeq : Nat.beq act 0
      · have hne : act ≠ 0 := fun h ↦ by simp [h] at hbeq
        obtain ⟨hidx, hbits⟩ := hact (Nat.log2 act) (Nat.testBit_log2 hne)
        have hdisj := poolGet_disjoint hval hidx
        have hey : Nat.land (poolGet p (Nat.log2 act)).2 (2 ^ 0 * q) = 2 ^ 0 * q := by
          apply Nat.eq_of_testBit_eq
          intro j
          change ((poolGet p (Nat.log2 act)).2 &&& (2 ^ 0 * q)).testBit j = (2 ^ 0 * q).testBit j
          rw [Nat.testBit_and]
          by_cases hqj : (2 ^ 0 * q).testBit j = true
          · rw [hqj, hbits j (Nat.zero_le j) hqj, Bool.and_true]
          · rw [Bool.not_eq_true] at hqj; rw [hqj, Bool.and_false]
        have hu0 : Nat.land (poolGet p (Nat.log2 act)).1 (2 ^ 0 * q) = 0 := by
          change (poolGet p (Nat.log2 act)).1 &&& (2 ^ 0 * q) = 0
          change (poolGet p (Nat.log2 act)).2 &&& (2 ^ 0 * q) = 2 ^ 0 * q at hey
          change (poolGet p (Nat.log2 act)).1 &&& (poolGet p (Nat.log2 act)).2 = 0 at hdisj
          rw [← hey, ← Nat.and_assoc, hdisj, Nat.zero_and]
        exact flatPool_any_of_idx hlt hidx hu0 hey
      · simp [hbeq] at hcov
    | succ _ => rfl
  | k + 1, hk23, rem, q, act, hlt, hact, hcov => by
    cases rem with
    | zero =>
      change (bif Nat.beq act 0 then false else true) = true at hcov
      cases hbeq : Nat.beq act 0
      · have hne : act ≠ 0 := fun h ↦ by simp [h] at hbeq
        obtain ⟨hidx, hbits⟩ := hact (Nat.log2 act) (Nat.testBit_log2 hne)
        have hdisj := poolGet_disjoint hval hidx
        have hey : Nat.land (poolGet p (Nat.log2 act)).2 (2 ^ (k + 1) * q) =
            2 ^ (k + 1) * q := by
          apply Nat.eq_of_testBit_eq
          intro j
          change ((poolGet p (Nat.log2 act)).2 &&& (2 ^ (k + 1) * q)).testBit j =
            (2 ^ (k + 1) * q).testBit j
          rw [Nat.testBit_and]
          by_cases hkj : k + 1 ≤ j
          · by_cases hqj : (2 ^ (k + 1) * q).testBit j = true
            · rw [hqj, hbits j hkj hqj, Bool.and_true]
            · rw [Bool.not_eq_true] at hqj; rw [hqj, Bool.and_false]
          · have hfalse := testBit_mul_two_pow_false (q := q) (by omega : j < k + 1)
            simp [hfalse]
        have hu0 : Nat.land (poolGet p (Nat.log2 act)).1 (2 ^ (k + 1) * q) = 0 := by
          change (poolGet p (Nat.log2 act)).1 &&& (2 ^ (k + 1) * q) = 0
          change (poolGet p (Nat.log2 act)).2 &&& (2 ^ (k + 1) * q) = 2 ^ (k + 1) * q at hey
          change (poolGet p (Nat.log2 act)).1 &&& (poolGet p (Nat.log2 act)).2 = 0 at hdisj
          rw [← hey, ← Nat.and_assoc, hdisj, Nat.zero_and]
        exact flatPool_any_of_idx hlt hidx hu0 hey
      · simp [hbeq] at hcov
    | succ r =>
      by_cases hgt : k + 2 ≤ r + 1
      · have hble : Nat.ble (k + 2) (r + 1) = true := Nat.ble_eq.mpr hgt
        change (bif Nat.ble (k + 2) (r + 1) then true else _) = true
        rw [hble]; rfl
      · have hble : Nat.ble (k + 2) (r + 1) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hgt (Nat.ble_eq.mp h)
        change (bif Nat.ble (k + 2) (r + 1) then true
          else bif Nat.beq act 0 then false
          else bif coverCols (buildPoolCols p k) (r + 1) act then
            coverCols (buildPoolCols p k) r (Nat.land act (colOfPool (2 ^ k) p).2)
          else false) = true at hcov
        rw [hble, Bool.cond_false] at hcov
        cases hbeq : Nat.beq act 0
        · rw [hbeq, Bool.cond_false] at hcov
          cases hc0 : coverCols (buildPoolCols p k) (r + 1) act
          · rw [hc0] at hcov; exact Bool.noConfusion hcov
          · rw [hc0, Bool.cond_true] at hcov
            have hq_lt : q < 2 ^ (23 - (k + 1)) := by
              have hpow : 2 ^ 23 = 2 ^ (k + 1) * 2 ^ (23 - (k + 1)) := by
                rw [← pow_add, show k + 1 + (23 - (k + 1)) = 23 by omega]
              rw [hpow] at hlt
              exact (Nat.mul_lt_mul_left (Nat.two_pow_pos (k + 1))).mp hlt
            have h0_eq : 2 ^ (k + 1) * q = 2 ^ k * (2 * q) := by ring
            have h1_eq : 2 ^ (k + 1) * q + (1 <<< k) = 2 ^ k * (2 * q + 1) := by
              rw [Nat.one_shiftLeft]; ring
            have hlt1 : 2 ^ k * (2 * q + 1) < 2 ^ 23 := by
              have hpow : 2 ^ 23 = 2 ^ k * (2 * 2 ^ (23 - (k + 1))) := by
                have h1 := pow_add 2 (k + 1) (23 - (k + 1))
                have hk : k + 1 + (23 - (k + 1)) = 23 := by omega
                rw [hk] at h1
                rw [h1]
                ring
              rw [hpow]
              exact (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mpr (by omega)
            have ih0 : allMasksAll (fun y ↦ (flatPool p).any y) k (r + 1)
                (2 ^ (k + 1) * q) = true := by
              rw [h0_eq]
              refine allMasksAll_of_coverCols hval k (by omega) (r + 1) (2 * q) act
                (h0_eq ▸ hlt) (fun idx hbit ↦ ?_) hc0
              obtain ⟨hidx, hbits⟩ := hact idx hbit
              refine ⟨hidx, fun j hkj hqj ↦ ?_⟩
              rw [← h0_eq] at hqj
              by_cases heq : j = k
              · subst heq
                rw [testBit_mul_two_pow_false (q := q) (by omega : j < j + 1)] at hqj
                exact Bool.noConfusion hqj
              · exact hbits j (by omega) hqj
            have ih1 : allMasksAll (fun y ↦ (flatPool p).any y) k r
                (2 ^ (k + 1) * q + (1 <<< k)) = true := by
              rw [h1_eq]
              refine allMasksAll_of_coverCols hval k (by omega) r (2 * q + 1)
                (Nat.land act (colOfPool (2 ^ k) p).2) hlt1 (fun idx hbit ↦ ?_) hcov
              change (act &&& (colOfPool (2 ^ k) p).2).testBit idx = true at hbit
              rw [Nat.testBit_and, Bool.and_eq_true] at hbit
              obtain ⟨hidx, hbits⟩ := hact idx hbit.1
              have hcol := hbit.2
              simp only [testBit_colOfPool_snd k p idx, hidx, ↓reduceIte] at hcol
              refine ⟨hidx, fun j hkj hqj ↦ ?_⟩
              rw [← h1_eq, Nat.one_shiftLeft, testBit_add_pow_k hkj] at hqj
              by_cases heq : j = k
              · exact heq ▸ hcol
              · simp only [heq, ↓reduceIte] at hqj
                exact hbits j (by omega) hqj
            exact allMasksAll_step ih0 ih1
        · rw [hbeq] at hcov; exact Bool.noConfusion hcov

private lemma coverCols_cons_step (k : ℕ) {c : ℕ} {cs : List (ℕ × ℕ)} {r act : ℕ}
    (h0 : coverCols cs (r + 1) act = true)
    (h1 : coverCols cs r (Nat.land act c) = true)
    (hk : Nat.ble (k + 2) (r + 1) = false)
    (hact : Nat.beq act 0 = false) :
    coverCols ((k, c) :: cs) (r + 1) act = true := by
  change (bif Nat.ble (k + 2) (r + 1) then true
    else bif Nat.beq act 0 then false
    else bif coverCols cs (r + 1) act then coverCols cs r (Nat.land act c)
    else false) = true
  rw [hk, Bool.cond_false, hact, Bool.cond_false, h0, Bool.cond_true, h1]

private def b256 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000

private def col8_0 : ℕ :=
  (((((((((((((0x38842a2294c6fff80042f0fed5 * b256 +
      0x2c5f812287f03a41403cfc0bf6cdffe001ffe000be045e8fc0e2fbfc0a4cbf81) * b256 +
      0xc5bbe7b8837e03f6c7ffffffe000000fc08faff03f81ff038a17ff8002f29fb1) * b256 +
      0xbf03f81effffffc0000007f65fffc4aa38a7ffffffffffffc00000000000011f) * b256 +
      0xffffffffffff800000000000022c782ac52a41ec02e3d7fc7f814ffffffc0000) * b256 +
      0xfc0f2da8fdcf4fd63fc0b1bf0bb1f37e07f077e3f6388361fc094d8c5be283) * b256 +
      0xd7ffc077ffc001f81f7c78989feef6aef39fa9c79fffc001f82dbf7ff8007dbe) * b256 +
      0xfc0de49fdcf0f83cf7c3f71c58e27e03488fc4452a87ffe0007c51ff030caff0) * b256 +
      0x1dbbfe2394b8bf01100d3149e3c7f7138df75c4e78d7f54fff800121c5f81f8f) * b256 +
      0xa7f0114ab9bff95c5f80f9e3ed7dfffc000dbc78db4fff0007ae3fc05fff0007) * b256 +
      0xf038fff4b17e07dbec7bd8f1e3c67be8fb8fffffffffffff00000000001fffff) * b256 +
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000) * b256 +
      0xfc0fe07fff8001fde7f1bffc) * b256 +
      0x3ab2db7e7bf837c0bffbfe89784fde9fde3f867d565feaf7e6c7dbd5bfbeff)
private def col8_1 : ℕ :=
  (((((((((((((0x83e0bffc0012030f1445316ef * b256 +
      0xffe0008c53162c8db1156029f5f5ffffffffffffc0000000000000e51d118963) * b256 +
      0x2ae1f02de3fffe00150c2778efc6017c31671f1058b71fffffffffffff000000) * b256 +
      0x2f817f1d8c583f3ff0001fdff4dea9bfe06241f817e0e2bf537edb47e) * b256 +
      0x71c4c4a7e02a94fe05bc4de3c12a17f2ff6af4fc09dad86ede25c84450be07e) * b256 +
      0xeb6f17d3c5625ffc2b4edbc0406f679472feffe1bf5fffffff0000001390b3cd) * b256 +
      0xfff0002618ba6ccf6317efffffff0000006cf56fb72fff037fe000e7a6f1dfff) * b256 +
      0xfffc000001994e7f87ddfd104d34e7c7c441d0d311609e989f1fff80016f8bae) * b256 +
      0x7bfffffff00000004ea03355a5fdf80dd8e63fbc54a57fcc7bfe03fe02f3d69d) * b256 +
      0x7c4bfffc67fc1ffffffffffffffffffffffffffffff000000000000000000000) * b256 +
      0x1fffffffffffffe000000000000017e3c5f3ffc002f3df03ef7b6bffff) * b256 +
      0xfffffffffc00000000000002a01fc0b1ed8fba53f7fbf7ff36f7ffffffc00000) * b256 +
      0x1c5f366ac57bbc5f3dbe07b1fe07bf95ebe1fff0f1b7dd8defe020c1bc3f2db) * b256 +
      0xf07fc1cb67ff80165ffc17ff007ffc0167de6bbfc327fefffffffffe0000003b)
private def col8_2 : ℕ :=
  (((((((((((((0x4a422008c4c660afc0fe043498 * b256 +
      0x46c2e27c0516c83ada6f931dcfdd90dbeff83f819009b500c4fe0703194e18aa) * b256 +
      0x271d9fdf8184abf037fff800264b9517fffffc0000007be8815231b78cf623fb) * b256 +
      0xb1527b7131ec447f038eb4b7ff036bafe078f162de1fede3bff8001ce3db1fe4) * b256 +
      0xd905040563c6ffffffe00000065ff903e3bfe05fff8003b4fbb35362ff1b389b) * b256 +
      0xc764a638be7636faa537b6ff01ff6bf04edd9c45fdc2a170464803ede067b487) * b256 +
      0xf81c7fe940ff03575afef82d407a37ffc1f36ffdfbe05bc6caaa636ffe7f7fff) * b256 +
      0xffffffffff00000000004012b021300e03f9fffffff800000020b10afcfffc00) * b256 +
      0x8c48f77e2afb5f7bfc07bb6a69588bffff8001fffc00077cae3c6fffe000b8f) * b256 +
      0x6ffe319edde3bfffffffc0000001245fba97ffe0007f81c507f01d7feffffffc) * b256 +
      0x70957dfe063eb1bfff800183b76feffffffc000001ce7e6dfbd9b5f810) * b256 +
      0x71ff03df7d4c78839ff4aff7fffffffffffffe00000000000007ffffffffffff) * b256 +
      0xff000000000000004cc7cfbfdf2deffc0073defcfff8002cfa7f7cfc0ff83e05) * b256 +
      0xe7de71f81ff14a77fffff800003bf467f0cbff59e7ffe01676feeb8eef7e7bea)
private def col8_3 : ℕ :=
  (((((((((((((0x518014453f02e40a037ffc001f * b256 +
      0xfffffffffffff8000000000000062c40c64a3f63f2dff037d217dc8bf7f05793) * b256 +
      0xfc0fffffff8000000f5312e8703c9aec5b203d0085eedffffff8000001ffffff) * b256 +
      0xc0000007c62fc0bffe000c9844293fd0cfdffffffe00000053fb56df813fe73f) * b256 +
      0xfffff0000000c1262dbf038f59ffffff00000012bf0389ffe000bfff0004087f) * b256 +
      0x27ff8003fff000ffffffffffffffe0000000000003ffffffffffffff0000000) * b256 +
      0xffffffffffffff800000000000031e23241d9ff69b4b7f6addb9f9448) * b256 +
      0x4b171c5f79bb99ed5be5f7ffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xfffffffffffff800000000000000000000000000000000000000000000000000) * b256 +
      0x3ffff) * b256 +
      0xfffffffffffffffffffffffe0000000000000000000000000003f81c58bfff00) * b256 +
      0x2fc0fb5f6ff5fec97ac78bf056ffdcc39fd7e12a84fa2bdde37ed22b3decfeb) * b256 +
      0x1cd7fffff8000009ae8bffc1ebefffff00000dbfddfa7c3f3e7dfc07f71ff1dd)
private def col8_4 : ℕ :=
  (((((((((((((0x1ffffffffffffffffffffffffff * b256 +
      0xfffffffffffffffffffffffffffe000000000000000000000000000000000000) * b256 +
      0x12834f7c07cabf9707c083c614ea6c45ffa8a3c5cf6853e) * b256 +
      0xdf0fd7eafffffffffffffc0000000000000a4425bfb793e76496df955bfc0f8e) * b256 +
      0x904928d0360ffc084c627ff81d94e1525f1e38c5f935be51b897ef81c5fc6971) * b256 +
      0x4b31d63f5f8163fdfb2c5b72e3fc0e6ffd442fcf7eb96a83c7c58e3f7fff8002) * b256 +
      0xbe32ad8fe058be5f60feab7abf035377feeffffffffffffffffffffffffff000) * b256 +
      0x3c4c47da376c0efe038dbfa83c657bc3eb84c6c4f4fe) * b256 +
      0x37f01be0efffc000dc6f3f01e82ad7f6871bd6f3efb89fbe81b764ebefd637f8) * b256 +
      0x9f487f5f8fdc28400717fff0003538b7e3de4fa81dffffffc0000001f81fc0f) * b256 +
      0xe60ff7fffffffe0000003fffffff0000003912efbdfffe7fffffff00003ac29f) * b256 +
      0xc0bffe000fffe000fffc000ff81c5fdbff8afbfff00072dcfdbc8e36b5f1f4c7) * b256 +
      0x8d6fb6bbbfc043f77e073779c8f8bfffffc0000611ba2f43263f3fe51e1eff27) * b256 +
      0xbff78ed5e7c0ffcbb1e5f7b32fa9426f3978273e3ff7d5c3ffff0003b57a7ff0)
private def col8_5 : ℕ :=
  (((((((((((((0x1fffffffffffffffffffffffffc * b256 +
      0x3ffffff0000007ffffff0000001fff8002ae2) * b256 +
      0xcefcac2ab4b776ac7d09404f9f2a7ea2a45162ae2bba895bf818defdbcf81c7d) * b256 +
      0xfa298f3bfff00071485bdbbc0ec77b1e34efff8003fc7e2bf23edc7b9f453edf) * b256 +
      0xfffffffffffffffffffffffffe000000000000000000000000001134a8e3ffc0) * b256 +
      0x113f8acd20cce398cf305bfff0007b057cb6dfb7e6fffffffffffffffffffff) * b256 +
      0xfffffff8000000000000000000000000001fff0007e23cbb067e9b92ffc0f03c) * b256 +
      0xc5bbf0397ab639b3cffe7842162c7ffe0003fc06c257e02b2673b85b6b33d485) * b256 +
      0x431e3ffc6b5c8fbee2511e43fffe00046da9a2a11d3fdbd3174bbfb7318d7d41) * b256 +
      0xf7ae5e37eb7668b16a5b3b3cf8a5fc04c6a7f024bf6124fc09ea323afce2c5bb) * b256 +
      0x3ef5efaeba62f7fff0006dde9538217fbdecbd777fe07e06f839feff80798874) * b256 +
      0x189bff8afbf03f817e071fff8f7271fffe0006456fc0f58dbff97b662fc18cfa) * b256 +
      0xf805f89c5281ff02bffc002a3cff99df27fde339e49e2fdf80e2df93c89b561f) * b256 +
      0xb56ecd3dd0fe5dda6fb3664ff0ccc9f66614a3c9bbcef7acdd99fefb3ff3fe1f)
private def col8_6 : ℕ :=
  (((((((((((((0x77259464f2d0896549034a500 * b256 +
      0x33b8bd49a48f182209c66de8481a14057ece4f77778c36c42ba78b1bbbbff080) * b256 +
      0xd78823d7d95ecb8fe8fc0fe06053f037ff800463db37c6090f8df5fe07c8768e) * b256 +
      0x247fbafd534ebbc29675eb77f31d1ab255d481758992f8d585954ef6da7ff7f2) * b256 +
      0x278540319b6d033922c4a232d3f022c4ceebf570ffeebdf0225db24cfc092d37) * b256 +
      0x90ac4b27e78556dd1023adbaf7a31c1cdff7d7e0ff32457ac057b9bcdffffffe) * b256 +
      0x1a422b78f63e2fdaeff5c5ce3c57740ffc0b7884e83f9f85fc0f6fb7f7) * b256 +
      0x4f05e67bf67de6ea66fb7ffffff80000001229bf01a407f80cfc0f18382b773) * b256 +
      0x57fff0001c5f5b47affffffffffffffe000000000000001104d46abc9e3fffff) * b256 +
      0xfffff8000000604638e90ab0c6f6fffffff8000000243eebbe114c7da5ff2b1f) * b256 +
      0x1c737ddfff80038b7fc0fa6afe03c7be79bdd2fc4fc8f2dfdfaa5f77effc0107) * b256 +
      0x8b440ff81f16cd7cb798ce255724d43f03f80c8e24bcf59fcfbf8f71db8b0efc) * b256 +
      0x69a7e65eaa8717fbf986a6ce2ba7f07e0d62bfff7a58ef2f983c7a7132f04f3) * b256 +
      0x6fba157cff5ebefdf4772bfef25db83ceb59fca42afd2df786afdbeff80fcbb5)
private def col8_7 : ℕ :=
  (((((((((((((0x1ffffffffffff80000000000004 * b256 +
      0x9428c01846acc01d3ef6fff8001612a8ee0c02a64b710a30c5a5e5a248e337f5) * b256 +
      0x15fe3c7d7ebbf99ea6fffffffffffff80000000000003022d6f112dad7190fc0) * b256 +
      0xc7be5bef896254483ce62e063044354f17be48fa3ecd0dfdfffffff0000002c4) * b256 +
      0x7f023dd743cfff8002c2dddd2a51f0364048eaee27e059f4fffb4ce10bfd541) * b256 +
      0xbfd977e078fbbd361a5bf1c41edd6ecdb9bd7f3f0167ffc001fb1d78d0ff0b0f) * b256 +
      0x8e8dbd6e29f7fa9ae5d56fffc001efb76fbfffffffffffff800000000000134f) * b256 +
      0xfbc7bfefcffeee87bfaf022435ade2367942fffc000e2bb171afffffffffffff) * b256 +
      0xfc0000000000000031b5e6e31d762addfffffff000000035713c1b0b7d7eecd4) * b256 +
      0xfd137fffe000f63d65178a557c8f86949ff94abde7fce2782ffff00032347d7d) * b256 +
      0x39bf3cc44f38a41e416df80b1fafc0bf6ef816bc95795fcffe0011ff3ebffff) * b256 +
      0xffc00000048d9db7e3ddb36dffffffc00000038fdc7d5067f035fff0004c3f3b) * b256 +
      0xc7864e3033557f9d9175d5e1f6b7fbfcfe07f7fdb231d16b714baf99e7c0ab8f) * b256 +
      0x5f4fff0008dbfe6ebf75f7dc97f6139d779dfffc01afe3baebc3dd99fff8004e)
private def col8_8 : ℕ :=
  (((((((((((((0x1593d118802b0c89a43a4101b3 * b256 +
      0xffffff8000000fe07396c2bfe0341e0f9c83d8c8ec648fdeaec97a88f1f57fff) * b256 +
      0x7c7853cfbc5bfedffffffffffffffffffffffffffe0000000000000000000) * b256 +
      0x1c841b935bbf81a73b9fefff8003bb54e71ffe000abe5b38ae5eb9ce8) * b256 +
      0x4222522e85076492251998772fffe001fc0dccb93d2d6ee151facfffffffffff) * b256 +
      0xff80000000000003fff0004d47c79ceb92f3dc9f56ffe071be2875d13fde7e57) * b256 +
      0xd372eef92f6f463966b7f637ca35f81b675a02fb1dddd4b501483e4317cb1fff) * b256 +
      0x67ff268f7f3d767fbfffffffffffffffffffffffffffffff0000000000000) * b256 +
      0x1fffffff8000000373e5d552b9e1f1764cf0c8e2eb63ef77) * b256 +
      0x901daf0bcf12dfffe0005fcf23df91cb19ef977eccb21504fb11a4cb64d5cfeb) * b256 +
      0x49f72f30a37558eaef570493f8b9eb779fb27c1c6638a84e7af7d9f0efdd075c) * b256 +
      0x5217c6bdb69117c87afff01ddfd4e3a27857e3221edffffc001e73a6b15f547a) * b256 +
      0x7bcb047fe8b8b77e7fffffe000001275fefbbfcaffffffffffffffffffffffff) * b256 +
      0xfff800000000000000000000000c4ff11be7995bf6f82ff7ffb8cd7e4affff39)
private def col8_9 : ℕ :=
  (((((((((((((0x40e948131f47b1103a5db4c47 * b256 +
      0xf020073c3e7f362605a9c7f44df2020460b0a4ba87afe5fc5b1448fc1e42e048) * b256 +
      0x2f43ffe000a0dc719a16ae21d2845c6467dab2c28e124ac3b90fc0ebb30fcb40) * b256 +
      0xadefaf71ea0022b7a70afc1aebb47517ef81e8554dbe33eee48a56fff0005a9) * b256 +
      0x8cf09fff800141b4789625f3af2b2cfcd55957d28c7aa27bffcdeaa10b54a6c4) * b256 +
      0x35f72d2e399f2be1f819379b82b6d44983ae6b8fdfc201dc7ffff80026c1fe05) * b256 +
      0x60eedbf8fff1dea0d78fb7bd31bdede6bedf81bfe286689cd12168dcf5dfef81) * b256 +
      0xaff7ffe002fffff00000dc85a88a4a3294d528947ed1737bd0a47136021b78f9) * b256 +
      0xfc71efe029cdf1e3f01c01b8150b757ff80ec5ffc07f80f5ee2fd74a4e4f349d) * b256 +
      0xbff4f853661dffe023a0bf01fc0729f8e7f71aff80fffffffffffffff0000000) * b256 +
      0x3fc0b2b9f817c52ec55a6f2c93fd7fff00073d9dfa8cef332df54e1c12) * b256 +
      0x7531ff731a5e3c940d7ef3dbfff000660af577f813baecb7efff2818df16fdbd) * b256 +
      0xddfff8001fbfcafee1f3434767da90bfcb7ff00daec118f2a3d9f76afe7af9fa) * b256 +
      0x3eb3663639b7cff95ffd13f7dd9191c29fefb20eadbdf2dd7b9b237efe35fd7f)
private def col8_10 : ℕ :=
  (((((((((((((0x1ffc007e07b537fffffc0000008 * b256 +
      0x93076fffc0013314d5899523c69ffffffffffffffffffffffffff8000000000) * b256 +
      0x363e09564336e9a94dc5f26bfbd63612e282009e92e7007) * b256 +
      0xc5b5263f9284e695253d4449ebfefc0fcbd5775a4024fbbcc3fdbfee17f8ff52) * b256 +
      0x800abd7043c101ec87cf4b728bde37c10854efbdc4d47a19977ec89d1f9304ad) * b256 +
      0x6d92f37bce64adfeecc665757bfcff039917ffc000fc27262db677e07fc09e2e) * b256 +
      0x172545bfffffff0000000fe07b7d9dfaf9a86ddc429fc3ffd678d29518bbece3) * b256 +
      0xb9ea32ddf7ff801978b7a8a81f81a19ffc055ceede356927efa514a57efc046e) * b256 +
      0x877b50095163a6fdf1c3d01c5ad842ab56341b55a76e99222f3c970cbbf9f3ff) * b256 +
      0xf8000abf33bb5fffffffffffffff000000000000001cabb375d11e97829bffbe) * b256 +
      0x5d9e9ee981816538fcbf83af6f5efff8005d471f99a1c7ed3e5fbf97fbe9818b) * b256 +
      0xeca4cb2dc9bee2c5c4556b78763959d2c7df1f5c8de10b7f1bcbd6cf2fb8e362) * b256 +
      0x323313dfdc7b64bf821fadc6dae7ee18f766fe6fffffffe0000000aee7edf5f8) * b256 +
      0x8fc13f8f27fbbfbbab5bfa217ebebeb7fc37d477ce57de6e0d3f7be124e4b7ff)
private def col8_11 : ℕ :=
  (((((((((((((0x1fffffc000000bd8ebed18eb316 * b256 +
      0xb0870e642c20ebc7e7050a7a8e0c40ea4bbfb16bc06a29efff8003ffffffffff) * b256 +
      0xfffe000000000000061078939f0294d08a81d04fbe63148e19767dc5d33b71d9) * b256 +
      0x26bf64fc0f75ab866f32f5bae1da8af9bf15bae26fd6645a29cbcb89fcc7fba3) * b256 +
      0xf8a0524e4cb01b135f639a2c76135faa31e7123c51c7ff0ea12fe273956696a2) * b256 +
      0xda9f2ad9578ff813ffffffc00000030def393b3eaeb156bb4a6c6e1749316b78) * b256 +
      0x35d05f569c673d019fe035a7cde297519faffffffc00000085b345fef1f2fb17) * b256 +
      0x7f6ff7ac1f69a68f797f7fffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xfffffffffffffffff00000000000000000000000000000000000000000000000) * b256 +
      0x8d7affadddd6fbac7130748df8bf197ed290a4763ad984a3ddf) * b256 +
      0xfceebab65ec66cb551eb678765ff97ec7bf087fc0a7b567f89fbcda8777f16b3) * b256 +
      0xe4f76c15d541491fa804f39a48ffaecfa7a8adffffffc000000a494fc0e42805) * b256 +
      0xbe63bbd727feb6ef4d89acd37fbe05fec9f335ffffffffffffffff8000000000) * b256 +
      0xd5b567ad025f54fabbd9577f7852959e742ed37f3bf5ffc01b9dd8befbff7)
private def col8_12 : ℕ :=
  (((((((((((((0x132190854f46d90c04103a2ebe9 * b256 +
      0x888d0f0708b917ffffff0000000ae13414557afd411a0c7031feb51d2099c07f) * b256 +
      0x793f5136c362fffb7984c48ea53588812d0d683978a1a13ff3df37e36e0652ba) * b256 +
      0xfffe000f20e86e8a11cd7c481794dd74b554cf0da529f306e7b07cf7deb7de7f) * b256 +
      0xfc001fc0bdb35291f869dc32f841951d90d1b2effffffe000000728b2aee432c) * b256 +
      0xb17fffffe00000069d4e5f37ef98fdfffffe0000004c36bf0229f47a161a81e8) * b256 +
      0x7b6f38d5c5d0b7ecfee90394d5f6a9cbdb741b9afd21b1dfeed3ff7b7ef7d6a9) * b256 +
      0x56ff714aa9cff756bd39cbf020da8081d77e110907f72b493513a2e23ff4e9d3) * b256 +
      0xccac215f9fc06fdf4ffffffffffffffffffffffffffffff00000000000000000) * b256 +
      0x1c8ad7e9200f0388dc3ff01261a716f3c83ed77fd7eff3132655) * b256 +
      0xb7f4cf7ffffffffffffffffffffffffffff000000000000000000000000edaee) * b256 +
      0xcfcf2347752137e31589fea61bc6aae0ea2ba85ba37183ab7f7b55b066c53f83) * b256 +
      0x77fffffff0000000fd76f7fdb79dd7973bdecfb75521d1890f6aff7ff8005445) * b256 +
      0xcbfdf0b8b8251b8f93c6dcefff7f779bff801ef3f36bf971fdd7bf7faec587ef)
private def col8_13 : ℕ :=
  (((((((((((((0x2908d8912588b672ae4bd894c * b256 +
      0x4a4ef8944ccc5fffc001b470b2fb21de1149479a409f11c31b2cfdc46c22a90c) * b256 +
      0xd3bb5ca2bfb7321cfa091d0049c8299a58f32fffe000f9bc24a6cf05b7dde1ef) * b256 +
      0x4fc69f6c279b112ff08a78af4efb946edbe7c0939fe1d4b51177e0276d147ce1) * b256 +
      0x14d7c142c69aa24a9595f62de7fffffffffffff00000000000003fffffffffff) * b256 +
      0xfffffffffffffffe0000000000000000000000000018d87f9343923ed7c44d7b) * b256 +
      0x36fb2f5b77509f6f3d4cd5c8f49d5be59dc0e0c65c377ef4ffffff800000309f) * b256 +
      0xb10eafff079736fabd6ffcf8b21d44c9533c2f73d1abfd948bfbca16c003ee8a) * b256 +
      0xbe0d507e7d21df6a734ac82406f1daec7c551343beffeec1f7a9ff7775baa87d) * b256 +
      0xdf67f6e2cdffd7ffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xfffffff00000000000000000000000000000000000000000000000000007fff0) * b256 +
      0x7421f9ee31377289e31f9604ebd1bfbb9248b6e3557e04c6fd84fb642bffed) * b256 +
      0xfdfca5675574fdf9ee2f7f96bb5fee9ef7ddbcd1ffffffffffffffffffffffff) * b256 +
      0xfffffffffffffffffffffffffff800000000000000000000000000000000000c)
private def col8_14 : ℕ :=
  (((((((((((((0x1e075e22449a8464958324ff025 * b256 +
      0x6900b8b8a671498901b1907576ec430a174f88f0ad044b86d8c2effffffe000) * b256 +
      0x212bb67c91d6f7a768d2739997fe89b169fd1e57df01554a26336c565b94f) * b256 +
      0xf2fc7fa2fffffffffffffffffffffffffff800000000000000000000000000f3) * b256 +
      0xeb3f7ba7c958b665b1f03fe8e358831962802d7709bf52779493a66750f5f18b) * b256 +
      0x1e0c08d66dbad98a27b088ce9e35f7ffc00292fef9fd880495aac885fda734f4) * b256 +
      0x89ddf7b89887c510cbd98b51febf4cf96e331485fd65231ffd5f813fe766ead8) * b256 +
      0xd3f9a9f7f659fb7fe9ddbc0f2a520878a882943c166bc4a4c4ffffffff000000) * b256 +
      0x603aab3f22b3dff7261cd9e7e0387e6a00ae918d74713ffc09f7855bee6f9ea) * b256 +
      0x30a7fd4492ff67709107825283f0d3f1fbbb7e017ed233135e1af3f8fddd3fe0) * b256 +
      0x43ed3f657e4cd77477fbee3d0acf7f136756b5bef9173b8f55e5c6ff1ed3ffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffff800000000000000000000000) * b256 +
      0x7)
private def col8_15 : ℕ :=
  (((((((((((((0x890224b3041ec150454d2c4b7a * b256 +
      0xd56d70617371c57cbf026fa7fbcbf0219283225dbffc0012f5db3a60eb775dbd) * b256 +
      0xf7f8353fa05a061ddb851281ffe001aa628f99be7d974b3674bcecf3efff000) * b256 +
      0x79118d5dc4588bfcce75b00dbf37f2a9ee6b2f3033f03e4bfc43f87ba7bfc31f) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xfffffffffffffffffffffffffffffffffffffffffff800000000000000000000) * b256 +
      0x0) * b256 +
      0xfffffffffffffff0000000000000018134570de164d) * b256 +
      0xf9464792f790ca9bdfffc000b32c8dd3106779afc7503cd83343fd17079f5a48) * b256 +
      0x2f1bd9ed5c57bf009215d4285236eca669cb515cab6ac09df97cc5963f6b1af0) * b256 +
      0xf9eb7eb3a12bb2beaacc712187f7f8bcd7c81c3b12deffa9f515fed9f0f66c5b) * b256 +
      0x24e0b4a778ebc3ed7ea71deaf105df54927e543c4ecfcbe1a9e29ab1fdeeb2fd) * b256 +
      0xfa5ecc7bfd2f8f7fb9efbf3ffc002127bfaae5ffc5cc7d2701ff8ed23d356efe) * b256 +
      0xddf8c967dbaff767ff800b6bfdf7fffffffff8000000000713e2adbfd7fcdfcd)
private def col8_16 : ℕ :=
  (((((((((((((0x1ffffffffffffffffffffffffff * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffff0000000000000000000000000000000000000000000000) * b256 +
      0x35) * b256 +
      0x328984398fff2ca6c2906b9dbca08e862babffd0e7fc9def4b7dd43ae2cc3ad8) * b256 +
      0xece3f4d30277f73542f82a8e7856e937758fa2f38dae3b25b8534ba3e828cbb4) * b256 +
      0xc98af28485ac63f789935e722e4fd2afa9f15e62b80a876e235d65987bfdaee2) * b256 +
      0xae50c8bae50beffa7f9ee641c14712b1af880928818e06df5fd40e4954859909) * b256 +
      0xc784cd4dea37d762a0b46dfa59abfd58078876e5534e44a8ba48b0fcf1dcd8a2) * b256 +
      0xcfed24ffbf81b0ec488cc3b436683b00f8feabc75bc13deae427a9ffdb3dc15e) * b256 +
      0x9bdf81445c979c5dc977c17ecfa71271fcf66d4277f079f78ab3eee60fae5df0) * b256 +
      0x12425e78bbffffff800000043ab70e1d4d5b76e17f3fdc7a678dffffffffffff) * b256 +
      0xffffffffffffffffc00000000000000000000001dab07684df1458196d7fdbfe) * b256 +
      0xfb7933218defe1f8f77c9d3effcffffffffffffffffffffc0000000000000016)
private def col8_17 : ℕ :=
  (((((((((((((0x1418858a148d716661f015f7ffa * b256 +
      0x4f478088d08bb7c274e030cfa9b6855f032091168db6fce7a619179f80896c36) * b256 +
      0xf81425ed0d0f3c43c7c7607a9ec1526445f6f45717cf9ffe000d057a6aa1bc75) * b256 +
      0xd1cbd1d10cb97d4392edc543c964ad15b366628dc34bcfdf5d2e37e1709e7bdf) * b256 +
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000) * b256 +
      0xbd78d4e9ea546a02bdddb) * b256 +
      0x6ef7c76f7a1e9909f477fccb7bfafff000d39a3d6eddafb62be6eea3ee1ec76c) * b256 +
      0x4d39c763f7af5dfffc019bffe0008958eeb6a1fa6f789759dbc00689cd7900f6) * b256 +
      0xa1d2d2effad84231d40ac507c03b1e6ab6506fec38a9e33ffffffffffffffc00) * b256 +
      0x3b1956c6c6cb1c5640358478cff236aadf4fdad96e53f82ec22e) * b256 +
      0xee63e25b42bb3167d38db178fcbfc74d9fe6fa81eccf8bb1252a7fcdfd9f6364) * b256 +
      0xa7cb10320448987e170a54e1cb2b27b95d25fdf4d077ad71bc7e102f08f6cb1f) * b256 +
      0xbf74efe0374bfb034bf413352d7f7e6b7c9b69f70a76eb3015bd0ff7e8478f35) * b256 +
      0xf6bffffffffffff80000000000116fee8e3f7c6bdc1daffd8c5f37f67fcb7d77)
private def col8_18 : ℕ :=
  (((((((((((((0x1a261964a2a1383343a9a824ee6 * b256 +
      0x21230bd3f542f8709adb4cd81d2d2bb9370505302163f359106b7610f614a71f) * b256 +
      0xfaf2f8474df8cfdfde208b0409bfe5478fcac3e4d25e66142c75b8185910cf44) * b256 +
      0x3d6d6f94301356f0a59e1bffffff00000019399be91e3ffedc53e33aaefae9f0) * b256 +
      0x2810f299b0659c53cbbffe000dad54779ef9518b121040ed7e3cb1d027287b5b) * b256 +
      0x28980bc0b19b97eb799dff516d5a1bb6a2fad7fea3d1cc50b9865683a32d621e) * b256 +
      0x2ab7ebf01689e7fff000136e87db1cddfece5418843b5f4fbad4fd703daec931) * b256 +
      0x22df4ec5ff5405f9d6fe3d0088c994e5132743432c24c46afd280e3abbd03779) * b256 +
      0x7c7b3d14079e7a9dbcb8badf2e143a320b5bab9e648eefb5991627ea0e11b677) * b256 +
      0x18f89fe037efe008fcbe647699db04df71b0a7fd6aa95e44f8d5d9c9f3f6b0f7) * b256 +
      0xffe000eb1f8a1e9b31384f1cbbd91e57c0bb2aa6bf6fafdaeb5d67f6dff43fe5) * b256 +
      0x2d0c818ee33ec0bbf07ae47600e837631dfddb9dfaa6afdad30266cbd653dbde) * b256 +
      0x7fb9538bf997bb9afffffffffffff00000000003500e475e6dc43a4754f7e17d) * b256 +
      0x7be67c8bdf0576eb6cce4e9ffe57e259d1f3dfffff000009ed7dfef4ffdfc0ff)
private def col8_19 : ℕ :=
  (((((((((((((0x840c8a1d031c8011e4ad211c99 * b256 +
      0x28d05cb3f999e04c6eabf68622115f614d00ec07d904fb3ba957833244aa565f) * b256 +
      0xaac44a567f0c76bb728092915285674b1227608d0ce70d58e0a55de23bc9ceb7) * b256 +
      0x6f1b7ea63973d055a3f13c0100802c7ea890efdf87f83791aedfd1c786be928) * b256 +
      0x5d6fb9a33ac6ec4cdf69648f584250a4fff8002b6dc34e2ab4ee3d09b9318fc6) * b256 +
      0x7fc0d96fff58e9f600c5ee2f9ca3dafe6d7867b97bb99bce3c95fada489475f1) * b256 +
      0xc40d04a1a3079827993af4572a3b270e3fecb2213a5225f3dfc79bcfa9bd7956) * b256 +
      0xbfb49b0c9e6dffd5daf2cab347258924e48b1e64e874d384057461149d675b36) * b256 +
      0xb8b8e4cc146534fc691e8671d0c667fd9998acb28bd96eea5ce70991da250e32) * b256 +
      0x639fef30fadfad29bb143126934b3b6f0e62680bbf7d52df14eedb670fe4ff99) * b256 +
      0xe728df9b6f5d65259e2ef9d75f35fdcec0fbffdbc48f65b777dcf23aaeb4b10c) * b256 +
      0xdb1abcc8ba27e26a8773ad5ba585af4c76e896afbdff1b73f4cc255122bf0155) * b256 +
      0x8fae1d58cbedacf766a8fbccdf477ee3d72ddb2e23ff1625a4fdf1ffffffc000) * b256 +
      0x14eeffa71cb796f173fcfb8faa3c3daeaac3f0feacdbfa4aff36bd59fb7fea)
private def col8_20 : ℕ :=
  (((((((((((((0x1ffffffffffffffffffffffffff * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0) * b256 +
      0x0) * b256 +
      0x0) * b256 +
      0x0) * b256 +
      0x523c814cf4a3138e7100d9918c62a9a4deda5b84b15) * b256 +
      0x28a5b0bb5dffa82e0f0702ae4e6c39082aafe029eab33a0fffffff00000005bb) * b256 +
      0xd27be2af7fec28030d7b24bbad29ae68b54c359375140f92b9affe34cd8fd3f0) * b256 +
      0xbf5f50c0688ccba60aefb67f3c46fcef2e13cbd1beb6777937efbd5f3e2eae29) * b256 +
      0x9f79785624c2ef5f6aafe8fd34da780cb577bf63f88f7e9e5af4bd8d9b3867aa) * b256 +
      0x6119fcaecfffc001d25a9cdae9f3d7ebcfeddfde0970b9db2aeef8dcbaac3b86) * b256 +
      0xf4898fe6f46e8d7c1896ed7d7febbfc2e47dfdd53efbfffdb17656fffbb5efc0)
private def col8_21 : ℕ :=
  (((((((((((((0x4656136a3a07c0c8a9a3c9133 * b256 +
      0x101131d23b40e983a5600f7533b248823c3ac9c8771953ad3f70c44b271c055c) * b256 +
      0xd6505ac910510f4d9dffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffff00000000000000000000000000000000000000000000000000000040) * b256 +
      0x4c7a252660f91eb93306d3c15500ce7f99377a511e0af15bcfc1193e5e13d636) * b256 +
      0xf786d5d7a1eb3846c7a8d379b56df27eac618c7ddd5fffffffffffffffffffff) * b256 +
      0xfffffffffffffffffffffffffffffffffff00000000000000000000000000000) * b256 +
      0x13ffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000) * b256 +
      0x0) * b256 +
      0x0) * b256 +
      0x2)
private def col8_22 : ℕ :=
  (((((((((((((0x1ffffffffffffffffffffffffff * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xfffffffffffffffffffffc000000000000000000000000000000000000000000) * b256 +
      0x0) * b256 +
      0x0) * b256 +
      0x0) * b256 +
      0x0) * b256 +
      0x0) * b256 +
      0x1)

private def allOnes8 : ℕ :=
  (((((((((((((0x1ffffffffffffffffffffffffff * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * b256 +
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)

private def cols8_17 : List (ℕ × ℕ) :=
  [(16, col8_16), (15, col8_15), (14, col8_14), (13, col8_13), (12, col8_12), (11, col8_11), (10,
    col8_10), (9, col8_9), (8, col8_8), (7, col8_7), (6, col8_6), (5, col8_5), (4, col8_4), (3,
    col8_3), (2, col8_2), (1, col8_1), (0, col8_0)]

private theorem col8_0_eq : (colOfPool (2 ^ 0) poolU8).2 = col8_0 := by decide
private theorem col8_1_eq : (colOfPool (2 ^ 1) poolU8).2 = col8_1 := by decide
private theorem col8_2_eq : (colOfPool (2 ^ 2) poolU8).2 = col8_2 := by decide
private theorem col8_3_eq : (colOfPool (2 ^ 3) poolU8).2 = col8_3 := by decide
private theorem col8_4_eq : (colOfPool (2 ^ 4) poolU8).2 = col8_4 := by decide
private theorem col8_5_eq : (colOfPool (2 ^ 5) poolU8).2 = col8_5 := by decide
private theorem col8_6_eq : (colOfPool (2 ^ 6) poolU8).2 = col8_6 := by decide
private theorem col8_7_eq : (colOfPool (2 ^ 7) poolU8).2 = col8_7 := by decide
private theorem col8_8_eq : (colOfPool (2 ^ 8) poolU8).2 = col8_8 := by decide
private theorem col8_9_eq : (colOfPool (2 ^ 9) poolU8).2 = col8_9 := by decide
private theorem col8_10_eq : (colOfPool (2 ^ 10) poolU8).2 = col8_10 := by decide
private theorem col8_11_eq : (colOfPool (2 ^ 11) poolU8).2 = col8_11 := by decide
private theorem col8_12_eq : (colOfPool (2 ^ 12) poolU8).2 = col8_12 := by decide
private theorem col8_13_eq : (colOfPool (2 ^ 13) poolU8).2 = col8_13 := by decide
private theorem col8_14_eq : (colOfPool (2 ^ 14) poolU8).2 = col8_14 := by decide
private theorem col8_15_eq : (colOfPool (2 ^ 15) poolU8).2 = col8_15 := by decide
private theorem col8_16_eq : (colOfPool (2 ^ 16) poolU8).2 = col8_16 := by decide
private theorem col8_17_eq : (colOfPool (2 ^ 17) poolU8).2 = col8_17 := by decide
private theorem col8_18_eq : (colOfPool (2 ^ 18) poolU8).2 = col8_18 := by decide
private theorem col8_19_eq : (colOfPool (2 ^ 19) poolU8).2 = col8_19 := by decide
private theorem col8_20_eq : (colOfPool (2 ^ 20) poolU8).2 = col8_20 := by decide
private theorem col8_21_eq : (colOfPool (2 ^ 21) poolU8).2 = col8_21 := by decide
private theorem col8_22_eq : (colOfPool (2 ^ 22) poolU8).2 = col8_22 := by decide

private theorem allOnes8_eq : (colOfPool 0 poolU8).1 - 1 = allOnes8 := by decide

private theorem cover8_l0 :
    coverCols cols8_17 8 allOnes8 = true := by decide
private theorem cover8_l1 :
    coverCols cols8_17 7 (Nat.land allOnes8 col8_17) = true := by decide
private theorem cover8_l2 :
    coverCols cols8_17 7 (Nat.land allOnes8 col8_18) = true := by decide
private theorem cover8_l3 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_18) col8_17) = true := by decide
private theorem cover8_l4 :
    coverCols cols8_17 7 (Nat.land allOnes8 col8_19) = true := by decide
private theorem cover8_l5 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_19) col8_17) = true := by decide
private theorem cover8_l6 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_19) col8_18) = true := by decide
private theorem cover8_l7 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_19) col8_18) col8_17) = true
      := by decide
private theorem cover8_l8 :
    coverCols cols8_17 7 (Nat.land allOnes8 col8_20) = true := by decide
private theorem cover8_l9 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_20) col8_17) = true := by decide
private theorem cover8_l10 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_20) col8_18) = true := by decide
private theorem cover8_l11 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_20) col8_18) col8_17) = true
      := by decide
private theorem cover8_l12 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_20) col8_19) = true := by decide
private theorem cover8_l13 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_20) col8_19) col8_17) = true
      := by decide
private theorem cover8_l14 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_20) col8_19) col8_18) = true
      := by decide
private theorem cover8_l15 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_20) col8_19)
      col8_18) col8_17) = true := by decide
private theorem cover8_l16 :
    coverCols cols8_17 7 (Nat.land allOnes8 col8_21) = true := by decide
private theorem cover8_l17 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_21) col8_17) = true := by decide
private theorem cover8_l18 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_21) col8_18) = true := by decide
private theorem cover8_l19 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_18) col8_17) = true
      := by decide
private theorem cover8_l20 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_21) col8_19) = true := by decide
private theorem cover8_l21 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_19) col8_17) = true
      := by decide
private theorem cover8_l22 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_19) col8_18) = true
      := by decide
private theorem cover8_l23 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_19)
      col8_18) col8_17) = true := by decide
private theorem cover8_l24 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_21) col8_20) = true := by decide
private theorem cover8_l25 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_20) col8_17) = true
      := by decide
private theorem cover8_l26 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_20) col8_18) = true
      := by decide
private theorem cover8_l27 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_20)
      col8_18) col8_17) = true := by decide
private theorem cover8_l28 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_20) col8_19) = true
      := by decide
private theorem cover8_l29 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_20)
      col8_19) col8_17) = true := by decide
private theorem cover8_l30 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_21) col8_20)
      col8_19) col8_18) = true := by decide
private theorem cover8_l31 :
    coverCols cols8_17 3 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_21)
      col8_20) col8_19) col8_18) col8_17) = true := by decide
private theorem cover8_l32 :
    coverCols cols8_17 7 (Nat.land allOnes8 col8_22) = true := by decide
private theorem cover8_l33 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_22) col8_17) = true := by decide
private theorem cover8_l34 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_22) col8_18) = true := by decide
private theorem cover8_l35 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_18) col8_17) = true
      := by decide
private theorem cover8_l36 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_22) col8_19) = true := by decide
private theorem cover8_l37 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_19) col8_17) = true
      := by decide
private theorem cover8_l38 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_19) col8_18) = true
      := by decide
private theorem cover8_l39 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_19)
      col8_18) col8_17) = true := by decide
private theorem cover8_l40 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_22) col8_20) = true := by decide
private theorem cover8_l41 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_20) col8_17) = true
      := by decide
private theorem cover8_l42 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_20) col8_18) = true
      := by decide
private theorem cover8_l43 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_20)
      col8_18) col8_17) = true := by decide
private theorem cover8_l44 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_20) col8_19) = true
      := by decide
private theorem cover8_l45 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_20)
      col8_19) col8_17) = true := by decide
private theorem cover8_l46 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_20)
      col8_19) col8_18) = true := by decide
private theorem cover8_l47 :
    coverCols cols8_17 3 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22)
      col8_20) col8_19) col8_18) col8_17) = true := by decide
private theorem cover8_l48 :
    coverCols cols8_17 6 (Nat.land (Nat.land allOnes8 col8_22) col8_21) = true := by decide
private theorem cover8_l49 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21) col8_17) = true
      := by decide
private theorem cover8_l50 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21) col8_18) = true
      := by decide
private theorem cover8_l51 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21)
      col8_18) col8_17) = true := by decide
private theorem cover8_l52 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21) col8_19) = true
      := by decide
private theorem cover8_l53 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21)
      col8_19) col8_17) = true := by decide
private theorem cover8_l54 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21)
      col8_19) col8_18) = true := by decide
private theorem cover8_l55 :
    coverCols cols8_17 3 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22)
      col8_21) col8_19) col8_18) col8_17) = true := by decide
private theorem cover8_l56 :
    coverCols cols8_17 5 (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21) col8_20) = true
      := by decide
private theorem cover8_l57 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21)
      col8_20) col8_17) = true := by decide
private theorem cover8_l58 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21)
      col8_20) col8_18) = true := by decide
private theorem cover8_l59 :
    coverCols cols8_17 3 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22)
      col8_21) col8_20) col8_18) col8_17) = true := by decide
private theorem cover8_l60 :
    coverCols cols8_17 4 (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22) col8_21)
      col8_20) col8_19) = true := by decide
private theorem cover8_l61 :
    coverCols cols8_17 3 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22)
      col8_21) col8_20) col8_19) col8_17) = true := by decide
private theorem cover8_l62 :
    coverCols cols8_17 3 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land allOnes8 col8_22)
      col8_21) col8_20) col8_19) col8_18) = true := by decide
private theorem cover8_l63 :
    coverCols cols8_17 2 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land allOnes8
      col8_22) col8_21) col8_20) col8_19) col8_18) col8_17) = true := by decide

private theorem coverCols_h8_true :
    coverCols
      ((22, col8_22) :: (21, col8_21) :: (20, col8_20) ::
        (19, col8_19) :: (18, col8_18) :: (17, col8_17) :: cols8_17)
      8 allOnes8 = true :=
  (coverCols_cons_step 22 (coverCols_cons_step 21 (coverCols_cons_step 20 (coverCols_cons_step 19
    (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l0 cover8_l1 (by decide) (by decide))
    (coverCols_cons_step 17 cover8_l2 cover8_l3 (by decide) (by decide)) (by decide) (by decide))
    (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l4 cover8_l5 (by decide) (by decide))
    (coverCols_cons_step 17 cover8_l6 cover8_l7 (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (coverCols_cons_step 19 (coverCols_cons_step 18 (coverCols_cons_step
    17 cover8_l8 cover8_l9 (by decide) (by decide)) (coverCols_cons_step 17 cover8_l10 cover8_l11
    (by decide) (by decide)) (by decide) (by decide)) (coverCols_cons_step 18 (coverCols_cons_step
    17 cover8_l12 cover8_l13 (by decide) (by decide)) (coverCols_cons_step 17 cover8_l14
    cover8_l15 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by
    decide) (by decide)) (coverCols_cons_step 20 (coverCols_cons_step 19 (coverCols_cons_step 18
    (coverCols_cons_step 17 cover8_l16 cover8_l17 (by decide) (by decide)) (coverCols_cons_step 17
    cover8_l18 cover8_l19 (by decide) (by decide)) (by decide) (by decide)) (coverCols_cons_step
    18 (coverCols_cons_step 17 cover8_l20 cover8_l21 (by decide) (by decide)) (coverCols_cons_step
    17 cover8_l22 cover8_l23 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by
    decide)) (coverCols_cons_step 19 (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l24
    cover8_l25 (by decide) (by decide)) (coverCols_cons_step 17 cover8_l26 cover8_l27 (by decide)
    (by decide)) (by decide) (by decide)) (coverCols_cons_step 18 (coverCols_cons_step 17
    cover8_l28 cover8_l29 (by decide) (by decide)) (coverCols_cons_step 17 cover8_l30 cover8_l31
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by
    decide)) (by decide) (by decide)) (coverCols_cons_step 21 (coverCols_cons_step 20
    (coverCols_cons_step 19 (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l32 cover8_l33
    (by decide) (by decide)) (coverCols_cons_step 17 cover8_l34 cover8_l35 (by decide) (by
    decide)) (by decide) (by decide)) (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l36
    cover8_l37 (by decide) (by decide)) (coverCols_cons_step 17 cover8_l38 cover8_l39 (by decide)
    (by decide)) (by decide) (by decide)) (by decide) (by decide)) (coverCols_cons_step 19
    (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l40 cover8_l41 (by decide) (by decide))
    (coverCols_cons_step 17 cover8_l42 cover8_l43 (by decide) (by decide)) (by decide) (by
    decide)) (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l44 cover8_l45 (by decide) (by
    decide)) (coverCols_cons_step 17 cover8_l46 cover8_l47 (by decide) (by decide)) (by decide)
    (by decide)) (by decide) (by decide)) (by decide) (by decide)) (coverCols_cons_step 20
    (coverCols_cons_step 19 (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l48 cover8_l49
    (by decide) (by decide)) (coverCols_cons_step 17 cover8_l50 cover8_l51 (by decide) (by
    decide)) (by decide) (by decide)) (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l52
    cover8_l53 (by decide) (by decide)) (coverCols_cons_step 17 cover8_l54 cover8_l55 (by decide)
    (by decide)) (by decide) (by decide)) (by decide) (by decide)) (coverCols_cons_step 19
    (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l56 cover8_l57 (by decide) (by decide))
    (coverCols_cons_step 17 cover8_l58 cover8_l59 (by decide) (by decide)) (by decide) (by
    decide)) (coverCols_cons_step 18 (coverCols_cons_step 17 cover8_l60 cover8_l61 (by decide) (by
    decide)) (coverCols_cons_step 17 cover8_l62 cover8_l63 (by decide) (by decide)) (by decide)
    (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by
    decide) (by decide))

private lemma buildPoolCols_23 (p : StarPool) :
    buildPoolCols p 23 =
  [(22, (colOfPool (2 ^ 22) p).2), (21, (colOfPool (2 ^ 21) p).2), (20, (colOfPool (2 ^ 20) p).2),
    (19, (colOfPool (2 ^ 19) p).2), (18, (colOfPool (2 ^ 18) p).2), (17, (colOfPool (2 ^ 17)
    p).2), (16, (colOfPool (2 ^ 16) p).2), (15, (colOfPool (2 ^ 15) p).2), (14, (colOfPool (2 ^
    14) p).2), (13, (colOfPool (2 ^ 13) p).2), (12, (colOfPool (2 ^ 12) p).2), (11, (colOfPool (2
    ^ 11) p).2), (10, (colOfPool (2 ^ 10) p).2), (9, (colOfPool (2 ^ 9) p).2), (8, (colOfPool (2 ^
    8) p).2), (7, (colOfPool (2 ^ 7) p).2), (6, (colOfPool (2 ^ 6) p).2), (5, (colOfPool (2 ^ 5)
    p).2), (4, (colOfPool (2 ^ 4) p).2), (3, (colOfPool (2 ^ 3) p).2), (2, (colOfPool (2 ^ 2)
    p).2), (1, (colOfPool (2 ^ 1) p).2), (0, (colOfPool (2 ^ 0) p).2)] := rfl

private theorem buildPoolCols_poolU8_eq :
    buildPoolCols poolU8 23 =
      ((22, col8_22) :: (21, col8_21) :: (20, col8_20) ::
        (19, col8_19) :: (18, col8_18) :: (17, col8_17) :: cols8_17) :=
  (buildPoolCols_23 poolU8).trans (congrArg₂ List.cons (congrArg (Prod.mk 22) col8_22_eq)
    (congrArg₂ List.cons (congrArg (Prod.mk 21) col8_21_eq) (congrArg₂ List.cons (congrArg
    (Prod.mk 20) col8_20_eq) (congrArg₂ List.cons (congrArg (Prod.mk 19) col8_19_eq) (congrArg₂
    List.cons (congrArg (Prod.mk 18) col8_18_eq) (congrArg₂ List.cons (congrArg (Prod.mk 17)
    col8_17_eq) (congrArg₂ List.cons (congrArg (Prod.mk 16) col8_16_eq) (congrArg₂ List.cons
    (congrArg (Prod.mk 15) col8_15_eq) (congrArg₂ List.cons (congrArg (Prod.mk 14) col8_14_eq)
    (congrArg₂ List.cons (congrArg (Prod.mk 13) col8_13_eq) (congrArg₂ List.cons (congrArg
    (Prod.mk 12) col8_12_eq) (congrArg₂ List.cons (congrArg (Prod.mk 11) col8_11_eq) (congrArg₂
    List.cons (congrArg (Prod.mk 10) col8_10_eq) (congrArg₂ List.cons (congrArg (Prod.mk 9)
    col8_9_eq) (congrArg₂ List.cons (congrArg (Prod.mk 8) col8_8_eq) (congrArg₂ List.cons
    (congrArg (Prod.mk 7) col8_7_eq) (congrArg₂ List.cons (congrArg (Prod.mk 6) col8_6_eq)
    (congrArg₂ List.cons (congrArg (Prod.mk 5) col8_5_eq) (congrArg₂ List.cons (congrArg (Prod.mk
    4) col8_4_eq) (congrArg₂ List.cons (congrArg (Prod.mk 3) col8_3_eq) (congrArg₂ List.cons
    (congrArg (Prod.mk 2) col8_2_eq) (congrArg₂ List.cons (congrArg (Prod.mk 1) col8_1_eq)
    (congrArg₂ List.cons (congrArg (Prod.mk 0) col8_0_eq) rfl)))))))))))))))))))))))

/-- `PropertyK3` holds for `appendixFamily 8 3 470000` on `Fin 23`. -/
theorem propertyK3_h8 : PropertyK3 8 (appendixFamily 8 3 470000) := by
  have hval_flat : (flatPool poolU8).allValid (appendixMaskMem 3 470000) 23 8 = true :=
    (flatPool_allValid poolU8).trans allValid_poolU8
  have hcov : coverCols (buildPoolCols poolU8 23) 8 allOnes8 = true :=
    (congrArg (fun cs ↦ coverCols cs 8 allOnes8) buildPoolCols_poolU8_eq).trans coverCols_h8_true
  have hones : allOnes8 = 2 ^ poolSize poolU8 - 1 :=
    allOnes8_eq.symm.trans (congrArg (fun x ↦ x - 1) (colOfPool_fst 0 poolU8))
  have hinit : ∀ idx : ℕ, allOnes8.testBit idx = true →
      idx < poolSize poolU8 ∧
        ∀ j : ℕ, 23 ≤ j → (2 ^ 23 * 0).testBit j = true →
          ((poolGet poolU8 idx).2).testBit j = true := by
    intro idx hbit
    rw [hones, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hbit
    exact ⟨hbit, fun _ _ hj ↦ by simp at hj⟩
  have hall := allMasksAll_of_coverCols allValid_poolU8 23 le_rfl 8 0
    allOnes8 (by decide) hinit hcov
  exact propertyK3_of_starPool (by decide) hval_flat hall

end FastBitsetK3

section CaseH8Assembly

/-- `PropertyK1` holds for `appendixFamily 8 3 470000` on `Fin 23`. -/
theorem propertyK1_h8 : PropertyK1 8 (appendixFamily 8 3 470000) :=
  propertyK1_of_recAll
    (recAll_step (recAll_step (recAll_step propertyK1_h8_shard0 propertyK1_h8_shard1) (recAll_step
      propertyK1_h8_shard2 propertyK1_h8_shard3)) (recAll_step (recAll_step propertyK1_h8_shard4
      propertyK1_h8_shard5) (recAll_step propertyK1_h8_shard6 propertyK1_h8_shard7)))

/-- `PropertyK2` holds for `appendixFamily 8 3 470000` on `Fin 23`. -/
theorem propertyK2_h8 : PropertyK2 8 (appendixFamily 8 3 470000) :=
  propertyK2_of_recAll
    (recAll_step (recAll_step (recAll_step propertyK2_h8_shard0 propertyK2_h8_shard1) (recAll_step
      propertyK2_h8_shard2 propertyK2_h8_shard3)) (recAll_step (recAll_step propertyK2_h8_shard4
      propertyK2_h8_shard5) (recAll_step propertyK2_h8_shard6 propertyK2_h8_shard7)))

/-- Exact cardinality `(appendixFamily 8 3 470000).card = 230726`. -/
theorem card_appendixFamily_h8 : (appendixFamily 8 3 470000).card = 230726 :=
  card_appendixFamily_of_recCount
    (recCount_step (recCount_step (recCount_step card_h8_shard0 card_h8_shard1 rfl) (recCount_step
      card_h8_shard2 card_h8_shard3 rfl) rfl) (recCount_step (recCount_step card_h8_shard4
      card_h8_shard5 rfl) (recCount_step card_h8_shard6 card_h8_shard7 rfl) rfl) rfl)

/-- Exact complement-family cardinality
`(complementAux 8 (appendixFamily 8 3 470000)).card = 259588`. -/
theorem card_complementAux_h8 : (complementAux 8 (appendixFamily 8 3 470000)).card = 259588 := by
  rw [complementAux_def,
    Finset.card_sdiff_of_subset (appendixFamily_subset_powersetCard 8 3 470000),
    card_appendixFamily_h8, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

end CaseH8Assembly

section SmallAndMainTheorems

open Hypergraph

universe u

/-- Deterministic SplitMix64 `h`-subset witness family on `Fin (3 * h - 1)` for `4 ≤ h ≤ 8` with
seed-threshold pairs `(600, 650000)`, `(102, 550000)`, `(77, 550000)`, `(55, 520000)`, and
`(3, 470000)` (defaulting to `∅` outside `(4, 5, 6, 7, 8)`). -/
@[expose] def appendixWitnessFamily (h : ℕ) : Finset (Finset (Fin (3 * h - 1))) :=
  match h with
  | 4 => appendixFamily 4 600 650000
  | 5 => appendixFamily 5 102 550000
  | 6 => appendixFamily 6 77 550000
  | 7 => appendixFamily 7 55 520000
  | 8 => appendixFamily 8 3 470000
  | _ => ∅

/-- Evaluation of `appendixWitnessFamily` at `h = 4`. -/
@[simp]
theorem appendixWitnessFamily_four : appendixWitnessFamily 4 = appendixFamily 4 600 650000 := rfl

/-- Evaluation of `appendixWitnessFamily` at `h = 5`. -/
@[simp]
theorem appendixWitnessFamily_five : appendixWitnessFamily 5 = appendixFamily 5 102 550000 := rfl

/-- Evaluation of `appendixWitnessFamily` at `h = 6`. -/
@[simp]
theorem appendixWitnessFamily_six : appendixWitnessFamily 6 = appendixFamily 6 77 550000 := rfl

/-- Evaluation of `appendixWitnessFamily` at `h = 7`. -/
@[simp]
theorem appendixWitnessFamily_seven : appendixWitnessFamily 7 = appendixFamily 7 55 520000 := rfl

/-- Evaluation of `appendixWitnessFamily` at `h = 8`. -/
@[simp]
theorem appendixWitnessFamily_eight : appendixWitnessFamily 8 = appendixFamily 8 3 470000 := rfl

/-- For every integer `4 ≤ h ≤ 8`, `appendixWitnessFamily h` is an `h`-uniform family on
`Fin (3 * h - 1)` satisfying `PropertyK1`, `PropertyK2`, and `PropertyK3`. -/
theorem propertyK123_appendixWitnessFamily_small {h : ℕ} (h4 : 4 ≤ h) (h8 : h ≤ 8) :
    appendixWitnessFamily h ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h ∧
      PropertyK1 h (appendixWitnessFamily h) ∧
      PropertyK2 h (appendixWitnessFamily h) ∧
      PropertyK3 h (appendixWitnessFamily h) := by
  have hcases : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨appendixFamily_subset_powersetCard 4 600 650000,
      propertyK1_h4, propertyK2_h4, propertyK3_h4⟩
  · exact ⟨appendixFamily_subset_powersetCard 5 102 550000,
      propertyK1_h5, propertyK2_h5, propertyK3_h5⟩
  · exact ⟨appendixFamily_subset_powersetCard 6 77 550000,
      propertyK1_h6, propertyK2_h6, propertyK3_h6⟩
  · exact ⟨appendixFamily_subset_powersetCard 7 55 520000,
      propertyK1_h7, propertyK2_h7, propertyK3_h7⟩
  · exact ⟨appendixFamily_subset_powersetCard 8 3 470000,
      propertyK1_h8, propertyK2_h8, propertyK3_h8⟩

/-- For every integer `4 ≤ h ≤ 8`, there exists an `h`-uniform family
`K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h` satisfying `PropertyK1`,
`PropertyK2`, and `PropertyK3`. -/
theorem exists_K_of_four_le_le_eight {h : ℕ} (h4 : 4 ≤ h) (h8 : h ≤ 8) :
    ∃ K : Finset (Finset (Fin (3 * h - 1))),
      K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K :=
  ⟨appendixWitnessFamily h, propertyK123_appendixWitnessFamily_small h4 h8⟩

/-- For every integer `h ≥ 4`, there exists an `h`-uniform family
`K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h` satisfying `PropertyK1`,
`PropertyK2`, and `PropertyK3`. -/
theorem exists_K_of_four_le (h : ℕ) (hh : 4 ≤ h) :
    ∃ K : Finset (Finset (Fin (3 * h - 1))),
      K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K := by
  by_cases h8 : h ≤ 8
  · exact exists_K_of_four_le_le_eight hh h8
  · exact exists_K_of_nine_le h (by omega)

/-- For every integer `h ≥ 4` and every finite type `V` of cardinality `3 * h - 1`, there exists
an `h`-uniform family `K ⊆ (Finset.univ : Finset V).powersetCard h` satisfying `PropertyK1`,
`PropertyK2`, and `PropertyK3`. -/
theorem exists_K_of_four_le_of_card {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ}
    (hh : 4 ≤ h) (hcard : Fintype.card V = 3 * h - 1) :
    ∃ K : Finset (Finset V),
      K ⊆ (Finset.univ : Finset V).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K :=
  exists_K_of_fin hcard (exists_K_of_four_le h hh)

/-- For every integer `h ≥ 4`, there exists a finite `(2 * h - 1)`-uniform hypergraph `H` which
has no polychromatic `3`-coloring, while every `h`-heavy restricted subhypergraph of `H` is
polychromatic `2`-colorable. -/
theorem exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring (h : ℕ) (hh : 4 ≤ h) :
    ∃ (V : Type u) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform (2 * h - 1) ∧
      ¬ IsPolychromaticColorable H 3 ∧
      ∀ H' : Hypergraph V,
        IsRestrictedSubhypergraph H' H → IsHeavy H' h → IsPolychromaticColorable H' 2 := by
  have hcard : Fintype.card (ULift.{u} (Fin (3 * h - 1))) = 3 * h - 1 := by simp
  obtain ⟨K, -, hk1, hk2, hk3⟩ := exists_K_of_four_le_of_card hh hcard
  refine ⟨ULift.{u} (Fin (3 * h - 1)), complementHypergraph h K, Set.toFinite _, ?_⟩
  exact complementHypergraph_properties_of_K123
    (V := ULift.{u} (Fin (3 * h - 1))) (by omega) hcard hk1 hk2 hk3

/-- Equivalent formulation of `exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring`
stating `2`-colorability of `h`-heavy restricted subhypergraphs via `Hypergraph.IsTwoColorable`. -/
theorem exists_two_mul_sub_one_uniform_isTwoColorable (h : ℕ) (hh : 4 ≤ h) :
    ∃ (V : Type u) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform (2 * h - 1) ∧
      ¬ IsPolychromaticColorable H 3 ∧
      ∀ H' : Hypergraph V,
        IsRestrictedSubhypergraph H' H → IsHeavy H' h → H'.IsTwoColorable := by
  obtain ⟨V, H, hfin, hunif, hno3, hsub⟩ :=
    exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring.{u} h hh
  refine ⟨V, H, hfin, hunif, hno3, fun H' hres hheavy ↦ ?_⟩
  exact (isPolychromaticColorable_two_iff_isTwoColorable H').mp (hsub H' hres hheavy)

/-- Equivalent formulation of `exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring`
stating Property B of `h`-heavy restricted subhypergraphs via `Hypergraph.HasPropertyB`. -/
theorem exists_two_mul_sub_one_uniform_hasPropertyB (h : ℕ) (hh : 4 ≤ h) :
    ∃ (V : Type u) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform (2 * h - 1) ∧
      ¬ IsPolychromaticColorable H 3 ∧
      ∀ H' : Hypergraph V,
        IsRestrictedSubhypergraph H' H → IsHeavy H' h → H'.HasPropertyB := by
  obtain ⟨V, H, hfin, hunif, hno3, hsub⟩ :=
    exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring.{u} h hh
  refine ⟨V, H, hfin, hunif, hno3, fun H' hres hheavy ↦ ?_⟩
  exact (isPolychromaticColorable_two_iff_hasPropertyB H').mp (hsub H' hres hheavy)

/-- For every integer `h ≥ 3`, there exists a finite `(2 * h - 1)`-uniform hypergraph `H` which
has no polychromatic `3`-coloring, while every `h`-heavy restricted subhypergraph of `H` is
polychromatic `2`-colorable. -/
theorem exists_two_mul_sub_one_uniform_of_three_le (h : ℕ) (hh : 3 ≤ h) :
    ∃ (V : Type u) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform (2 * h - 1) ∧
      ¬ IsPolychromaticColorable H 3 ∧
      ∀ H' : Hypergraph V,
        IsRestrictedSubhypergraph H' H → IsHeavy H' h → IsPolychromaticColorable H' 2 := by
  by_cases h3 : h = 3
  · subst h3
    exact exists_five_uniform_no_polychromatic_three_coloring.{u}
  · exact exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring.{u} h (by omega)

end SmallAndMainTheorems

end Papers.arxiv_2604_24412

end
