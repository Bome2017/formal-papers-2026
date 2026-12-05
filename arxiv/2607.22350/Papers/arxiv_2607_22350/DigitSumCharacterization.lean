module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.DigitSumSubgraph

/-!
# Eulerian Characterization of Digit-Sum Subgraphs

This module completes the formalization of Section 4 of Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4), proving the constant-digit-sum
Eulerian characterization and deriving the general range theorem and prefix/suffix result:

1. **Constant-digit-sum Eulerian characterization (`theorem_S_characteristic_i`,
   `theorem_S_characteristic`, Theorem 4.5)**: for $n \ge 2$, $k > 2$, and
   $0 \le r \le (k - 1) n$, $S_k^{r,r}(n-1)$ is Eulerian if and only if
   $r \in \{0, 1, (k - 1) n - 1, (k - 1) n\}$.
2. **Range Eulerian theorem (`corollary_S_characteristic`, Corollary 4.6)**: for $n \ge 2$,
   $k \ge 2$, and $0 \le r < s \le (k - 1) n$, $S_k^{r,s}(n-1)$ is Eulerian, yielding
   periodic cut-down de Bruijn sequences (`exists_digitSum_cutDownDeBruijnSeq`).
3. **Prefix and suffix digit-sum subdigraphs (`lemma_old_S_lemma`, Result 4.1)**: for
   $k \ge 2$, $n \ge 2$, and $0 \le s \le n(k - 1)$, both $S_k^{0,s}(n-1)$ and
   $S_k^{s,n(k-1)}(n-1)$ are Eulerian.

## Main declarations

- `theorem_S_characteristic_i`, `theorem_S_characteristic`
- `corollary_S_characteristic`, `lemma_old_S_lemma`, `exists_digitSum_cutDownDeBruijnSeq`

## Source correspondence

Corresponds to Theorem 4.5, Corollary 4.6, and Result 4.1 of
`arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section DigitSumCharacterisation

private def maxDigitCount {k n : ℕ} (a : KTuple k n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (coord a i).val = k - 1).card

private lemma maxDigitCount_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    maxDigitCount (cyclicShift a) = maxDigitCount a := by
  rw[maxDigitCount, maxDigitCount]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
  · intro i hi
    simp only[Finset.mem_filter, Finset.mem_univ, true_and, coord_cyclicShift hn] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    have hv := congrArg Fin.val h
    dsimp at hv
    have hsub := congrArg (fun x ↦ (x + (n - 1)) % n) hv
    have h1 : (i₁.1 + 1 + (n - 1)) % n = i₁.1 % n := by
      have : i₁.1 + 1 + (n - 1) = i₁.1 + n := by omega
      rw[this, Nat.add_mod_right]
    have h2 : (i₂.1 + 1 + (n - 1)) % n = i₂.1 % n := by
      have : i₂.1 + 1 + (n - 1) = i₂.1 + n := by omega
      rw[this, Nat.add_mod_right]
    rw[Nat.mod_add_mod, Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt i₁.2,
      Nat.mod_eq_of_lt i₂.2] at hsub
    exact Fin.ext hsub
  · intro j hj
    simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let i : Fin n := ⟨(j.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
    have hi_eq : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
      ext; dsimp [i]
      have hsum : j.1 + (n - 1) + 1 = j.1 + n := by omega
      rw[Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    refine ⟨i, ?_, hi_eq⟩
    simp only[Finset.mem_filter, Finset.mem_univ, true_and, coord_cyclicShift hn, hi_eq]
    exact hj

private lemma walk_preserves_cyclic_invariant {k n r : ℕ} [NeZero k] (hn : 2 ≤ n)
    (P : KTuple k n → Prop) (hP : ∀ x, P (cyclicShift x) ↔ P x)
    {u v : KTuple k (n - 1)} (hu : u ∈ (digitSumSubgraph (k := k) hn r r).verts)
    (hv : v ∈ (digitSumSubgraph (k := k) hn r r).verts)
    (hrt : Relation.ReflTransGen (digitSumSubgraph (k := k) hn r r).coe.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    ∀ x : KTuple k (n - 1), (digitSumSubgraph (k := k) hn r r).Adj x u →
      P (edgeTuple hn x u) →
      ∃ y : KTuple k (n - 1), (digitSumSubgraph (k := k) hn r r).Adj y v ∧
        P (edgeTuple hn y v) := by
  let S := digitSumSubgraph (k := k) hn r r
  generalize hx : (⟨u, hu⟩ : S.verts) = vx at hrt
  generalize hy : (⟨v, hv⟩ : S.verts) = vy at hrt
  induction hrt generalizing v with
  | refl =>
    intro x hxu hPx
    have huv := congrArg Subtype.val (hx.trans hy.symm)
    dsimp at huv
    subst huv
    exact ⟨x, hxu, hPx⟩
  | @tail w z _ hwz ih =>
    intro x hxu hPx
    have hvz := congrArg Subtype.val hy
    dsimp at hvz
    subst hvz
    obtain ⟨y, hyw, hPy⟩ := ih w.2 rfl x hxu hPx
    let e₁ := edgeTuple hn y w.1
    let e₂ := edgeTuple hn w.1 z.1
    have he₁_adj : S.Adj (tupleSrc hn e₁) (tupleDst hn e₁) := by
      rw[tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyw.1]; exact hyw
    have he₂_adj : S.Adj (tupleSrc hn e₂) (tupleDst hn e₂) := by
      rw[tupleSrc_edgeTuple, tupleDst_edgeTuple hn hwz.1]; exact hwz
    have hsrc_dst : tupleSrc hn e₂ = tupleDst hn e₁ := by
      rw[tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyw.1]
    have he₂_eq : e₂ = stepTuple e₁ (coord e₂ ⟨n - 1, by omega⟩) :=
      eq_stepTuple_of_tupleSrc_eq_tupleDst hn hsrc_dst
    have hy_eq := (lemma_S_successor_rule hn r e₁ (coord e₂ ⟨n - 1, by omega⟩) he₁_adj).mp
      (he₂_eq ▸ he₂_adj)
    have hcyc : e₂ = cyclicShift e₁ := by
      rw[he₂_eq, hy_eq, stepTuple_coord_zero (by omega)]
    exact ⟨w.1, hwz, by rw[show edgeTuple hn w.1 z.1 = e₂ from rfl, hcyc, hP]; exact hPy⟩

/-- Theorem 4.5(i): for $n \ge 2$, $k > 2$, and
$0 \le r \le (k - 1) n$, the constant-digit-sum subdigraph $S_k^{r,r}(n-1)$ is Eulerian if and
only if $r \in \{0, 1, (k - 1) n - 1, (k - 1) n\}$. -/
theorem theorem_S_characteristic_i {k n r : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hr : r ≤ (k - 1) * n) :
    IsEulerianSubgraph (digitSumSubgraph (k := k) hn r r) ↔
      r = 0 ∨ r = 1 ∨ r = (k - 1) * n - 1 ∨ r = (k - 1) * n := by
  have : Fact (1 < k) := ⟨by omega⟩
  let S := digitSumSubgraph (k := k) hn r r
  constructor
  · intro ⟨_, _, hsc⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hr0, hr1, hrn1, hrn⟩ := hnot
    have hr_lo : 2 ≤ r := by omega
    have hr_hi : r + 2 ≤ (k - 1) * n := by omega
    have hdisj : ∃ a b : KTuple k n, digitSum a = r ∧ digitSum b = r ∧
        (hammingWeight a ≠ hammingWeight b ∨ maxDigitCount a ≠ maxDigitCount b) := by
      by_cases hr_small : r ≤ k - 1
      · let a : KTuple k n := tupleOfFn fun i : Fin n ↦ if i.1 = 0 then (r : ZMod k) else 0
        let b : KTuple k n :=
          tupleOfFn fun i : Fin n ↦
            if i.1 = 0 then ((r - 1 : ℕ) : ZMod k) else if i.1 = 1 then 1 else 0
        have hr_nz : (r : ZMod k) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0
          rw[ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        have hr1_nz : ((r - 1 : ℕ) : ZMod k) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0
          rw[ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        have hone_nz : (1 : ZMod k) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0; rw[ZMod.val_one, ZMod.val_zero] at this; omega
        have hda : digitSum a = r := by
          rw[digitSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
          have h0 : (coord a ⟨0, by omega⟩).val = r := by
            simp[a, ZMod.val_natCast_of_lt (by omega : r < k)]
          have her : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (coord a i).val = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp[a, hne]
          omega
        have hdb : digitSum b = r := by
          have hne01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hmem1 : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
            Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ _⟩
          rw[digitSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩),
            ← Finset.add_sum_erase _ _ hmem1]
          have h0 : (coord b ⟨0, by omega⟩).val = r - 1 := by
            simp[b, ZMod.val_natCast_of_lt (by omega : r - 1 < k)]
          have h1 : (coord b ⟨1, by omega⟩).val = 1 := by simp[b, ZMod.val_one]
          have her :
              ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, (coord b i).val = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw[Finset.mem_erase, Finset.mem_erase] at hi
              have hne0 : i.1 ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
              have hne1 : i.1 ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
              simp[b, hne0, hne1]
          omega
        have hwa : hammingWeight a = 1 := by
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ coord a i ≠ 0) = {⟨0, by omega⟩} := by
            ext i; simp only[a, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, coord_tupleOfFn]
            by_cases hi0 : i.1 = 0
            · have : i = ⟨0, by omega⟩ := Fin.ext hi0; simp[this, hr_nz]
            · have : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h); simp[hi0, this]
          rw[hammingWeight_def, hfilt, Finset.card_singleton]
        have hwb : hammingWeight b = 2 := by
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ coord b i ≠ 0) =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i; simp only[b, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, coord_tupleOfFn]
            by_cases hi0 : i.1 = 0
            · have : i = ⟨0, by omega⟩ := Fin.ext hi0; simp[this, hr1_nz]
            · by_cases hi1 : i.1 = 1
              · have : i = ⟨1, by omega⟩ := Fin.ext hi1; simp[this, hone_nz]
              · have hne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
                have hne1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi1 (congrArg Fin.val h)
                simp[hi0, hi1, hne0, hne1]
          rw[hammingWeight_def, hfilt, Finset.card_pair (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        exact ⟨a, b, hda, hdb, .inl (by omega)⟩
      · let s := r / (k - 1)
        let t := r % (k - 1)
        have hs_def : s = r / (k - 1) := rfl
        have ht_def : t = r % (k - 1) := rfl
        have hdiv_r := Nat.div_add_mod r (k - 1)
        rw[Nat.mul_comm (k - 1)] at hdiv_r
        have ht_lt : t < k - 1 := Nat.mod_lt r (by omega : 0 < k - 1)
        have hs_pos : 1 ≤ s := by
          by_contra h0
          change ¬ 1 ≤ r / (k - 1) at h0
          have hzero : r / (k - 1) = 0 := Nat.eq_zero_of_not_pos h0
          rw[hzero] at hdiv_r
          simp only[Nat.zero_mul, Nat.zero_add] at hdiv_r
          omega
        have hs_lt : s < n := by
          by_contra hge
          have hmul := Nat.mul_le_mul_right (k - 1) (show n ≤ r / (k - 1) by omega)
          have hcomm : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
          omega
        let a := canonicalDigitSum k n r
        have hcomm_n : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
        have hda : digitSum a = r := digitSum_canonicalDigitSum (by omega : 2 ≤ k) (by omega)
        by_cases hfull : s = n - 1
        · have hmul_sub : (n - 1) * (k - 1) + (k - 1) = n * (k - 1) := by
            cases n with | zero => omega | succ m => simp[Nat.succ_mul]
          have hq_eq : r / (k - 1) = n - 1 := by omega
          rw[hq_eq] at hdiv_r
          have hkm1_ge2 : 2 ≤ k - 1 := by omega
          have hr_hi' : r + 2 ≤ (n - 1) * (k - 1) + (k - 1) := by
            linarith [hr_hi, hcomm_n, hmul_sub]
          have ht_le : t ≤ k - 3 := by change r % (k - 1) ≤ k - 3; omega
          let p0 : Fin n := ⟨n - 2, by omega⟩
          let p1 : Fin n := ⟨n - 1, by omega⟩
          have hp01 : p0 ≠ p1 := by
            intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
          let b : KTuple k n :=
            updateCoord (updateCoord a p0 ((k - 2 : ℕ) : ZMod k)) p1 ((t + 1 : ℕ) : ZMod k)
          have ha_p0 : (coord a p0).val = k - 1 := by
            have hilt : p0.1 < r / (k - 1) := by dsimp [p0]; omega
            simp[a, canonicalDigitSum_def, hilt, ZMod.val_natCast_of_lt (by omega : k - 1 < k)]
          have ha_p1 : (coord a p1).val = t := by
            have heq : p1.1 = r / (k - 1) := by dsimp [p1]; omega
            simp[a, canonicalDigitSum_def, t, heq, ZMod.val_natCast_of_lt (by omega : t < k)]
          have hdb : digitSum b = r := by
            let b₁ := updateCoord a p0 ((k - 2 : ℕ) : ZMod k)
            have hd1 : digitSum b₁ + (k - 1) = r + (k - 2) := by
              have h := digitSum_updateCoord a p0 ((k - 2 : ℕ) : ZMod k)
              rw[ha_p0, ZMod.val_natCast_of_lt (by omega : k - 2 < k), hda] at h
              exact h
            have hd2 := digitSum_updateCoord b₁ p1 ((t + 1 : ℕ) : ZMod k)
            have hb₁_p1 : coord b₁ p1 = coord a p1 := by simp[b₁, hp01.symm]
            rw[hb₁_p1, ha_p1, ZMod.val_natCast_of_lt (by omega : t + 1 < k)] at hd2
            change digitSum (updateCoord b₁ p1 ((t + 1 : ℕ) : ZMod k)) = r
            omega
          have hmc_a : maxDigitCount a = n - 1 := by
            have hfilt : (Finset.univ.filter fun i : Fin n ↦ (coord a i).val = k - 1) =
                Finset.univ.erase p1 := by
              ext i; rw[Finset.mem_filter, Finset.mem_erase]
              simp only[a, canonicalDigitSum_def, coord_tupleOfFn, Finset.mem_univ, and_true,
                true_and]
              by_cases hip1 : i = p1
              · subst hip1
                have heq : p1.1 = r / (k - 1) := by dsimp [p1]; omega
                simp[heq, ZMod.val_natCast_of_lt (by omega : r % (k - 1) < k)]; omega
              · have hilt : i.1 < r / (k - 1) := by
                  have hne : i.1 ≠ p1.1 := fun h ↦ hip1 (Fin.ext h)
                  have := i.2; dsimp [p1] at hne; omega
                simp[hilt, hip1, ZMod.val_natCast_of_lt (by omega : k - 1 < k)]
            rw[maxDigitCount, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
          have hmc_b : maxDigitCount b = n - 2 := by
            have hfilt : (Finset.univ.filter fun i : Fin n ↦ (coord b i).val = k - 1) =
                (Finset.univ.erase p1).erase p0 := by
              ext i; rw[Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
              simp only[Finset.mem_univ, and_true, true_and]
              by_cases hip1 : i = p1
              · subst hip1
                simp only[b, coord_updateCoord, ↓reduceIte,
                  ZMod.val_natCast_of_lt (by omega : t + 1 < k)]
                omega
              · by_cases hip0 : i = p0
                · subst hip0
                  simp[b, hp01, ZMod.val_natCast_of_lt (by omega : k - 2 < k)]; omega
                · have hilt : i.1 < r / (k - 1) := by
                    have hne1 : i.1 ≠ p1.1 := fun h ↦ hip1 (Fin.ext h)
                    have := i.2; dsimp [p1] at hne1; omega
                  simp[b, a, canonicalDigitSum_def, hip0, hip1, hilt,
                    ZMod.val_natCast_of_lt (by omega : k - 1 < k)]
            rw[maxDigitCount, hfilt,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp01, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          exact ⟨a, b, hda, hdb, .inr (by omega)⟩
        · let p0 : Fin n := ⟨s - 1, by omega⟩
          let p1 : Fin n := ⟨s + 1, by omega⟩
          have hp01 : p0 ≠ p1 := by
            intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
          let b : KTuple k n :=
            updateCoord (updateCoord a p0 ((k - 2 : ℕ) : ZMod k)) p1 1
          have ha_p0 : (coord a p0).val = k - 1 := by
            have hilt : p0.1 < r / (k - 1) := by dsimp [p0]; omega
            simp[a, canonicalDigitSum_def, hilt, ZMod.val_natCast_of_lt (by omega : k - 1 < k)]
          have ha_p1 : (coord a p1).val = 0 := by
            have hgt : r / (k - 1) < p1.1 := by dsimp [p1]; omega
            simp[a, canonicalDigitSum_def, show ¬(p1.1 < r / (k - 1)) by omega,
              show p1.1 ≠ r / (k - 1) by omega]
          have hdb : digitSum b = r := by
            let b₁ := updateCoord a p0 ((k - 2 : ℕ) : ZMod k)
            have hd1 : digitSum b₁ + (k - 1) = r + (k - 2) := by
              have h := digitSum_updateCoord a p0 ((k - 2 : ℕ) : ZMod k)
              rw[ha_p0, ZMod.val_natCast_of_lt (by omega : k - 2 < k), hda] at h
              exact h
            have hd2 := digitSum_updateCoord b₁ p1 1
            have hb₁_p1 : coord b₁ p1 = coord a p1 := by simp[b₁, hp01.symm]
            rw[hb₁_p1, ha_p1, ZMod.val_one] at hd2
            change digitSum (updateCoord b₁ p1 1) = r
            omega
          have hfilt_s_card : (Finset.univ.filter fun i : Fin n ↦ i.1 < s).card = s := by
            have hbij :
                (Finset.univ.filter fun i : Fin n ↦ i.1 < s).card = (Finset.range s).card := by
              refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ ?_ ?_
              · intro i hi; simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact Finset.mem_range.mpr hi
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro m hm; rw[Finset.mem_range] at hm; exact ⟨⟨m, by omega⟩, by simp[hm], rfl⟩
            rw[hbij, Finset.card_range]
          have hmc_a : maxDigitCount a = s := by
            have hfilt : (Finset.univ.filter fun i : Fin n ↦ (coord a i).val = k - 1) =
                Finset.univ.filter fun i : Fin n ↦ i.1 < s := by
              ext i; simp only[a, canonicalDigitSum_def, Finset.mem_filter, Finset.mem_univ,
                true_and, coord_tupleOfFn, ← hs_def]
              split_ifs with hlt heq
              · simp only[ZMod.val_natCast_of_lt (by omega : k - 1 < k), true_iff]
                exact hlt
              · simp[ZMod.val_natCast_of_lt (by omega : r % (k - 1) < k)]; omega
              · simp; omega
            rw[maxDigitCount, hfilt, hfilt_s_card]
          have hmc_b : maxDigitCount b = s - 1 := by
            have hfilt : (Finset.univ.filter fun i : Fin n ↦ (coord b i).val = k - 1) =
                (Finset.univ.filter fun i : Fin n ↦ i.1 < s).erase p0 := by
              ext i; rw[Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
              simp only[Finset.mem_univ, true_and]
              by_cases hip1 : i = p1
              · subst hip1
                simp[b, ZMod.val_one]; dsimp [p1]; omega
              · by_cases hip0 : i = p0
                · subst hip0
                  simp[b, hp01, ZMod.val_natCast_of_lt (by omega : k - 2 < k)]; omega
                · simp only[b, coord_updateCoord, hip1, hip0, ↓reduceIte, a, canonicalDigitSum_def,
                    coord_tupleOfFn, ← hs_def]
                  split_ifs with hlt heq
                  · simp only[ZMod.val_natCast_of_lt (by omega : k - 1 < k), true_iff]
                    exact ⟨hip0, hlt⟩
                  · simp[ZMod.val_natCast_of_lt (by omega : r % (k - 1) < k)]; omega
                  · simp; omega
            rw [maxDigitCount, hfilt,
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp [p0]; omega⟩), hfilt_s_card]
          exact ⟨a, b, hda, hdb, .inr (by omega)⟩
    obtain ⟨a, b, hda, hdb, hneq⟩ := hdisj
    have hadj_a : S.Adj (tupleSrc hn a) (tupleDst hn a) :=
      (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r r a).mpr (by omega)
    have hadj_b : S.Adj (tupleSrc hn b) (tupleDst hn b) :=
      (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r r b).mpr (by omega)
    have hreach := hsc ⟨tupleDst hn a, S.tail_vert hadj_a⟩ ⟨tupleDst hn b, S.tail_vert hadj_b⟩
    have he_eq_b : ∀ y : KTuple k (n - 1), S.Adj y (tupleDst hn b) →
        edgeTuple hn y (tupleDst hn b) = b := by
      intro y hyb
      let e := edgeTuple hn y (tupleDst hn b)
      have he_adj : S.Adj (tupleSrc hn e) (tupleDst hn e) := by
        simpa[e, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyb.1] using hyb
      have hde : digitSum e = r := by
        rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff] at he_adj; omega
      have hdst_eq : tupleDst hn e = tupleDst hn b := tupleDst_edgeTuple hn hyb.1
      have he_pos : ∀ i : Fin n, 1 ≤ i.1 → coord e i = coord b i := by
        intro i hi1
        have hc := congrArg (fun u ↦ coord u ⟨i.1 - 1, by have := i.2; omega⟩) hdst_eq
        simp only[coord_tupleDst] at hc
        have hidx : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin n) = i := by ext; dsimp; omega
        rwa [hidx] at hc
      have he0 : coord e ⟨0, by omega⟩ = coord b ⟨0, by omega⟩ := by
        have se := digitSum e
        have hsplit (z : KTuple k n) :
            digitSum z = (coord z ⟨0, by omega⟩).val +
              ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (coord z i).val := by
          rw[digitSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
        have her :
            ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (coord e i).val =
              ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (coord b i).val := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          rw[he_pos i (by omega)]
        have h1 := hsplit e
        have h2 := hsplit b
        apply ZMod.val_injective k
        omega
      ext i
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rwa [this]
      · exact he_pos i (by omega)
    rcases hneq with hhw_ne | hmc_ne
    · obtain ⟨y, hyb, hy_hw⟩ := walk_preserves_cyclic_invariant hn
        (fun z ↦ hammingWeight z = hammingWeight a)
        (fun z ↦ by rw[hammingWeight_cyclicShift (by omega)])
        (S.tail_vert hadj_a) (S.tail_vert hadj_b) hreach (tupleSrc hn a) hadj_a
        (by rw[edgeTuple_tupleSrc_tupleDst])
      rw[he_eq_b y hyb] at hy_hw
      exact hhw_ne hy_hw.symm
    · obtain ⟨y, hyb, hy_mc⟩ := walk_preserves_cyclic_invariant hn
        (fun z ↦ maxDigitCount z = maxDigitCount a)
        (fun z ↦ by rw[maxDigitCount_cyclicShift (by omega)])
        (S.tail_vert hadj_a) (S.tail_vert hadj_b) hreach (tupleSrc hn a) hadj_a
        (by rw[edgeTuple_tupleSrc_tupleDst])
      rw[he_eq_b y hyb] at hy_mc
      exact hmc_ne hy_mc.symm
  · intro hcases
    rw [isEulerianSubgraph_iff]
    classical
    have hcomm : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
    refine ⟨digitSumSubgraph_nonempty (by omega : 2 ≤ k) hn (by omega) (by omega),
      lemma_S_balanced (k := k) hn r r, ?_⟩
    apply isStronglyConnected_weightSubgraph_of_edgeReachable hn digitSumQ
      (digitSumQ_cyclicShift (by omega)) (r : ℚ) (r : ℚ)
    intro a b ha_lo ha_hi hb_lo hb_hi
    have hda : digitSum a = r := by
      have h1 : r ≤ digitSum a := by simpa[digitSumQ_def] using ha_lo
      have h2 : digitSum a ≤ r := by simpa[digitSumQ_def] using ha_hi
      omega
    have hdb : digitSum b = r := by
      have h1 : r ≤ digitSum b := by simpa[digitSumQ_def] using hb_lo
      have h2 : digitSum b ≤ r := by simpa[digitSumQ_def] using hb_hi
      omega
    rcases hcases with hr0 | hr1 | hrn1 | hrn
    · subst hr0
      have ha0 : a = b := by
        ext i
        rw[(digitSum_eq_zero_iff a).mp hda i, (digitSum_eq_zero_iff b).mp hdb i]
      subst ha0
      exact .refl _ _ a
    · subst hr1
      have hex_one (z : KTuple k n) (hdz : digitSum z = 1) :
          ∃ u : Fin n, coord z u = 1 ∧ ∀ i : Fin n, i ≠ u → coord z i = 0 := by
        have hpos : ∃ u : Fin n, 0 < (coord z u).val := by
          by_contra hall; push Not at hall
          have : digitSum z = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
          omega
        obtain ⟨u, hu⟩ := hpos
        rw[digitSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hdz
        have hu_val : (coord z u).val = 1 := by omega
        have her_zero : ∑ i ∈ Finset.univ.erase u, (coord z i).val = 0 := by omega
        refine ⟨u, ZMod.val_injective k (by rw[hu_val, ZMod.val_one]), fun i hi ↦ ?_⟩
        have h0 :=
          (Finset.sum_eq_zero_iff.mp her_zero) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
        exact (ZMod.val_eq_zero _).mp h0
      obtain ⟨u, hu1, hu_other⟩ := hex_one a hda
      obtain ⟨v, hv1, hv_other⟩ := hex_one b hdb
      have hiter : ∀ (m : ℕ) (z : KTuple k n),
          digitSumQ (cyclicShift^[m] z) = digitSumQ z := by
        intro m z
        induction m with
        | zero => rfl
        | succ m ih =>
          rw[Function.iterate_succ_apply', digitSumQ_cyclicShift (by omega), ih]
      let a' := cyclicShift^[u.1] a
      let b' := cyclicShift^[v.1 + 1] b
      have hda' : digitSum a' = 1 := by
        have h := hiter u.1 a; simpa[a', digitSumQ_def, hda] using h
      have hdb' : digitSum b' = 1 := by
        have h := hiter (v.1 + 1) b; simpa[b', digitSumQ_def, hdb] using h
      have hadj_a' : S.Adj (tupleSrc hn a') (tupleDst hn a') :=
        (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn 1 1 a').mpr (by omega)
      have hadj_b' : S.Adj (tupleSrc hn b') (tupleDst hn b') :=
        (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn 1 1 b').mpr (by omega)
      have hdst_src : tupleDst hn a' = tupleSrc hn b' := by
        ext i
        rw[coord_tupleDst, coord_tupleSrc]
        have hca : coord a' ⟨i.1 + 1, by have := i.2; omega⟩ =
            coord a ⟨(i.1 + 1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ :=
          coord_iterate_cyclicShift (by omega) u.1 a ⟨i.1 + 1, by have := i.2; omega⟩
        have hcb : coord b' ⟨i.1, by have := i.2; omega⟩ =
            coord b ⟨(i.1 + (v.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ :=
          coord_iterate_cyclicShift (by omega) (v.1 + 1) b ⟨i.1, by have := i.2; omega⟩
        rw[hca, hcb]
        have ha0 : (⟨(i.1 + 1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ u := by
          intro h; have hv' := congrArg Fin.val h; dsimp at hv'
          have hlt : i.1 + 1 < n := by have := i.2; omega
          have hmod : (u.1 + (i.1 + 1)) % n = u.1 := by
            have : u.1 + (i.1 + 1) = i.1 + 1 + u.1 := by omega
            rw[this, hv']
          have hsub := congrArg (fun x ↦ (x + (n - u.1)) % n) hmod
          have h1 : (u.1 + (i.1 + 1) + (n - u.1)) % n = (i.1 + 1) % n := by
            have : u.1 + (i.1 + 1) + (n - u.1) = (i.1 + 1) + n := by omega
            rw[this, Nat.add_mod_right]
          have h2 : (u.1 + (n - u.1)) % n = 0 := by
            have : u.1 + (n - u.1) = n := by omega
            rw[this, Nat.mod_self]
          rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt hlt] at hsub; omega
        have hb0 : (⟨(i.1 + (v.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ v := by
          intro h; have hv' := congrArg Fin.val h; dsimp at hv'
          have hlt : i.1 + 1 < n := by have := i.2; omega
          have hmod : (v.1 + (i.1 + 1)) % n = v.1 := by
            have : v.1 + (i.1 + 1) = i.1 + (v.1 + 1) := by omega
            rw[this, hv']
          have hsub := congrArg (fun x ↦ (x + (n - v.1)) % n) hmod
          have h1 : (v.1 + (i.1 + 1) + (n - v.1)) % n = (i.1 + 1) % n := by
            have : v.1 + (i.1 + 1) + (n - v.1) = (i.1 + 1) + n := by omega
            rw[this, Nat.add_mod_right]
          have h2 : (v.1 + (n - v.1)) % n = 0 := by
            have : v.1 + (n - v.1) = n := by omega
            rw[this, Nat.mod_self]
          rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt hlt] at hsub; omega
        rw[hu_other _ ha0, hv_other _ hb0]
      have h1 : EdgeReachable S hn a a' :=
        edgeReachable_iterate_cyclicShift hn digitSumQ (digitSumQ_cyclicShift (by omega))
          1 1 ha_lo ha_hi u.1
      have h2 : EdgeReachable S hn a' b' := .of_tupleDst_eq_tupleSrc hdst_src
      have h3 : EdgeReachable S hn b' b := by
        have hrem := edgeReachable_iterate_cyclicShift (a := b') hn digitSumQ
          (digitSumQ_cyclicShift (by omega)) 1 1
          (by simp[digitSumQ_def, hdb']) (by simp[digitSumQ_def, hdb']) (n - (v.1 + 1))
        have hcyc_eq : cyclicShift^[n - (v.1 + 1)] b' = b := by
          have hsum : n - (v.1 + 1) + (v.1 + 1) = n := by omega
          calc cyclicShift^[n - (v.1 + 1)] (cyclicShift^[v.1 + 1] b)
              = cyclicShift^[n - (v.1 + 1) + (v.1 + 1)] b :=
                (Function.iterate_add_apply cyclicShift _ _ b).symm
            _ = cyclicShift^[n] b := by rw[hsum]
            _ = b := iterate_cyclicShift_self (by omega) b
        rwa [hcyc_eq] at hrem
      exact (h1.trans hadj_a' h2).trans hadj_b' h3
    · cases hrn1
      have hex_km2 (z : KTuple k n) (hdz : digitSum z = (k - 1) * n - 1) :
          ∃ u : Fin n, (coord z u).val = k - 2 ∧
            ∀ i : Fin n, i ≠ u → (coord z i).val = k - 1 := by
        have hlt_all : ∃ u : Fin n, (coord z u).val < k - 1 := by
          by_contra hall; push Not at hall
          have hge : n * (k - 1) ≤ digitSum z := by
            calc n * (k - 1) = ∑ _i : Fin n, (k - 1) := by simp
              _ ≤ ∑ i : Fin n, (coord z i).val := Finset.sum_le_sum fun i _ ↦ hall i
          have hpos : 1 ≤ (k - 1) * n := by
            have : 2 ≤ k - 1 := by omega
            nlinarith
          omega
        obtain ⟨u, hu⟩ := hlt_all
        rw[digitSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hdz
        have her_le : ∑ i ∈ Finset.univ.erase u, (coord z i).val ≤ (n - 1) * (k - 1) := by
          calc ∑ i ∈ Finset.univ.erase u, (coord z i).val
              ≤ ∑ _i ∈ Finset.univ.erase u, (k - 1) := Finset.sum_le_sum fun i _ ↦ by
                have := ZMod.val_lt (coord z i); omega
            _ = (Finset.univ.erase u).card * (k - 1) := by simp
            _ = (n - 1) * (k - 1) := by simp
        have hmul_eq : n * (k - 1) = (n - 1) * (k - 1) + (k - 1) := by
          cases n with | zero => omega | succ m => simp[Nat.succ_mul]
        have hu_val : (coord z u).val = k - 2 := by omega
        have her_eq : ∑ i ∈ Finset.univ.erase u, (coord z i).val = (n - 1) * (k - 1) := by omega
        refine ⟨u, hu_val, fun i hi ↦ ?_⟩
        have hle_i : ∀ j ∈ Finset.univ.erase u, (coord z j).val ≤ k - 1 := fun j _ ↦ by
          have := ZMod.val_lt (coord z j); omega
        have hsum_eq : ∑ j ∈ Finset.univ.erase u, (coord z j).val =
            ∑ _j ∈ Finset.univ.erase u, (k - 1) := by
          rw[her_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact (Finset.sum_eq_sum_iff_of_le hle_i).mp hsum_eq i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
      obtain ⟨u, hu_val, hu_other⟩ := hex_km2 a hda
      obtain ⟨v, hv_val, hv_other⟩ := hex_km2 b hdb
      have hiter : ∀ (m : ℕ) (z : KTuple k n),
          digitSumQ (cyclicShift^[m] z) = digitSumQ z := by
        intro m z
        induction m with
        | zero => rfl
        | succ m ih =>
          rw[Function.iterate_succ_apply', digitSumQ_cyclicShift (by omega), ih]
      let a' := cyclicShift^[u.1] a
      let b' := cyclicShift^[v.1 + 1] b
      have hda' : digitSum a' = (k - 1) * n - 1 := by
        have h := hiter u.1 a; simpa[a', digitSumQ_def, hda] using h
      have hdb' : digitSum b' = (k - 1) * n - 1 := by
        have h := hiter (v.1 + 1) b; simpa[b', digitSumQ_def, hdb] using h
      have hadj_a' : S.Adj (tupleSrc hn a') (tupleDst hn a') :=
        (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn ((k - 1) * n - 1) ((k - 1) * n - 1) a').mpr
          (by omega)
      have hadj_b' : S.Adj (tupleSrc hn b') (tupleDst hn b') :=
        (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn ((k - 1) * n - 1) ((k - 1) * n - 1) b').mpr
          (by omega)
      have hdst_src : tupleDst hn a' = tupleSrc hn b' := by
        ext i
        rw[coord_tupleDst, coord_tupleSrc]
        have hca : coord a' ⟨i.1 + 1, by have := i.2; omega⟩ =
            coord a ⟨(i.1 + 1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ :=
          coord_iterate_cyclicShift (by omega) u.1 a ⟨i.1 + 1, by have := i.2; omega⟩
        have hcb : coord b' ⟨i.1, by have := i.2; omega⟩ =
            coord b ⟨(i.1 + (v.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ :=
          coord_iterate_cyclicShift (by omega) (v.1 + 1) b ⟨i.1, by have := i.2; omega⟩
        rw[hca, hcb]
        have ha0 : (⟨(i.1 + 1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ u := by
          intro h; have hv' := congrArg Fin.val h; dsimp at hv'
          have hlt : i.1 + 1 < n := by have := i.2; omega
          have hmod : (u.1 + (i.1 + 1)) % n = u.1 := by
            have : u.1 + (i.1 + 1) = i.1 + 1 + u.1 := by omega
            rw[this, hv']
          have hsub := congrArg (fun x ↦ (x + (n - u.1)) % n) hmod
          have h1 : (u.1 + (i.1 + 1) + (n - u.1)) % n = (i.1 + 1) % n := by
            have : u.1 + (i.1 + 1) + (n - u.1) = (i.1 + 1) + n := by omega
            rw[this, Nat.add_mod_right]
          have h2 : (u.1 + (n - u.1)) % n = 0 := by
            have : u.1 + (n - u.1) = n := by omega
            rw[this, Nat.mod_self]
          rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt hlt] at hsub; omega
        have hb0 : (⟨(i.1 + (v.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ v := by
          intro h; have hv' := congrArg Fin.val h; dsimp at hv'
          have hlt : i.1 + 1 < n := by have := i.2; omega
          have hmod : (v.1 + (i.1 + 1)) % n = v.1 := by
            have : v.1 + (i.1 + 1) = i.1 + (v.1 + 1) := by omega
            rw[this, hv']
          have hsub := congrArg (fun x ↦ (x + (n - v.1)) % n) hmod
          have h1 : (v.1 + (i.1 + 1) + (n - v.1)) % n = (i.1 + 1) % n := by
            have : v.1 + (i.1 + 1) + (n - v.1) = (i.1 + 1) + n := by omega
            rw[this, Nat.add_mod_right]
          have h2 : (v.1 + (n - v.1)) % n = 0 := by
            have : v.1 + (n - v.1) = n := by omega
            rw[this, Nat.mod_self]
          rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt hlt] at hsub; omega
        apply ZMod.val_injective k
        rw[hu_other _ ha0, hv_other _ hb0]
      have h1 : EdgeReachable S hn a a' :=
        edgeReachable_iterate_cyclicShift hn digitSumQ (digitSumQ_cyclicShift (by omega))
          (((k - 1) * n - 1 : ℕ) : ℚ) (((k - 1) * n - 1 : ℕ) : ℚ) ha_lo ha_hi u.1
      have h2 : EdgeReachable S hn a' b' := .of_tupleDst_eq_tupleSrc hdst_src
      have h3 : EdgeReachable S hn b' b := by
        have hrem := edgeReachable_iterate_cyclicShift (a := b') hn digitSumQ
          (digitSumQ_cyclicShift (by omega))
          (((k - 1) * n - 1 : ℕ) : ℚ) (((k - 1) * n - 1 : ℕ) : ℚ)
          (by simp[digitSumQ_def, hdb']) (by simp[digitSumQ_def, hdb']) (n - (v.1 + 1))
        have hcyc_eq : cyclicShift^[n - (v.1 + 1)] b' = b := by
          have hsum : n - (v.1 + 1) + (v.1 + 1) = n := by omega
          calc cyclicShift^[n - (v.1 + 1)] (cyclicShift^[v.1 + 1] b)
              = cyclicShift^[n - (v.1 + 1) + (v.1 + 1)] b :=
                (Function.iterate_add_apply cyclicShift _ _ b).symm
            _ = cyclicShift^[n] b := by rw[hsum]
            _ = b := iterate_cyclicShift_self (by omega) b
        rwa [hcyc_eq] at hrem
      exact (h1.trans hadj_a' h2).trans hadj_b' h3
    · cases hrn
      have hab : a = b := by
        ext i
        apply ZMod.val_injective k
        rw[(digitSum_eq_mul_sub_one_iff a).mp (by omega) i,
          (digitSum_eq_mul_sub_one_iff b).mp (by omega) i]
      subst hab
      exact .refl _ _ a

/-- Theorem 4.5: complete characterization of
Eulerian constant-digit-sum and consecutive-digit-sum subdigraphs $S_k^{r,s}(n-1)$. -/
theorem theorem_S_characteristic {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (∀ r : ℕ,
      IsEulerianSubgraph (digitSumSubgraph (k := k) hn r r) ↔
        r = 0 ∨ r = 1 ∨ r = (k - 1) * n - 1 ∨ r = (k - 1) * n) ∧
    (∀ r < (k - 1) * n, IsEulerianSubgraph (digitSumSubgraph (k := k) hn r (r + 1))) := by
  have hcomm : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
  refine ⟨fun r ↦ ?_, fun _ hr ↦ theorem_S_characteristic_ii (by omega) hn (by omega)⟩
  by_cases hr : r ≤ (k - 1) * n
  · exact theorem_S_characteristic_i hk hn hr
  · have hpos : 4 ≤ (k - 1) * n := by
      have hk2 : 2 ≤ k - 1 := by omega
      exact le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul hk2 hn)
    refine ⟨?_, fun h ↦ by omega⟩
    rintro ⟨⟨v, u, huv | huv⟩, _, _⟩
    · have hw : r ≤ digitSum (edgeTuple hn v u) := by
        simpa [digitSumQ_def] using huv.2.1
      exact absurd (le_trans hw (hcomm ▸ digitSum_le _)) hr
    · have hw : r ≤ digitSum (edgeTuple hn u v) := by
        simpa [digitSumQ_def] using huv.2.1
      exact absurd (le_trans hw (hcomm ▸ digitSum_le _)) hr

/-- Corollary 4.6: for $n \ge 2$, $k > 2$ (and in fact any
$k \ge 2$), and $0 \le r < s \le (k - 1) n$, the digit-sum subdigraph $S_k^{r,s}(n-1)$ is
Eulerian. -/
theorem corollary_S_characteristic {k n r s : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hrs : r < s) (hsn : s ≤ (k - 1) * n) :
    IsEulerianSubgraph (digitSumSubgraph (k := k) hn r s) := by
  rw [isEulerianSubgraph_iff]
  classical
  let S := digitSumSubgraph (k := k) hn r s
  have hcomm : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
  refine ⟨digitSumSubgraph_nonempty hk hn (by omega) (by omega),
    lemma_S_balanced (k := k) hn r s, ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn digitSumQ
    (digitSumQ_cyclicShift (by omega)) (r : ℚ) (s : ℚ)
  have hstep : ∀ (t : ℕ) (htr : r ≤ t) (hts : t < s),
      EdgeReachable S hn (canonicalDigitSum k n t) (canonicalDigitSum k n (t + 1)) := by
    intro t htr hts
    have hwt := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : t ≤ n * (k - 1))
    have hwt1 := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : t + 1 ≤ n * (k - 1))
    have hq_lt : t / (k - 1) < n := by
      by_contra hge
      have := Nat.mul_le_mul_right (k - 1) (show n ≤ t / (k - 1) by omega)
      have := Nat.div_mul_le_self t (k - 1)
      nlinarith
    refine digitSum_differ_one (a := canonicalDigitSum k n t) (b := canonicalDigitSum k n (t + 1))
      hn r s (by omega) (by omega) ⟨t / (k - 1), hq_lt⟩ fun i hi ↦ ?_
    have hne : i.1 ≠ t / (k - 1) := fun h ↦ hi (Fin.ext h)
    have hdiv0 := Nat.div_add_mod t (k - 1)
    have hdiv1 := Nat.div_add_mod (t + 1) (k - 1)
    rw[Nat.mul_comm (k - 1)] at hdiv0 hdiv1
    have hm0 := Nat.mod_lt t (by omega : 0 < k - 1)
    have hm1 := Nat.mod_lt (t + 1) (by omega : 0 < k - 1)
    by_cases hwrap : (t + 1) % (k - 1) = 0
    · have hq1 : (t + 1) / (k - 1) = t / (k - 1) + 1 := by
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have := Nat.mul_le_mul_right (k - 1) (show (t + 1) / (k - 1) ≤ t / (k - 1) by omega)
          omega
        · have h1 :=
            Nat.mul_le_mul_right (k - 1) (show t / (k - 1) + 2 ≤ (t + 1) / (k - 1) by omega)
          have h2 :
              (t / (k - 1)) * (k - 1) + 2 * (k - 1) ≤ ((t + 1) / (k - 1)) * (k - 1) := by
            linarith
          omega
      simp only[canonicalDigitSum_def, coord_tupleOfFn, hq1, hwrap, Nat.cast_zero]
      by_cases hilt : i.1 < t / (k - 1)
      · have hilt1 : i.1 < t / (k - 1) + 1 := by omega
        simp[hilt, hilt1]
      · have hilt' : ¬ i.1 < t / (k - 1) + 1 := by omega
        simp[hilt, hilt', hne]
    · have hdiv_eq : (t + 1) / (k - 1) = t / (k - 1) := by
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have hm := Nat.mul_le_mul_right (k - 1)
            (show (t + 1) / (k - 1) + 1 ≤ t / (k - 1) by omega)
          have hm' : ((t + 1) / (k - 1)) * (k - 1) + (k - 1) ≤ (t / (k - 1)) * (k - 1) := by
            linarith
          omega
        · have hm := Nat.mul_le_mul_right (k - 1)
            (show t / (k - 1) + 1 ≤ (t + 1) / (k - 1) by omega)
          have hm' : (t / (k - 1)) * (k - 1) + (k - 1) ≤ ((t + 1) / (k - 1)) * (k - 1) := by
            linarith
          omega
      simp only[canonicalDigitSum_def, coord_tupleOfFn, hdiv_eq, hne, ↓reduceIte]
  have hchain : ∀ (u v : ℕ) (hru : r ≤ u) (huv : u ≤ v) (hvs : v ≤ s),
      EdgeReachable S hn (canonicalDigitSum k n u) (canonicalDigitSum k n v) := by
    intro u v hru huv hvs
    induction v with
    | zero =>
      have hu0 : u = 0 := by omega
      subst hu0; exact .refl S hn _
    | succ v ih =>
      by_cases huv_eq : u = v + 1
      · subst huv_eq; exact .refl S hn _
      · have hcanv_adj : S.Adj (tupleSrc hn (canonicalDigitSum k n v))
            (tupleDst hn (canonicalDigitSum k n v)) := by
          rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
          have hwv := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : v ≤ n * (k - 1))
          omega
        exact (ih (by omega) (by omega)).trans hcanv_adj (hstep v (by omega) (by omega))
  have hstep_down : ∀ (t : ℕ) (htr : r ≤ t) (hts : t < s),
      EdgeReachable S hn (canonicalDigitSum k n (t + 1)) (canonicalDigitSum k n t) := by
    intro t htr hts
    have hwt := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : t ≤ n * (k - 1))
    have hwt1 := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : t + 1 ≤ n * (k - 1))
    have hq_lt : t / (k - 1) < n := by
      by_contra hge
      have := Nat.mul_le_mul_right (k - 1) (show n ≤ t / (k - 1) by omega)
      have := Nat.div_mul_le_self t (k - 1)
      nlinarith
    refine digitSum_differ_one (a := canonicalDigitSum k n (t + 1)) (b := canonicalDigitSum k n t)
      hn r s (by omega) (by omega) ⟨t / (k - 1), hq_lt⟩ fun i hi ↦ ?_
    have hne : i.1 ≠ t / (k - 1) := fun h ↦ hi (Fin.ext h)
    have hdiv0 := Nat.div_add_mod t (k - 1)
    have hdiv1 := Nat.div_add_mod (t + 1) (k - 1)
    rw[Nat.mul_comm (k - 1)] at hdiv0 hdiv1
    have hm0 := Nat.mod_lt t (by omega : 0 < k - 1)
    have hm1 := Nat.mod_lt (t + 1) (by omega : 0 < k - 1)
    by_cases hwrap : (t + 1) % (k - 1) = 0
    · have hq1 : (t + 1) / (k - 1) = t / (k - 1) + 1 := by
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have := Nat.mul_le_mul_right (k - 1) (show (t + 1) / (k - 1) ≤ t / (k - 1) by omega)
          omega
        · have h1 :=
            Nat.mul_le_mul_right (k - 1) (show t / (k - 1) + 2 ≤ (t + 1) / (k - 1) by omega)
          have h2 :
              (t / (k - 1)) * (k - 1) + 2 * (k - 1) ≤ ((t + 1) / (k - 1)) * (k - 1) := by
            linarith
          omega
      simp only[canonicalDigitSum_def, coord_tupleOfFn, hq1, hwrap, Nat.cast_zero]
      by_cases hilt : i.1 < t / (k - 1)
      · have hilt1 : i.1 < t / (k - 1) + 1 := by omega
        simp[hilt, hilt1]
      · have hilt' : ¬ i.1 < t / (k - 1) + 1 := by omega
        simp[hilt, hilt', hne]
    · have hdiv_eq : (t + 1) / (k - 1) = t / (k - 1) := by
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have hm := Nat.mul_le_mul_right (k - 1)
            (show (t + 1) / (k - 1) + 1 ≤ t / (k - 1) by omega)
          have hm' : ((t + 1) / (k - 1)) * (k - 1) + (k - 1) ≤ (t / (k - 1)) * (k - 1) := by
            linarith
          omega
        · have hm := Nat.mul_le_mul_right (k - 1)
            (show t / (k - 1) + 1 ≤ (t + 1) / (k - 1) by omega)
          have hm' : (t / (k - 1)) * (k - 1) + (k - 1) ≤ ((t + 1) / (k - 1)) * (k - 1) := by
            linarith
          omega
      simp only[canonicalDigitSum_def, coord_tupleOfFn, hdiv_eq, hne, ↓reduceIte]
  have hchain_down : ∀ (u v : ℕ) (hrv : r ≤ v) (hvu : v ≤ u) (hus : u ≤ s),
      EdgeReachable S hn (canonicalDigitSum k n u) (canonicalDigitSum k n v) := by
    intro u v hrv hvu hus
    induction u with
    | zero =>
      have hv0 : v = 0 := by omega
      subst hv0; exact .refl S hn _
    | succ u ih =>
      by_cases hvu_eq : v = u + 1
      · subst hvu_eq; exact .refl S hn _
      · have hcanu_adj : S.Adj (tupleSrc hn (canonicalDigitSum k n u))
            (tupleDst hn (canonicalDigitSum k n u)) := by
          rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
          have hwu := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : u ≤ n * (k - 1))
          omega
        exact (hstep_down u (by omega) (by omega)).trans hcanu_adj (ih (by omega) (by omega))
  have hboth_can : ∀ (a : KTuple k n), r ≤ digitSum a → digitSum a ≤ s →
      EdgeReachable S hn a (canonicalDigitSum k n (digitSum a)) ∧
        EdgeReachable S hn (canonicalDigitSum k n (digitSum a)) a := by
    intro a ha_lo ha_hi
    let w := digitSum a
    have hw_def : w = digitSum a := rfl
    have hhw : w < s ∨ w = s := by omega
    rcases hhw with hw_lt | hw_eq
    · obtain ⟨_, _, hsc_w⟩ := theorem_S_characteristic_ii hk hn (by omega : w < n * (k - 1))
      have ha_adj_w : (digitSumSubgraph hn w (w + 1)).Adj (tupleSrc hn a) (tupleDst hn a) :=
        (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn w (w + 1) a).mpr (by omega)
      have hcan_adj_w : (digitSumSubgraph hn w (w + 1)).Adj
          (tupleSrc hn (canonicalDigitSum k n w)) (tupleDst hn (canonicalDigitSum k n w)) := by
        rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
        have hw' := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : w ≤ n * (k - 1))
        omega
      have hsub_le : digitSumSubgraph (k := k) hn w (w + 1) ≤ S := by
        refine ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
        · obtain ⟨z, huz | hzu⟩ := hv
          · exact ⟨z, .inl ⟨huz.1, by
              have h1 : w ≤ digitSum (edgeTuple hn v z) := by
                simp only[digitSumQ_def] at huz; exact_mod_cast huz.2.1
              have h2 : digitSum (edgeTuple hn v z) ≤ w + 1 := by
                simp only[digitSumQ_def] at huz; exact_mod_cast huz.2.2
              simp only[digitSumQ_def, Nat.cast_le]
              exact ⟨by omega, by omega⟩⟩⟩
          · exact ⟨z, .inr ⟨hzu.1, by
              have h1 : w ≤ digitSum (edgeTuple hn z v) := by
                simp only[digitSumQ_def] at hzu; exact_mod_cast hzu.2.1
              have h2 : digitSum (edgeTuple hn z v) ≤ w + 1 := by
                simp only[digitSumQ_def] at hzu; exact_mod_cast hzu.2.2
              simp only[digitSumQ_def, Nat.cast_le]
              exact ⟨by omega, by omega⟩⟩⟩
        · refine ⟨huv.1, ?_⟩
          have h1 : w ≤ digitSum (edgeTuple hn u v) := by
            have h1' : (w : ℚ) ≤ (digitSum (edgeTuple hn u v) : ℚ) := huv.2.1
            exact_mod_cast h1'
          have h2 : digitSum (edgeTuple hn u v) ≤ w + 1 := by
            have h2' : (digitSum (edgeTuple hn u v) : ℚ) ≤ ((w + 1 : ℕ) : ℚ) := huv.2.2
            exact_mod_cast h2'
          simp only[digitSumQ_def, Nat.cast_le]
          exact ⟨by omega, by omega⟩
      have hlift_rt : ∀ {u v : KTuple k (n - 1)}
          (hu : u ∈ (digitSumSubgraph (k := k) hn w (w + 1)).verts)
          (hv : v ∈ (digitSumSubgraph (k := k) hn w (w + 1)).verts),
          Relation.ReflTransGen (digitSumSubgraph (k := k) hn w (w + 1)).coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
          Relation.ReflTransGen (digitSumSubgraph (k := k) hn w (w + 1)).Adj u v := by
        intro u v hu hv hrt
        generalize hx : (⟨u, hu⟩ : (digitSumSubgraph (k := k) hn w (w + 1)).verts) = x at hrt
        generalize hy : (⟨v, hv⟩ : (digitSumSubgraph (k := k) hn w (w + 1)).verts) = y at hrt
        induction hrt generalizing v with
        | refl =>
          have hxy := congrArg Subtype.val (hx.trans hy.symm)
          dsimp at hxy
          rw[hxy]
        | @tail p q _ hpq_adj ih =>
          have hvq := congrArg Subtype.val hy
          dsimp at hvq
          subst hvq
          exact (ih p.2 rfl).tail hpq_adj
      have hrt1 := hlift_rt _ _
        (hsc_w ⟨tupleDst hn a, (digitSumSubgraph (k := k) hn w (w + 1)).tail_vert ha_adj_w⟩
          ⟨tupleSrc hn (canonicalDigitSum k n w),
            (digitSumSubgraph (k := k) hn w (w + 1)).head_vert hcan_adj_w⟩)
      have hrt2 := hlift_rt _ _
        (hsc_w ⟨tupleDst hn (canonicalDigitSum k n w),
            (digitSumSubgraph (k := k) hn w (w + 1)).tail_vert hcan_adj_w⟩
          ⟨tupleSrc hn a, (digitSumSubgraph (k := k) hn w (w + 1)).head_vert ha_adj_w⟩)
      exact ⟨EdgeReachable.mono hsub_le (.inr hrt1), EdgeReachable.mono hsub_le (.inr hrt2)⟩
    · have hw_pos : 1 ≤ w := by omega
      obtain ⟨_, _, hsc_w⟩ := theorem_S_characteristic_ii hk hn (by omega : w - 1 < n * (k - 1))
      have ha_adj_w : (digitSumSubgraph hn (w - 1) w).Adj (tupleSrc hn a) (tupleDst hn a) := by
        have hsub_eq : digitSumSubgraph (k := k) hn (w - 1) ((w - 1) + 1) =
            digitSumSubgraph (k := k) hn (w - 1) w := by
          congr 1; omega
        rw[← hsub_eq, digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
        omega
      have hcan_adj_w : (digitSumSubgraph hn (w - 1) w).Adj
          (tupleSrc hn (canonicalDigitSum k n w)) (tupleDst hn (canonicalDigitSum k n w)) := by
        rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
        have hw' := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : w ≤ n * (k - 1))
        omega
      have hsub_le : digitSumSubgraph (k := k) hn (w - 1) ((w - 1) + 1) ≤ S := by
        refine ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
        · obtain ⟨z, huz | hzu⟩ := hv
          · exact ⟨z, .inl ⟨huz.1, by
              have h1 : w - 1 ≤ digitSum (edgeTuple hn v z) := by
                simp only[digitSumQ_def] at huz; exact_mod_cast huz.2.1
              have h2 : digitSum (edgeTuple hn v z) ≤ (w - 1) + 1 := by
                simp only[digitSumQ_def] at huz; exact_mod_cast huz.2.2
              simp only[digitSumQ_def, Nat.cast_le]
              exact ⟨by omega, by omega⟩⟩⟩
          · exact ⟨z, .inr ⟨hzu.1, by
              have h1 : w - 1 ≤ digitSum (edgeTuple hn z v) := by
                simp only[digitSumQ_def] at hzu; exact_mod_cast hzu.2.1
              have h2 : digitSum (edgeTuple hn z v) ≤ (w - 1) + 1 := by
                simp only[digitSumQ_def] at hzu; exact_mod_cast hzu.2.2
              simp only[digitSumQ_def, Nat.cast_le]
              exact ⟨by omega, by omega⟩⟩⟩
        · refine ⟨huv.1, ?_⟩
          have h1 : w - 1 ≤ digitSum (edgeTuple hn u v) := by
            have h1' : ((w - 1 : ℕ) : ℚ) ≤ (digitSum (edgeTuple hn u v) : ℚ) := huv.2.1
            exact_mod_cast h1'
          have h2 : digitSum (edgeTuple hn u v) ≤ (w - 1) + 1 := by
            have h2' : (digitSum (edgeTuple hn u v) : ℚ) ≤ (((w - 1) + 1 : ℕ) : ℚ) := huv.2.2
            exact_mod_cast h2'
          simp only[digitSumQ_def, Nat.cast_le]
          exact ⟨by omega, by omega⟩
      have hsub_eq : digitSumSubgraph (k := k) hn (w - 1) ((w - 1) + 1) =
          digitSumSubgraph (k := k) hn (w - 1) w := by
        congr 1; omega
      have hsub_le' : digitSumSubgraph (k := k) hn (w - 1) w ≤ S := hsub_eq ▸ hsub_le
      have hlift_rt : ∀ {u v : KTuple k (n - 1)}
          (hu : u ∈ (digitSumSubgraph (k := k) hn (w - 1) w).verts)
          (hv : v ∈ (digitSumSubgraph (k := k) hn (w - 1) w).verts),
          Relation.ReflTransGen (digitSumSubgraph (k := k) hn (w - 1) w).coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
          Relation.ReflTransGen (digitSumSubgraph (k := k) hn (w - 1) w).Adj u v := by
        intro u v hu hv hrt
        generalize hx : (⟨u, hu⟩ : (digitSumSubgraph (k := k) hn (w - 1) w).verts) = x at hrt
        generalize hy : (⟨v, hv⟩ : (digitSumSubgraph (k := k) hn (w - 1) w).verts) = y at hrt
        induction hrt generalizing v with
        | refl =>
          have hxy := congrArg Subtype.val (hx.trans hy.symm)
          dsimp at hxy
          rw[hxy]
        | @tail p q _ hpq_adj ih =>
          have hvq := congrArg Subtype.val hy
          dsimp at hvq
          subst hvq
          exact (ih p.2 rfl).tail hpq_adj
      have hsc_w' : (digitSumSubgraph (k := k) hn (w - 1) w).coe.IsStronglyConnected :=
        hsub_eq ▸ hsc_w
      have hrt1 := hlift_rt _ _
        (hsc_w' ⟨tupleDst hn a, (digitSumSubgraph (k := k) hn (w - 1) w).tail_vert ha_adj_w⟩
          ⟨tupleSrc hn (canonicalDigitSum k n w),
            (digitSumSubgraph (k := k) hn (w - 1) w).head_vert hcan_adj_w⟩)
      have hrt2 := hlift_rt _ _
        (hsc_w' ⟨tupleDst hn (canonicalDigitSum k n w),
            (digitSumSubgraph (k := k) hn (w - 1) w).tail_vert hcan_adj_w⟩
          ⟨tupleSrc hn a, (digitSumSubgraph (k := k) hn (w - 1) w).head_vert ha_adj_w⟩)
      exact ⟨EdgeReachable.mono hsub_le' (.inr hrt1), EdgeReachable.mono hsub_le' (.inr hrt2)⟩
  intro a b ha_lo ha_hi hb_lo hb_hi
  have ha_lo' : r ≤ digitSum a := by simpa[digitSumQ_def] using ha_lo
  have ha_hi' : digitSum a ≤ s := by simpa[digitSumQ_def] using ha_hi
  have hb_lo' : r ≤ digitSum b := by simpa[digitSumQ_def] using hb_lo
  have hb_hi' : digitSum b ≤ s := by simpa[digitSumQ_def] using hb_hi
  obtain ⟨ha_to, _⟩ := hboth_can a ha_lo' ha_hi'
  obtain ⟨_, hb_from⟩ := hboth_can b hb_lo' hb_hi'
  have hcan_a_adj : S.Adj (tupleSrc hn (canonicalDigitSum k n (digitSum a)))
      (tupleDst hn (canonicalDigitSum k n (digitSum a))) := by
    rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := digitSum_canonicalDigitSum (k := k) (n := n) hk
      (by have := digitSum_le a; omega)
    omega
  have hcan_b_adj : S.Adj (tupleSrc hn (canonicalDigitSum k n (digitSum b)))
      (tupleDst hn (canonicalDigitSum k n (digitSum b))) := by
    rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := digitSum_canonicalDigitSum (k := k) (n := n) hk
      (by have := digitSum_le b; omega)
    omega
  have hmid : EdgeReachable S hn (canonicalDigitSum k n (digitSum a))
      (canonicalDigitSum k n (digitSum b)) := by
    by_cases hle : digitSum a ≤ digitSum b
    · exact hchain (digitSum a) (digitSum b) ha_lo' hle hb_hi'
    · exact hchain_down (digitSum a) (digitSum b) hb_lo' (by omega) ha_hi'
  exact (ha_to.trans hcan_a_adj hmid).trans hcan_b_adj hb_from

/-- Result 4.1 (`\label{result:old_S_lemma}`, Gabric--Sawada--Williams--Wong 2020): for
$k \ge 2$, $n \ge 2$, and every $s$ with $0 \le s \le n(k - 1)$, both $S_k^{0,s}(n-1)$ and
$S_k^{s,n(k-1)}(n-1)$ are Eulerian. -/
theorem lemma_old_S_lemma {k n s : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hs : s ≤ n * (k - 1)) :
    IsEulerianSubgraph (digitSumSubgraph (k := k) hn 0 s) ∧
      IsEulerianSubgraph (digitSumSubgraph (k := k) hn s (n * (k - 1))) := by
  constructor
  · by_cases hs0 : s = 0
    · subst hs0
      rw [isEulerianSubgraph_iff]
      classical
      refine ⟨digitSumSubgraph_nonempty hk hn (Nat.zero_le _) le_rfl,
        lemma_S_balanced (k := k) hn 0 0, ?_⟩
      apply isStronglyConnected_weightSubgraph_of_edgeReachable hn digitSumQ
        (digitSumQ_cyclicShift (by omega)) ((0 : ℕ) : ℚ) ((0 : ℕ) : ℚ)
      intro a b ha_lo ha_hi hb_lo hb_hi
      rw [digitSumQ_def] at ha_lo ha_hi hb_lo hb_hi
      have hda : digitSum a = 0 := Nat.cast_injective (le_antisymm ha_hi ha_lo)
      have hdb : digitSum b = 0 := Nat.cast_injective (le_antisymm hb_hi hb_lo)
      have hab : a = b := by
        ext i
        rw [(digitSum_eq_zero_iff a).mp hda i, (digitSum_eq_zero_iff b).mp hdb i]
      subst hab
      exact .refl _ _ a
    · exact corollary_S_characteristic hk hn (by omega) (by rw [Nat.mul_comm]; exact hs)
  · by_cases hstop : s = n * (k - 1)
    · subst hstop
      rw [isEulerianSubgraph_iff]
      classical
      refine ⟨digitSumSubgraph_nonempty hk hn le_rfl le_rfl,
        lemma_S_balanced (k := k) hn (n * (k - 1)) (n * (k - 1)), ?_⟩
      apply isStronglyConnected_weightSubgraph_of_edgeReachable hn digitSumQ
        (digitSumQ_cyclicShift (by omega)) ((n * (k - 1) : ℕ) : ℚ) ((n * (k - 1) : ℕ) : ℚ)
      intro a b ha_lo ha_hi hb_lo hb_hi
      rw [digitSumQ_def] at ha_lo ha_hi hb_lo hb_hi
      have hda : digitSum a = n * (k - 1) := Nat.cast_injective (le_antisymm ha_hi ha_lo)
      have hdb : digitSum b = n * (k - 1) := Nat.cast_injective (le_antisymm hb_hi hb_lo)
      have hab : a = b := by
        ext i
        apply ZMod.val_injective k
        rw [(digitSum_eq_mul_sub_one_iff a).mp hda i, (digitSum_eq_mul_sub_one_iff b).mp hdb i]
      subst hab
      exact .refl _ _ a
    · exact corollary_S_characteristic hk hn (by omega) (Nat.le_of_eq (Nat.mul_comm n (k - 1)))

/-- Application of Corollary 4.6: for $n \ge 2$, $k \ge 2$, and $0 \le r < s \le (k - 1) n$,
there exists a periodic cut-down de Bruijn sequence whose $n$-tuples are precisely those
$k$-ary $n$-tuples with digit sum in $[r, s]$. -/
theorem exists_digitSum_cutDownDeBruijnSeq {k n r s : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hrs : r < s) (hsn : s ≤ (k - 1) * n) :
    ∃ (m : ℕ) (seq : ℕ → ZMod k),
      1 ≤ m ∧ IsCutDownDeBruijnSeq k n m seq ∧
      ∀ a : KTuple k n,
        (∃ i < m, windowTuple n seq i = a) ↔ r ≤ digitSum a ∧ digitSum a ≤ s := by
  have hcomm : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
  obtain ⟨m, seq, hm, hseq, hmem⟩ := exists_cutDownDeBruijnSeq_of_isEulerian hn
    (digitSumSubgraph hn r s) rfl (corollary_S_characteristic hk hn hrs hsn)
    ⟨canonicalDigitSum k n r, (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r s _).mpr (by
      have hw := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : r ≤ n * (k - 1))
      omega)⟩
  refine ⟨m, seq, hm, hseq, fun a ↦ ?_⟩
  rw[hmem a, digitSumSubgraph_adj_tupleSrc_tupleDst_iff]

end DigitSumCharacterisation

end Papers.arxiv_2607_22350
