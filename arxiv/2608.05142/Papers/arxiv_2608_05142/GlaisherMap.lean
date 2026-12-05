module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Mogielnicki, Ken Ono, Niels Voss,
   Jujian Zhang, "A bijective proof of a partition theorem of Berkovich and Uncu",
   arXiv:2608.05142, https://arxiv.org/abs/2608.05142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_05142/README.md.
-/

public import Papers.arxiv_2608_05142.Defs
public import PaperLib.Combinatorics.Enumerative.GlaisherBijection

/-!
# Glaisher's Bijection $G : \mathcal{O}(n) \simeq \mathcal{D}(n)$ and Odd-Part Transfer

This module specializes `Nat.Partition.glaisherOddDistinctEquiv` from
`PaperLib.Combinatorics.Enumerative.GlaisherBijection` to Map 4 of the Berkovich--Uncu
bijection, proving the binary-expansion multiplicity formulas, the odd-part characterization
(`lem:G`), residue-modulo-4 transfer for $r_1$ and $r_3$, and the worked example $G(5, 5, 3, 1, 1,
1) = (10, 3, 2, 1)$.

## Main declarations

- `Papers.arxiv_2608_05142.glaisherMapEquiv`,
  `Papers.arxiv_2608_05142.card_odds_eq_card_distincts`: Glaisher's bijection
  `{μ : n.Partition // μ ∈ Nat.Partition.odds n} ≃`
  `{σ : n.Partition // σ ∈ Nat.Partition.distincts n}` and the induced cardinality equality.
- `Papers.arxiv_2608_05142.glaisherMapEquiv_parts`,
  `Papers.arxiv_2608_05142.glaisherMapEquiv_symm_parts`: multiset characterizations of $G$
  and $G^{-1}$.
- `Papers.arxiv_2608_05142.count_glaisherMap`,
  `Papers.arxiv_2608_05142.count_glaisherMap_of_odd`,
  `Papers.arxiv_2608_05142.count_glaisherMap_pow_mul_of_odd`: binary-digit multiplicity formulas
  under $G$.
- `Papers.arxiv_2608_05142.mem_glaisherMap_iff_odd_count`,
  `Papers.arxiv_2608_05142.odd_mem_glaisherMap_implies_odd_count`,
  `Papers.arxiv_2608_05142.r1_glaisherMap`, `Papers.arxiv_2608_05142.r3_glaisherMap`:
  characterization of odd parts in $G(\mu)$ and residue-modulo-4 transfer.
- `Papers.arxiv_2608_05142.glaisherMap_example`: verification of $G(5, 5, 3, 1, 1, 1) =
  (10, 3, 2, 1)$.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`), Section 2.5:

- `\label{def:G}`: `glaisherMapEquiv`, `glaisherMapEquiv_parts`, `glaisherMapEquiv_symm_parts`,
  `count_glaisherMap`, `count_glaisherMap_pow_mul_of_odd`, `count_glaisherMap_symm_of_odd`,
  `card_odds_eq_card_distincts`.
- `\label{ex:G}`: `glaisherMap_example`.
- `\label{lem:G}`: `mem_glaisherMap_iff_odd_count`, `odd_mem_glaisherMap_implies_odd_count`,
  `resCount_glaisherMap`, `r1_glaisherMap`, `r3_glaisherMap`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Glaisher's Bijection `G : O(n) ≃ D(n)` (`def:G`) -/

private theorem parts_pos_and_not_two_dvd_of_odds {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) :
    ∀ r ∈ μ.1.parts, 0 < r ∧ ¬ 2 ∣ r := by
  intro r hr
  have hμ := μ.2
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, even_iff_two_dvd] at hμ
  exact ⟨μ.1.parts_pos hr, hμ r hr⟩

/-- Glaisher's bijection `G : O(n) ≃ D(n)` between odd partitions and strict partitions of `n`. -/
def glaisherMapEquiv (n : ℕ) :
    {μ : n.Partition // μ ∈ Nat.Partition.odds n} ≃
      {σ : n.Partition // σ ∈ Nat.Partition.distincts n} :=
  Nat.Partition.glaisherOddDistinctEquiv n

/-- Unfolding equation for `glaisherMapEquiv`. -/
theorem glaisherMapEquiv_def (n : ℕ) :
    glaisherMapEquiv n = Nat.Partition.glaisherOddDistinctEquiv n := by rfl

/-- Parts of `(glaisherMapEquiv n μ).1` as base-2 Glaisher contraction. -/
@[simp]
theorem glaisherMapEquiv_parts {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) :
    (glaisherMapEquiv n μ).1.parts = Nat.Partition.glaisherContractParts 2 μ.1.parts := by
  rw [glaisherMapEquiv_def, Nat.Partition.glaisherOddDistinctEquiv_parts]

/-- Parts of `((glaisherMapEquiv n).symm σ).1` as base-2 Glaisher expansion. -/
@[simp]
theorem glaisherMapEquiv_symm_parts {n : ℕ}
    (σ : {σ : n.Partition // σ ∈ Nat.Partition.distincts n}) :
    ((glaisherMapEquiv n).symm σ).1.parts = Nat.Partition.glaisherExpandParts 2 σ.1.parts := by
  rw [glaisherMapEquiv_def]
  exact Nat.Partition.glaisherDistinctOddEquiv_parts n σ

/-- Binary-digit multiplicity formula for any positive part `x` in `(glaisherMapEquiv n μ).1`. -/
theorem count_glaisherMap {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) {x : ℕ} (hx : 0 < x) :
    (glaisherMapEquiv n μ).1.parts.count x =
      (Nat.digits 2 (μ.1.parts.count (Nat.splitBase 2 x).2)).getD (Nat.splitBase 2 x).1 0 := by
  rw [glaisherMapEquiv_parts]
  exact Nat.Partition.count_glaisherContractParts (by omega)
    (parts_pos_and_not_two_dvd_of_odds μ) hx

/-- Arithmetic binary-digit formula for the multiplicity of `x > 0` in
`(glaisherMapEquiv n μ).1`. -/
theorem count_glaisherMap_eq_div_mod {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) {x : ℕ} (hx : 0 < x) :
    (glaisherMapEquiv n μ).1.parts.count x =
      μ.1.parts.count (Nat.splitBase 2 x).2 / 2 ^ (Nat.splitBase 2 x).1 % 2 := by
  rw [count_glaisherMap μ hx, Nat.getD_digits _ _ (by omega)]

/-- For an odd integer `m`, the multiplicity of `m` in `G(μ)` equals `μ.parts.count m % 2`. -/
theorem count_glaisherMap_of_odd {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) {m : ℕ} (hm : Odd m) :
    (glaisherMapEquiv n μ).1.parts.count m = μ.1.parts.count m % 2 := by
  have hmpos : 0 < m := hm.pos
  have hndvd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hm
  have hsplit : Nat.splitBase 2 m = (0, m) :=
    Nat.splitBase_eq_of_pow_mul (by omega) hmpos (by simp) hndvd
  rw [count_glaisherMap_eq_div_mod μ hmpos, hsplit]
  simp

/-- For an odd integer `m` and `k : ℕ`, the multiplicity of `2 ^ k * m` in `G(μ)` equals the
`k`-th binary bit of `μ.parts.count m`. -/
theorem count_glaisherMap_pow_mul_of_odd {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) {k m : ℕ} (hm : Odd m) :
    (glaisherMapEquiv n μ).1.parts.count (2 ^ k * m) = μ.1.parts.count m / 2 ^ k % 2 := by
  have hpos : 0 < 2 ^ k * m := Nat.mul_pos (pow_pos (by omega) k) hm.pos
  have hndvd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hm
  have hsplit : Nat.splitBase 2 (2 ^ k * m) = (k, m) :=
    Nat.splitBase_eq_of_pow_mul (by omega) hpos rfl hndvd
  rw [count_glaisherMap_eq_div_mod μ hpos, hsplit]

/-- Multiplicity formula for an odd part `m` under the inverse Glaisher map `G⁻¹`. -/
theorem count_glaisherMap_symm_of_odd {n : ℕ}
    (σ : {σ : n.Partition // σ ∈ Nat.Partition.distincts n}) {m : ℕ} (hm : Odd m) :
    ((glaisherMapEquiv n).symm σ).1.parts.count m =
      ∑ k ∈ Finset.range (n + 1), σ.1.parts.count (2 ^ k * m) * 2 ^ k := by
  have hndvd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hm
  rw [glaisherMapEquiv_symm_parts]
  exact Nat.Partition.count_glaisherExpandParts (by omega) hm.pos hndvd σ.1.parts_sum

/-- Cardinality equality `#(Nat.Partition.odds n) = #(Nat.Partition.distincts n)` witnessed by
`glaisherMapEquiv`. -/
theorem card_odds_eq_card_distincts (n : ℕ) :
    #(Nat.Partition.odds n) = #(Nat.Partition.distincts n) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (glaisherMapEquiv n)

/-- If an odd partition `μ` already has distinct parts, then `glaisherMapEquiv` fixes `μ`. -/
theorem glaisherMapEquiv_eq_self_of_distincts {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n})
    (hdist : μ.1 ∈ Nat.Partition.distincts n) : (glaisherMapEquiv n μ).1 = μ.1 := by
  apply Nat.Partition.ext
  have hnodup : μ.1.parts.Nodup := by
    simpa [Nat.Partition.distincts] using hdist
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · rw [Nat.Partition.count_parts_zero, Nat.Partition.count_parts_zero]
  · by_cases hxodd : Odd x
    · rw [count_glaisherMap_of_odd μ hxodd]
      have hle : μ.1.parts.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup x
      omega
    · have hxeven : Even x := Nat.not_odd_iff_even.mp hxodd
      have h2dvd : 2 ∣ x := even_iff_two_dvd.mp hxeven
      have hnotmem : x ∉ μ.1.parts := fun hxmem ↦
        (parts_pos_and_not_two_dvd_of_odds μ x hxmem).2 h2dvd
      rw [Multiset.count_eq_zero.mpr hnotmem, count_glaisherMap_eq_div_mod μ hxpos]
      have hkpos : 0 < (Nat.splitBase 2 x).1 := by
        have hmul := Nat.splitBase_pow_mul (by omega : 2 ≤ 2) (x := x)
        have hndvd_r := Nat.not_dvd_splitBase_snd (by omega : 2 ≤ 2) hxpos
        rcases Nat.eq_zero_or_pos (Nat.splitBase 2 x).1 with hk0 | hkpos
        · rw [hk0, pow_zero, one_mul] at hmul
          rw [hmul] at hndvd_r
          exact absurd h2dvd hndvd_r
        · exact hkpos
      have hle : μ.1.parts.count (Nat.splitBase 2 x).2 ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup _
      have hpow : 2 ≤ 2 ^ (Nat.splitBase 2 x).1 := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (Nat.splitBase 2 x).1 := Nat.pow_le_pow_right (by omega) hkpos
      have hdiv0 : μ.1.parts.count (Nat.splitBase 2 x).2 / 2 ^ (Nat.splitBase 2 x).1 = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [hdiv0, Nat.zero_mod]

/-! ### Odd Parts and Residue Preservation (`lem:G`) -/

/-- For an odd integer `m`, `m` is a part of `G(μ)` if and only if the multiplicity of `m` in `μ`
is odd. -/
theorem mem_glaisherMap_iff_odd_count {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) {m : ℕ} (hm : Odd m) :
    m ∈ (glaisherMapEquiv n μ).1.parts ↔ Odd (μ.1.parts.count m) := by
  rw [← Multiset.count_pos, count_glaisherMap_of_odd μ hm, Nat.odd_iff]
  omega

/-- Any odd part `m` of `G(μ)` has odd multiplicity in `μ` and hence belongs to `μ.parts`. -/
theorem odd_mem_glaisherMap_implies_odd_count {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n})
    {m : ℕ} (hm : m ∈ (glaisherMapEquiv n μ).1.parts) (hodd : Odd m) :
    Odd (μ.1.parts.count m) ∧ m ∈ μ.1.parts := by
  have hodd_cnt : Odd (μ.1.parts.count m) := (mem_glaisherMap_iff_odd_count μ hodd).mp hm
  have hcntpos : 0 < μ.1.parts.count m := by
    rcases hodd_cnt with ⟨k, hk⟩
    omega
  exact ⟨hodd_cnt, Multiset.count_pos.mp hcntpos⟩

/-- For `a ∈ {1, 3}`, the finset of parts of `G(μ)` congruent to `a` modulo `4` equals the finset
of parts of `μ` congruent to `a` modulo `4` occurring with odd multiplicity. -/
theorem toFinset_odd_glaisherMap_mod_four {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) (a : ℕ) (ha : a = 1 ∨ a = 3) :
    ((glaisherMapEquiv n μ).1.parts.filter (· % 4 = a)).toFinset =
      μ.1.parts.toFinset.filter fun m ↦ m % 4 = a ∧ Odd (μ.1.parts.count m) := by
  ext m
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_filter]
  constructor
  · rintro ⟨hm, hmod⟩
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hspec := odd_mem_glaisherMap_implies_odd_count μ hm hm_odd
    exact ⟨hspec.2, hmod, hspec.1⟩
  · rintro ⟨_, hmod, hodd_cnt⟩
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    exact ⟨(mem_glaisherMap_iff_odd_count μ hm_odd).mpr hodd_cnt, hmod⟩

/-- For `a ∈ {1, 3}`, `resCount a (G(μ))` counts the values congruent to `a` modulo `4` with odd
multiplicity in `μ`. -/
theorem resCount_glaisherMap {n : ℕ}
    (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) (a : ℕ) (ha : a = 1 ∨ a = 3) :
    resCount a (glaisherMapEquiv n μ).1 =
      #(μ.1.parts.toFinset.filter fun m ↦ m % 4 = a ∧ Odd (μ.1.parts.count m)) := by
  rw [resCount_def, ← toFinset_odd_glaisherMap_mod_four μ a ha]
  have hdist : (glaisherMapEquiv n μ).1 ∈ Nat.Partition.distincts n := (glaisherMapEquiv n μ).2
  have hnodup : (glaisherMapEquiv n μ).1.parts.Nodup := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hdist
    exact hdist
  exact (Multiset.toFinset_card_of_nodup (hnodup.filter (· % 4 = a))).symm

/-- Residue-`1` modulo `4` transfer for Glaisher's bijection `G`. -/
theorem r1_glaisherMap {n : ℕ} (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) :
    r1 (glaisherMapEquiv n μ).1 =
      #(μ.1.parts.toFinset.filter fun m ↦ m % 4 = 1 ∧ Odd (μ.1.parts.count m)) := by
  rw [r1_def, resCount_glaisherMap μ 1 (Or.inl rfl)]

/-- Residue-`3` modulo `4` transfer for Glaisher's bijection `G`. -/
theorem r3_glaisherMap {n : ℕ} (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) :
    r3 (glaisherMapEquiv n μ).1 =
      #(μ.1.parts.toFinset.filter fun m ↦ m % 4 = 3 ∧ Odd (μ.1.parts.count m)) := by
  rw [r3_def, resCount_glaisherMap μ 3 (Or.inr rfl)]

/-! ### Worked Example (`ex:G`) -/

/-- Verification of the worked example `G(5, 5, 3, 1, 1, 1) = (10, 3, 2, 1)`. -/
theorem glaisherMap_example :
    ∃ hμ : ofPosList 16 [5, 5, 3, 1, 1, 1] (by decide) rfl ∈ Nat.Partition.odds 16,
      (glaisherMapEquiv 16 ⟨ofPosList 16 [5, 5, 3, 1, 1, 1] (by decide) rfl, hμ⟩).1 =
        ofPosList 16 [10, 3, 2, 1] (by decide) rfl := by
  let μ := ofPosList 16 [5, 5, 3, 1, 1, 1] (by decide) rfl
  let σ := ofPosList 16 [10, 3, 2, 1] (by decide) rfl
  have hμ : μ ∈ Nat.Partition.odds 16 := by
    dsimp only [μ]
    rw [mem_odds_ofPosList (n := 16) (l := [5, 5, 3, 1, 1, 1]) (by decide) rfl]
    decide
  have hσ : σ ∈ Nat.Partition.distincts 16 := by
    dsimp only [σ]
    rw [mem_distincts_ofPosList (n := 16) (l := [10, 3, 2, 1]) (by decide) rfl]
    decide
  have hμp := ofPosList_parts 16 [5, 5, 3, 1, 1, 1] (by decide) rfl
  have hσp := ofPosList_parts 16 [10, 3, 2, 1] (by decide) rfl
  have hsymm : (glaisherMapEquiv 16).symm ⟨σ, hσ⟩ = ⟨μ, hμ⟩ := by
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [glaisherMapEquiv_symm_parts]
    dsimp only [μ, σ]
    rw [hσp, hμp]
    have h10 : Nat.splitBase 2 10 = (1, 5) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) rfl (by decide)
    have h3 : Nat.splitBase 2 3 = (0, 3) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) rfl (by decide)
    have h2 : Nat.splitBase 2 2 = (1, 1) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) rfl (by decide)
    have h1 : Nat.splitBase 2 1 = (0, 1) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) rfl (by decide)
    have hcoe : (([10, 3, 2, 1] : List ℕ) : Multiset ℕ) =
        10 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0 := by rfl
    rw [hcoe, Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_cons,
      Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_cons,
      Nat.Partition.glaisherExpandParts_zero, h10, h3, h2, h1]
    decide
  refine ⟨hμ, ?_⟩
  have happ := (glaisherMapEquiv 16).apply_symm_apply ⟨σ, hσ⟩
  rw [hsymm] at happ
  exact congrArg Subtype.val happ

end Papers.arxiv_2608_05142
