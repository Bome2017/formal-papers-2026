module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.SixFlatData

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six Letters at Order Two: Classification Certificates, Exact Minima, and Extremals

Complete real-domain feasibility and infeasibility classification, exact minimum diameters,
diameter distribution table (`S-tab:distribution`), and all seven extremal models
(`M-prop:six-classification` (2)–(3), `S-supp:flats`, `S-supp:models`) from Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `sixHypRows_mem_flatZeroProfile_iff`, `flatZeroProfile_eq_iff_of_lt`,
  `zeroMask2_eq_iff_zeroProfile_eq`, `feasibleFlats_nodup`, `infeasibleFlats_nodup`,
  `feasibleRank2Flats_nodup`, `mem_feasibleRank2Flats_iff`, `feasibleRank2Flats_length`,
  `allFlats_partition`.
- `recordedModel_strictMono`, `recordedModel_isPrimitiveAlphabet`, `intZeroMask2_recordedModel`,
  `alphabetDiam_recordedModel`, `recordedDiam_le_24`,
  `isOrderModel_recordedModel_of_zeroMask2_eq`, `minModelDiam_le_recordedDiam`.
- `exists_dual_gap_cert_of_mem_infeasibleFlats`, `no_strictMono_of_mem_infeasibleFlats`,
  `no_strictMono_zeroProfile_of_mem_infeasibleFlats`,
  `zeroMask2_mem_feasibleFlats_of_rank_le_two`,
  `exists_strictMono_zeroMask2_iff_mem_feasibleFlats`,
  `exists_strictMono_zeroProfile_iff_mem_feasibleFlats`.
- `recordedDiam_le_alphabetDiam_of_intZeroMask2`, `minModelDiam_eq_recordedDiam`,
  `minModelDiam_le_24_of_rank_le_two`, `minRelFreeDiam_six_two`.
- `rank1DiamCount`, `rank2DiamCount`, `rank0_recordedDiam`, `rank1_recordedDiam_max`,
  `rank2_recordedDiam_max`, `rank1Flats_diam_count`, `feasibleRank2Flats_diam_count`,
  `extremal_models_six_two`, `six_classification_prop`.

## Source correspondence

- `M-prop:six-classification` (2)–(3), `S-supp:flats`: `allFlats_partition`,
  `exists_strictMono_zeroProfile_iff_mem_feasibleFlats`, `minModelDiam_eq_recordedDiam`,
  `six_classification_prop`.
- `S-supp:models`, `S-tab:distribution`: `rank1DiamCount`, `rank2DiamCount`,
  `rank1Flats_diam_count`, `feasibleRank2Flats_diam_count`, `extremal_models_six_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

section FlatProfileAndPartition

private lemma feasibleCerts_def :
    feasibleCerts = feasibleCerts0 ++ feasibleCerts1 ++ feasibleCerts2 ++ feasibleCerts3 := rfl
private lemma feasibleFlats_def : feasibleFlats = feasibleCerts.map Prod.fst := rfl
private lemma feasibleRank2Flats_def :
    feasibleRank2Flats = feasibleFlats.filter fun m ↦ m != 0 && !rank1Flats.elem m := rfl

private lemma sixHypRows_ne_neg (k r : Fin 35) : sixHypRows k ≠ -sixHypRows r := by
  obtain ⟨xk, hxk1, hxk0⟩ := sixHypRows_first_one k
  obtain ⟨xr, hxr1, hxr0⟩ := sixHypRows_first_one r
  intro heq
  have hcoord : ∀ y : Fin 6, sixHypRows k y = -sixHypRows r y := congrFun heq
  rcases lt_trichotomy xk xr with hlt | rfl | hgt
  · have := hcoord xk; rw [hxr0 xk hlt, neg_zero, hxk1] at this; omega
  · have := hcoord xk; rw [hxk1, hxr1] at this; omega
  · have := hcoord xr; rw [hxk0 xr hgt, hxr1] at this; omega

/-- Hyperplane row `sixHypRows r` belongs to `flatZeroProfile m` iff bit `r` of `m` is set. -/
theorem sixHypRows_mem_flatZeroProfile_iff (m : ℕ) (r : Fin 35) :
    sixHypRows r ∈ flatZeroProfile m ↔ m.testBit r.val = true := by
  change (sixHypRows r = 0 ∨ ∃ k : Fin 35,
      m.testBit k.val = true ∧ (sixHypRows r = sixHypRows k ∨ sixHypRows r = -sixHypRows k)) ↔
    m.testBit r.val = true
  constructor
  · rintro (h0 | ⟨k, hk, hkr | hkr⟩)
    · exact absurd h0 (sixHypRows_ne_zero r)
    · cases sixHypRows_injective hkr; exact hk
    · exact absurd hkr (sixHypRows_ne_neg r k)
  · intro hr; exact Or.inr ⟨r, hr, Or.inl rfl⟩

private lemma sum_two_pow_fin_lt (n : ℕ) : ∑ i : Fin n, 2 ^ i.val < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ']
    simp only [Fin.val_castSucc, Fin.val_last]; omega

/-- Any `n`-bit mask produced by `maskFrom p n 0` is strictly less than `2 ^ n`. -/
theorem maskFrom_lt (p : ℕ → Bool) (n : ℕ) : maskFrom p n 0 < 2 ^ n := by
  rw [maskFrom_eq_sum]
  exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp)
    (sum_two_pow_fin_lt n)

/-- Every `zeroMask2 T` is a `35`-bit mask strictly less than `2 ^ 35`. -/
theorem zeroMask2_lt (T : Fin 6 → ℝ) : zeroMask2 T < 2 ^ 35 := by
  rw [zeroMask2_def]; exact maskFrom_lt _ 35

/-- Every `intZeroMask2 S` is a `35`-bit mask strictly less than `2 ^ 35`. -/
theorem intZeroMask2_lt (S : Fin 6 → ℤ) : intZeroMask2 S < 2 ^ 35 := by
  rw [← zeroMask2_intCast]; exact zeroMask2_lt _

/-- Every candidate mask in `allFlats` is strictly less than `2 ^ 35`. -/
theorem mem_allFlats_lt {m : ℕ} (hm : m ∈ allFlats) : m < 2 ^ 35 := by
  rcases (mem_allFlats_iff_feasible_or_infeasible m).mp hm with hmf | hmi
  · rw [feasibleFlats_def] at hmf
    obtain ⟨⟨m', t⟩, ht, rfl⟩ := List.mem_map.mp hmf
    rw [← (feasibleCerts_valid ht).2.2.2.2.2.2.2.1]; exact intZeroMask2_lt _
  · obtain ⟨i, j, _, _, _, hfm, _⟩ := infeasibleCerts_valid hmi
    have h_fm : flatMask2 i j = maskFrom (fun k ↦ if h : k < 35 then
        inSpan101With (cofactors2 i j) ⟨k, h⟩ else false) 35 0 := rfl
    rw [← hfm, h_fm]; exact maskFrom_lt _ 35

/-- Two `35`-bit masks determine the same `flatZeroProfile` iff they are equal. -/
theorem flatZeroProfile_eq_iff_of_lt {m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ 35) (h₂ : m₂ < 2 ^ 35) :
    flatZeroProfile m₁ = flatZeroProfile m₂ ↔ m₁ = m₂ := by
  refine ⟨fun heq ↦ Nat.eq_of_testBit_eq fun k ↦ ?_, fun h ↦ by subst h; rfl⟩
  by_cases hk : k < 35
  · have hmem : sixHypRows ⟨k, hk⟩ ∈ flatZeroProfile m₁ ↔
        sixHypRows ⟨k, hk⟩ ∈ flatZeroProfile m₂ := by rw [heq]
    rw [sixHypRows_mem_flatZeroProfile_iff, sixHypRows_mem_flatZeroProfile_iff] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · have hge : 35 ≤ k := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by norm_num) hge)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by norm_num) hge))]

/-- Two strictly increasing six-letter real alphabets have equal `zeroMask2` iff they have the
same `zeroProfile 2`. -/
theorem zeroMask2_eq_iff_zeroProfile_eq {T₁ T₂ : Fin 6 → ℝ}
    (h₁ : StrictMono T₁) (h₂ : StrictMono T₂) :
    zeroMask2 T₁ = zeroMask2 T₂ ↔ zeroProfile 2 T₁ = zeroProfile 2 T₂ := by
  rw [zeroProfile_eq_flatZeroProfile h₁, zeroProfile_eq_flatZeroProfile h₂,
    flatZeroProfile_eq_iff_of_lt (zeroMask2_lt T₁) (zeroMask2_lt T₂)]

private def listStrictSorted : List ℕ → Bool
  | [] => true | [_] => true | a :: b :: t => a < b && listStrictSorted (b :: t)

private lemma listStrictSorted_gt_all (a : ℕ) (l : List ℕ)
    (h : listStrictSorted (a :: l) = true) : ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [listStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih b h.2 x hxt)

private lemma listStrictSorted_nodup (l : List ℕ) (h : listStrictSorted l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ (listStrictSorted_gt_all a t h a ha).false, ih ?_⟩
    cases t with
    | nil => rfl
    | cons b u => simp only [listStrictSorted, Bool.and_eq_true] at h; exact h.2

private lemma nodup_append_bounds {l₁ l₂ : List ℕ} (h1 : l₁.Nodup) (h2 : l₂.Nodup) (b : ℕ)
    (hb1 : l₁.all (· < b) = true) (hb2 : l₂.all (b ≤ ·) = true) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun x hx y hy _ ↦ by
    have := decide_eq_true_eq.mp (List.all_eq_true.mp hb1 x hx)
    have := decide_eq_true_eq.mp (List.all_eq_true.mp hb2 y hy)
    omega⟩

private lemma nodup_append4 {l0 l1 l2 l3 : List ℕ}
    (s0 : listStrictSorted l0 = true) (s1 : listStrictSorted l1 = true)
    (s2 : listStrictSorted l2 = true) (s3 : listStrictSorted l3 = true) (b01 b12 b23 : ℕ)
    (hb01 : b01 ≤ b12) (hb12 : b12 ≤ b23)
    (h0 : l0.all (· < b01) = true) (h1a : l1.all (b01 ≤ ·) = true)
    (h1b : l1.all (· < b12) = true) (h2a : l2.all (b12 ≤ ·) = true)
    (h2b : l2.all (· < b23) = true) (h3 : l3.all (b23 ≤ ·) = true) :
    (l0 ++ l1 ++ l2 ++ l3).Nodup := by
  have lt_all {l : List ℕ} {a b : ℕ} (hl : l.all (· < a) = true) (hab : a ≤ b) :
      l.all (· < b) = true := List.all_eq_true.mpr fun x hx ↦
    decide_eq_true_eq.mpr (lt_of_lt_of_le (decide_eq_true_eq.mp (List.all_eq_true.mp hl x hx)) hab)
  have hn01 := nodup_append_bounds (listStrictSorted_nodup _ s0) (listStrictSorted_nodup _ s1)
    b01 h0 h1a
  have hn02 := nodup_append_bounds hn01 (listStrictSorted_nodup _ s2) b12
    (by rw [List.all_append, Bool.and_eq_true]; exact ⟨lt_all h0 hb01, h1b⟩) h2a
  exact nodup_append_bounds hn02 (listStrictSorted_nodup _ s3) b23
    (by rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨lt_all h0 (hb01.trans hb12), lt_all h1b hb12⟩, h2b⟩) h3

/-- `feasibleFlats` is duplicate-free. -/
theorem feasibleFlats_nodup : feasibleFlats.Nodup := by
  rw [feasibleFlats_def, feasibleCerts_def, List.map_append, List.map_append, List.map_append]
  exact nodup_append4 (by decide) (by decide) (by decide) (by decide) 67584 16777248 1073742336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `infeasibleFlats` is duplicate-free. -/
theorem infeasibleFlats_nodup : infeasibleFlats.Nodup := by
  have h_if : infeasibleFlats = (infeasibleCerts0 ++ infeasibleCerts1).map Prod.fst := rfl
  rw [h_if, List.map_append]
  exact nodup_append_bounds (listStrictSorted_nodup _ (by decide))
    (listStrictSorted_nodup _ (by decide)) 25165824 (by decide) (by decide)

/-- `feasibleRank2Flats` is duplicate-free. -/
theorem feasibleRank2Flats_nodup : feasibleRank2Flats.Nodup := by
  rw [feasibleRank2Flats_def]; exact feasibleFlats_nodup.filter _

/-- Membership characterization for `feasibleRank2Flats`. -/
theorem mem_feasibleRank2Flats_iff {m : ℕ} :
    m ∈ feasibleRank2Flats ↔ m ∈ feasibleFlats ∧ m ≠ 0 ∧ m ∉ rank1Flats := by
  rw [feasibleRank2Flats_def, List.mem_filter]; simp [Bool.and_eq_true, bne_iff_ne, ne_eq]

/-- A mask lies in `feasibleRank2Flats` iff it lies in `feasibleFlats ∩ rank2Flats`. -/
theorem mem_feasibleRank2Flats_iff_rank2 {m : ℕ} :
    m ∈ feasibleRank2Flats ↔ m ∈ feasibleFlats ∧ m ∈ rank2Flats := by
  rw [mem_feasibleRank2Flats_iff]
  refine ⟨fun ⟨hmf, hne, hn1⟩ ↦ ⟨hmf, ?_⟩, fun ⟨hmf, hm2⟩ ↦
    ⟨hmf, (rank2Flats_disjoint_low m hm2).1, (rank2Flats_disjoint_low m hm2).2⟩⟩
  rcases feasibleFlats_rank_split m hmf with rfl | h1 | h2
  · exact absurd rfl hne
  · exact absurd h1 hn1
  · exact h2

/-- `feasibleRank2Flats` has exact length `306`. -/
theorem feasibleRank2Flats_length : feasibleRank2Flats.length = 306 := by
  rw [feasibleRank2Flats_def, feasibleFlats_def, ← List.countP_eq_length_filter, List.countP_map,
    feasibleCerts_def, List.countP_append, List.countP_append, List.countP_append]
  have c0 : feasibleCerts0.countP (fun p ↦ p.1 != 0 && !rank1Flats.elem p.1) = 68 := by decide
  have c1 : feasibleCerts1.countP (fun p ↦ p.1 != 0 && !rank1Flats.elem p.1) = 78 := by decide
  have c2 : feasibleCerts2.countP (fun p ↦ p.1 != 0 && !rank1Flats.elem p.1) = 79 := by decide
  have c3 : feasibleCerts3.countP (fun p ↦ p.1 != 0 && !rank1Flats.elem p.1) = 81 := by decide
  simp only [Function.comp_def]; rw [c0, c1, c2, c3]

/-- **Exact partition of all `487` candidate flats (`M-prop:six-classification` (2))**:
`feasibleFlats` (`1 + 35 + 306 = 342`) and `infeasibleFlats` (`145`, all of rank `2`) are
disjoint, duplicate-free, and cover `allFlats`. -/
theorem allFlats_partition :
    feasibleFlats.length = 342 ∧ feasibleFlats.Nodup ∧
    feasibleRank2Flats.length = 306 ∧ feasibleRank2Flats.Nodup ∧
    infeasibleFlats.length = 145 ∧ infeasibleFlats.Nodup ∧
    rank1Flats.length = 35 ∧ rank1Flats.Nodup ∧
    List.Disjoint feasibleFlats infeasibleFlats ∧
    (∀ m, m ∈ allFlats ↔ m ∈ feasibleFlats ∨ m ∈ infeasibleFlats) ∧
    (∀ m, m ∈ feasibleFlats ↔ m = 0 ∨ m ∈ rank1Flats ∨ m ∈ feasibleRank2Flats) ∧
    (∀ m ∈ infeasibleFlats, m ∈ rank2Flats) := by
  refine ⟨feasibleFlats_length, feasibleFlats_nodup, feasibleRank2Flats_length,
    feasibleRank2Flats_nodup, infeasibleFlats_length, infeasibleFlats_nodup,
    rank1Flats_length, rank1Flats_nodup, feasible_disjoint_infeasible,
    mem_allFlats_iff_feasible_or_infeasible, fun m ↦ ⟨fun hm ↦ ?_, ?_⟩,
    infeasibleFlats_subset_rank2Flats⟩
  · by_cases hm0 : m = 0
    · exact Or.inl hm0
    · by_cases hm1 : m ∈ rank1Flats
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (mem_feasibleRank2Flats_iff.mpr ⟨hm, hm0, hm1⟩))
  · rintro (rfl | hm1 | hm2)
    · exact feasibleFlats_zero_mem
    · exact rank1Flats_subset_feasibleFlats m hm1
    · exact (mem_feasibleRank2Flats_iff.mp hm2).1

end FlatProfileAndPartition

section FeasibilityWitnesses

private lemma feasibleCerts_exists_of_mem {m : ℕ} (hm : m ∈ feasibleFlats) :
    ∃ t : Model5, (m, t) ∈ feasibleCerts := by
  rw [feasibleFlats_def, List.mem_map] at hm
  obtain ⟨⟨m', t⟩, ht, hm_eq⟩ := hm; dsimp at hm_eq; subst hm_eq; exact ⟨t, ht⟩

/-- For every `m ∈ feasibleFlats`, `recordedModel m` is strictly increasing. -/
theorem recordedModel_strictMono {m : ℕ} (hm : m ∈ feasibleFlats) :
    StrictMono (recordedModel m) := by
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem hm
  have hv := feasibleCerts_valid ht
  rw [recordedModel_def, recordedModelTuple_eq_of_mem ht]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- For every `m ∈ feasibleFlats`, `recordedModel m` is a primitive integer alphabet. -/
theorem recordedModel_isPrimitiveAlphabet {m : ℕ} (hm : m ∈ feasibleFlats) :
    IsPrimitiveAlphabet (recordedModel m) := by
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem hm
  have hv := feasibleCerts_valid ht
  have hrm : recordedModel m =
      ![0, (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ)] := by
    rw [recordedModel_def, recordedModelTuple_eq_of_mem ht]
  rw [isPrimitiveAlphabet_iff, hrm]
  refine ⟨rfl, Nat.dvd_one.mp ?_⟩
  rw [← hv.2.2.2.2.2.2.1]
  let f : Fin 6 → ℤ :=
    ![0, (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ)]
  have hd : ∀ i : Fin 6, (Finset.univ.gcd fun j : Fin 6 ↦ (f j).natAbs) ∣ (f i).natAbs :=
    fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
  exact Nat.dvd_gcd (by simpa [f] using hd 1) (Nat.dvd_gcd (by simpa [f] using hd 2)
    (Nat.dvd_gcd (by simpa [f] using hd 3) (Nat.dvd_gcd (by simpa [f] using hd 4)
      (by simpa [f] using hd 5))))

/-- For every `m ∈ feasibleFlats`, `intZeroMask2 (recordedModel m) = m`. -/
theorem intZeroMask2_recordedModel {m : ℕ} (hm : m ∈ feasibleFlats) :
    intZeroMask2 (recordedModel m) = m := by
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem hm
  rw [recordedModel_def, recordedModelTuple_eq_of_mem ht]
  exact (feasibleCerts_valid ht).2.2.2.2.2.2.2.1

/-- For every `m ∈ feasibleFlats`, `alphabetDiam (recordedModel m) = recordedDiam m`. -/
theorem alphabetDiam_recordedModel {m : ℕ} (hm : m ∈ feasibleFlats) :
    alphabetDiam (recordedModel m) = recordedDiam m := by
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem hm
  rw [alphabetDiam_succ, recordedDiam_eq_of_mem ht, recordedModel_def,
    recordedModelTuple_eq_of_mem ht]
  simp

/-- Every feasible flat has `recordedDiam m ≤ 24`. -/
theorem recordedDiam_le_24 {m : ℕ} (hm : m ∈ feasibleFlats) : recordedDiam m ≤ 24 := by
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem hm
  rw [recordedDiam_eq_of_mem ht]; exact (feasibleCerts_valid ht).2.2.2.2.2.1

/-- Every rank-one flat has `recordedDiam m ≤ 22`. -/
theorem recordedDiam_le_22_of_rank1 {m : ℕ} (hm : m ∈ rank1Flats) : recordedDiam m ≤ 22 := by
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem (rank1Flats_subset_feasibleFlats m hm)
  rw [recordedDiam_eq_of_mem ht]; exact (feasibleCerts_valid ht).2.2.2.2.2.2.2.2.2 hm

/-- For every `m ∈ feasibleFlats`, `recordedModel m` has `zeroProfile 2` equal to
`flatZeroProfile m`. -/
theorem zeroProfile_recordedModel {m : ℕ} (hm : m ∈ feasibleFlats) :
    zeroProfile 2 (fun i ↦ (recordedModel m i : ℝ)) = flatZeroProfile m := by
  have hsm : StrictMono fun i ↦ (recordedModel m i : ℝ) :=
    fun _ _ hij ↦ Int.cast_lt.mpr (recordedModel_strictMono hm hij)
  rw [zeroProfile_eq_flatZeroProfile hsm, zeroMask2_intCast, intZeroMask2_recordedModel hm]

/-- For every strictly increasing `T` with `zeroMask2 T = m ∈ feasibleFlats`, `recordedModel m`
is an order-preserving `2`-model of `T`. -/
theorem isOrderModel_recordedModel_of_zeroMask2_eq {T : Fin 6 → ℝ} (hT : StrictMono T)
    {m : ℕ} (hm : m ∈ feasibleFlats) (hmask : zeroMask2 T = m) :
    IsOrderModel 2 T (recordedModel m) :=
  isOrderModel_two_iff_intZeroMask2.mpr
    ⟨hT, recordedModel_strictMono hm, hmask.trans (intZeroMask2_recordedModel hm).symm⟩

/-- Upper bound `minModelDiam 2 T ≤ recordedDiam m` whenever `zeroMask2 T = m ∈ feasibleFlats`. -/
theorem minModelDiam_le_recordedDiam {T : Fin 6 → ℝ} (hT : StrictMono T)
    {m : ℕ} (hm : m ∈ feasibleFlats) (hmask : zeroMask2 T = m) :
    minModelDiam 2 T ≤ recordedDiam m := by
  rw [← alphabetDiam_recordedModel hm]
  exact minModelDiam_le (isOrderModel_recordedModel_of_zeroMask2_eq hT hm hmask)

end FeasibilityWitnesses

section InfeasibilityDualCertificates

/-- **Dual Farkas certificate (`M-prop:six-classification` (2))**: every `m ∈ infeasibleFlats`
has basis indices `i < j` with `flatMask2 i j = m` and an integer combination
`c₁ • sixGapRows i + c₂ • sixGapRows j` that is nonnegative and nonzero. -/
theorem exists_dual_gap_cert_of_mem_infeasibleFlats {m : ℕ} (hm : m ∈ infeasibleFlats) :
    ∃ i j : Fin 35, ∃ c1 c2 : ℤ, i < j ∧ flatMask2 i j = m ∧
      m.testBit i.val = true ∧ m.testBit j.val = true ∧
      (∀ k : Fin 5, 0 ≤ (c1 • sixGapRows i + c2 • sixGapRows j) k) ∧
      (∃ k : Fin 5, 0 < (c1 • sixGapRows i + c2 • sixGapRows j) k) :=
  infeasibleCerts_valid hm

/-- A nonzero nonnegative integer combination of two vanishing gap rows contradicts positive
gaps. -/
theorem no_strictMono_of_gap_cert {T : Fin 6 → ℝ} (hT : StrictMono T) {i j : Fin 35}
    {c1 c2 : ℤ} (hnonneg : ∀ k : Fin 5, 0 ≤ (c1 • sixGapRows i + c2 • sixGapRows j) k)
    (hpos : ∃ k : Fin 5, 0 < (c1 • sixGapRows i + c2 • sixGapRows j) k)
    (hi : sixHypRows i ∈ zeroProfile 2 T) (hj : sixHypRows j ∈ zeroProfile 2 T) : False := by
  have hdi : ∑ k : Fin 5, (sixGapRows i k : ℝ) * gapVector T k = 0 := by
    rw [← sixGapRows_dot_gapVector]; exact (sixHypRows_mem_zeroProfile_iff T i).mp hi
  have hdj : ∑ k : Fin 5, (sixGapRows j k : ℝ) * gapVector T k = 0 := by
    rw [← sixGapRows_dot_gapVector]; exact (sixHypRows_mem_zeroProfile_iff T j).mp hj
  have hcomb : ∑ k : Fin 5, (((c1 • sixGapRows i + c2 • sixGapRows j) k : ℤ) : ℝ) *
      gapVector T k = 0 := by
    have hrw : ∀ k : Fin 5, (((c1 • sixGapRows i + c2 • sixGapRows j) k : ℤ) : ℝ) *
        gapVector T k = (c1 : ℝ) * ((sixGapRows i k : ℝ) * gapVector T k) +
        (c2 : ℝ) * ((sixGapRows j k : ℝ) * gapVector T k) := fun k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hrw k, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hdi, hdj, mul_zero, mul_zero, add_zero]
  obtain ⟨k0, hk0⟩ := hpos
  have hterm : ∀ k : Fin 5, 0 ≤ (((c1 • sixGapRows i + c2 • sixGapRows j) k : ℤ) : ℝ) *
      gapVector T k := fun k ↦
    mul_nonneg (by exact_mod_cast hnonneg k) (gapVector_pos hT k).le
  have hsum_pos : 0 < ∑ k : Fin 5, (((c1 • sixGapRows i + c2 • sixGapRows j) k : ℤ) : ℝ) *
      gapVector T k :=
    lt_of_lt_of_le (mul_pos (Int.cast_pos.mpr hk0) (gapVector_pos hT k0))
      (Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ k0))
  linarith

/-- No strictly increasing six-letter real alphabet realizes an infeasible flat mask. -/
theorem no_strictMono_of_mem_infeasibleFlats {m : ℕ} (hm : m ∈ infeasibleFlats) :
    ¬ ∃ T : Fin 6 → ℝ, StrictMono T ∧ zeroMask2 T = m := by
  rintro ⟨T, hT, hmask⟩
  obtain ⟨i, j, c1, c2, _, _, hbi, hbj, hnonneg, hpos⟩ := infeasibleCerts_valid hm
  have hi : sixHypRows i ∈ zeroProfile 2 T := by
    rw [zeroProfile_eq_flatZeroProfile hT, hmask, sixHypRows_mem_flatZeroProfile_iff]; exact hbi
  have hj : sixHypRows j ∈ zeroProfile 2 T := by
    rw [zeroProfile_eq_flatZeroProfile hT, hmask, sixHypRows_mem_flatZeroProfile_iff]; exact hbj
  exact no_strictMono_of_gap_cert hT hnonneg hpos hi hj

/-- No strictly increasing six-letter real alphabet has `zeroProfile 2 T = flatZeroProfile m`
for `m ∈ infeasibleFlats`. -/
theorem no_strictMono_zeroProfile_of_mem_infeasibleFlats {m : ℕ} (hm : m ∈ infeasibleFlats) :
    ¬ ∃ T : Fin 6 → ℝ, StrictMono T ∧ zeroProfile 2 T = flatZeroProfile m := by
  rintro ⟨T, hT, hprof⟩
  apply no_strictMono_of_mem_infeasibleFlats hm
  refine ⟨T, hT, ?_⟩
  rw [← flatZeroProfile_eq_iff_of_lt (zeroMask2_lt T)
      (mem_allFlats_lt ((mem_allFlats_iff_feasible_or_infeasible m).mpr (Or.inr hm))),
    ← zeroProfile_eq_flatZeroProfile hT, hprof]

/-- Every strictly increasing real alphabet has `zeroMask2 T ∉ infeasibleFlats`. -/
theorem zeroMask2_not_mem_infeasibleFlats {T : Fin 6 → ℝ} (hT : StrictMono T) :
    zeroMask2 T ∉ infeasibleFlats := fun hmi ↦
  no_strictMono_of_mem_infeasibleFlats hmi ⟨T, hT, rfl⟩

/-- Every strictly increasing six-letter alphabet of `shortRelRank 2 T ≤ 2` lands in
`feasibleFlats`. -/
theorem zeroMask2_mem_feasibleFlats_of_rank_le_two {T : Fin 6 → ℝ} (hT : StrictMono T)
    (hr : shortRelRank 2 T ≤ 2) : zeroMask2 T ∈ feasibleFlats := by
  have hall := (mem_allFlats_iff_feasible_or_infeasible (zeroMask2 T)).mp
    (six_zeroProfile_mem_flats hT hr).1
  exact hall.resolve_right (zeroMask2_not_mem_infeasibleFlats hT)

/-- A flat mask `m ∈ allFlats` is realized by a strictly increasing real alphabet iff
`m ∈ feasibleFlats`. -/
theorem exists_strictMono_zeroMask2_iff_mem_feasibleFlats {m : ℕ} (hm : m ∈ allFlats) :
    (∃ T : Fin 6 → ℝ, StrictMono T ∧ zeroMask2 T = m) ↔ m ∈ feasibleFlats := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ((mem_allFlats_iff_feasible_or_infeasible (zeroMask2 T)).mp hm).resolve_right
      (zeroMask2_not_mem_infeasibleFlats hT)
  · intro hmf
    exact ⟨fun i ↦ (recordedModel m i : ℝ),
      fun _ _ hij ↦ Int.cast_lt.mpr (recordedModel_strictMono hmf hij),
      by rw [zeroMask2_intCast, intZeroMask2_recordedModel hmf]⟩

/-- A flat `flatZeroProfile m` (`m ∈ allFlats`) is realized by a strictly increasing real
alphabet iff `m ∈ feasibleFlats`. -/
theorem exists_strictMono_zeroProfile_iff_mem_feasibleFlats {m : ℕ} (hm : m ∈ allFlats) :
    (∃ T : Fin 6 → ℝ, StrictMono T ∧ zeroProfile 2 T = flatZeroProfile m) ↔
      m ∈ feasibleFlats := by
  constructor
  · rintro ⟨T, hT, hprof⟩
    have hm_eq : zeroMask2 T = m := (flatZeroProfile_eq_iff_of_lt (zeroMask2_lt T)
      (mem_allFlats_lt hm)).mp (by rw [← zeroProfile_eq_flatZeroProfile hT, hprof])
    exact (exists_strictMono_zeroMask2_iff_mem_feasibleFlats hm).mp ⟨T, hT, hm_eq⟩
  · intro hmf
    exact ⟨fun i ↦ (recordedModel m i : ℝ),
      fun _ _ hij ↦ Int.cast_lt.mpr (recordedModel_strictMono hmf hij),
      zeroProfile_recordedModel hmf⟩

end InfeasibilityDualCertificates

section ExactMinimumDiameters

/-- **Exact lower bound (`M-prop:six-classification` (3))**: every strictly increasing integer
six-alphabet realizing `m ∈ feasibleFlats` has `recordedDiam m ≤ alphabetDiam S`. -/
theorem recordedDiam_le_alphabetDiam_of_intZeroMask2 {m : ℕ} (hm : m ∈ feasibleFlats)
    {S : Fin 6 → ℤ} (hS : StrictMono S) (hmask : intZeroMask2 S = m) :
    recordedDiam m ≤ alphabetDiam S := by
  by_cases hbig : 24 ≤ alphabetDiam S
  · exact (recordedDiam_le_24 hm).trans hbig
  · have hle : alphabetDiam S ≤ 23 := by omega
    let S' : Fin 6 → ℤ := fun i ↦ S i + (-S 0)
    have hS' : StrictMono S' := fun _ _ hij ↦ by dsimp [S']; linarith [hS hij]
    have hS'0 : S' 0 = 0 := by simp [S']
    have hnn : ∀ i : Fin 6, 0 ≤ S' i := fun i ↦ by
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi
      · simp [hS'0]
      · exact (hS'0 ▸ hS' hi).le
    have ha (i : Fin 6) : ((S' i).toNat : ℤ) = S' i := Int.toNat_of_nonneg (hnn i)
    have hS'_eq : S' = ![0, ((S' 1).toNat : ℤ), ((S' 2).toNat : ℤ), ((S' 3).toNat : ℤ),
        ((S' 4).toNat : ℤ), ((S' 5).toNat : ℤ)] := by
      ext i; fin_cases i <;> first | exact hS'0 | exact (ha _).symm
    have hdiam_eq : (S' 5).toNat = alphabetDiam S := by
      rw [← Int.natCast_inj, ha 5, intCast_alphabetDiam_succ hS.monotone]
      simp [S', sub_eq_add_neg]
    have hlt {i j : Fin 6} (hij : i < j) : (S' i).toNat < (S' j).toNat := by
      have := hS' hij; have := ha i; have := ha j; omega
    have hmod : IsOrderModel 2 (fun i ↦ (S i : ℝ)) S' :=
      isOrderModel_add_const (-S 0) (IsOrderEquiv.refl fun _ _ hij ↦ Int.cast_lt.mpr (hS hij))
    have hmask' : intZeroMask2 S' = m := by
      have h1' := (isOrderModel_two_iff_intZeroMask2.mp hmod).2.2
      rw [zeroMask2_intCast, hmask] at h1'; exact h1'.symm
    rw [hS'_eq] at hmask'; rw [← hdiam_eq]
    exact recordedDiam_le_of_natFiveTuple
      (by have := hS' (by decide : (0 : Fin 6) < 1); have := ha 1; omega)
      (hlt (by decide : (1 : Fin 6) < 2)) (hlt (by decide : (2 : Fin 6) < 3))
      (hlt (by decide : (3 : Fin 6) < 4)) (hlt (by decide : (4 : Fin 6) < 5))
      (by omega) hm hmask'

/-- **Exact minimum model diameter (`M-prop:six-classification` (3))**: for every strictly
increasing real six-alphabet realizing `m ∈ feasibleFlats`,
`minModelDiam 2 T = recordedDiam m`. -/
theorem minModelDiam_eq_recordedDiam {T : Fin 6 → ℝ} (hT : StrictMono T)
    {m : ℕ} (hm : m ∈ feasibleFlats) (hmask : zeroMask2 T = m) :
    minModelDiam 2 T = recordedDiam m := by
  refine le_antisymm (minModelDiam_le_recordedDiam hT hm hmask) ?_
  refine le_minModelDiam
    ⟨recordedModel m, isOrderModel_recordedModel_of_zeroMask2_eq hT hm hmask⟩ fun S hS ↦ ?_
  obtain ⟨_, hSsm, hSmask⟩ := isOrderModel_two_iff_intZeroMask2.mp hS
  exact recordedDiam_le_alphabetDiam_of_intZeroMask2 hm hSsm (hSmask.symm.trans hmask)

/-- Every `recordedModel m` (`m ∈ feasibleFlats`) is primitive and attains `minModelDiam`. -/
theorem recordedModel_attains_minModelDiam {m : ℕ} (hm : m ∈ feasibleFlats) :
    IsPrimitiveAlphabet (recordedModel m) ∧ intZeroMask2 (recordedModel m) = m ∧
      alphabetDiam (recordedModel m) = recordedDiam m ∧
      minModelDiam 2 (fun i ↦ (recordedModel m i : ℝ)) = recordedDiam m := by
  have hsm : StrictMono fun i ↦ (recordedModel m i : ℝ) :=
    fun _ _ hij ↦ Int.cast_lt.mpr (recordedModel_strictMono hm hij)
  have hmask : zeroMask2 (fun i ↦ (recordedModel m i : ℝ)) = m := by
    rw [zeroMask2_intCast, intZeroMask2_recordedModel hm]
  exact ⟨recordedModel_isPrimitiveAlphabet hm, intZeroMask2_recordedModel hm,
    alphabetDiam_recordedModel hm, minModelDiam_eq_recordedDiam hsm hm hmask⟩

/-- Every strictly increasing six-letter alphabet of `shortRelRank 2 T ≤ 2` admits a primitive
order-preserving `2`-model attaining `minModelDiam 2 T ≤ 24`. -/
theorem minModelDiam_le_24_of_rank_le_two {T : Fin 6 → ℝ} (hT : StrictMono T)
    (hr : shortRelRank 2 T ≤ 2) :
    ∃ S : Fin 6 → ℤ, IsOrderModel 2 T S ∧ IsPrimitiveAlphabet S ∧
      alphabetDiam S ≤ 24 ∧ alphabetDiam S = minModelDiam 2 T := by
  have hm := zeroMask2_mem_feasibleFlats_of_rank_le_two hT hr
  refine ⟨recordedModel (zeroMask2 T), isOrderModel_recordedModel_of_zeroMask2_eq hT hm rfl,
    recordedModel_isPrimitiveAlphabet hm,
    (alphabetDiam_recordedModel hm).symm ▸ recordedDiam_le_24 hm,
    (alphabetDiam_recordedModel hm).trans (minModelDiam_eq_recordedDiam hT hm rfl).symm⟩

/-- Exact relation-free diameter `L_6(2) = 17` (`S-tab:distribution`, rank `0`). -/
theorem minRelFreeDiam_six_two : minRelFreeDiam 6 2 = 17 := by
  let S0 := recordedModel 0
  have h0m : (0 : ℕ) ∈ feasibleFlats := feasibleFlats_zero_mem
  have hsm : StrictMono S0 := recordedModel_strictMono h0m
  have hmask : intZeroMask2 S0 = 0 := intZeroMask2_recordedModel h0m
  have hno : HasNoShortRelInt 2 S0 := by
    refine ⟨hsm, fun δ hbal hmass hdot ↦ ?_⟩
    by_contra hne
    have hdotR : dotReal (fun i ↦ (S0 i : ℝ)) δ = 0 := by
      rw [dotReal_intCast_eq, hdot, Int.cast_zero]
    have hsmR : StrictMono fun i ↦ (S0 i : ℝ) := fun _ _ hij ↦ Int.cast_lt.mpr (hsm hij)
    obtain ⟨r, hr⟩ := exists_sixHypRows_of_strictMono_dotReal_eq_zero hsmR hne hbal hmass hdotR
    have hmem : sixHypRows r ∈ zeroProfile 2 (fun i ↦ (S0 i : ℝ)) := by
      rcases hr with rfl | hr
      · exact ⟨sixHypRows_isBalanced r, (sixHypRows_balancedMass r).le, hdotR⟩
      · rw [← neg_sixHypRows_mem_zeroProfile_iff, ← hr]; exact ⟨hbal, hmass, hdotR⟩
    rw [zeroProfile_eq_flatZeroProfile hsmR, zeroMask2_intCast, hmask,
      sixHypRows_mem_flatZeroProfile_iff] at hmem
    simp at hmem
  have hnoR : HasNoShortRel 2 (fun i ↦ (S0 i : ℝ)) :=
    (hasNoShortRelInt_iff_hasNoShortRel S0).mp hno
  have h0c : (0, 1, 4, 10, 12, 17) ∈ feasibleCerts := by
    have hmem0 : (0, 1, 4, 10, 12, 17) ∈ feasibleCerts0 := by decide
    simp [feasibleCerts_def, hmem0]
  rw [← hnoR.minModelDiam_eq_minRelFreeDiam,
    minModelDiam_eq_recordedDiam hnoR.1 h0m (by rw [zeroMask2_intCast, hmask]),
    recordedDiam_eq_of_mem h0c]

end ExactMinimumDiameters

section MaximaDistributionAndExtremals

/-- Expected rank-one minimum-diameter multiplicity table from `S-tab:distribution`. -/
@[expose] def rank1DiamCount : ℕ → ℕ
  | 13 => 2 | 14 => 4 | 15 => 5 | 16 => 12 | 17 => 6 | 19 => 4 | 22 => 2 | _ => 0

/-- Definitional unfolding of `rank1DiamCount`. -/
theorem rank1DiamCount_def (d : ℕ) : rank1DiamCount d = match d with
    | 13 => 2 | 14 => 4 | 15 => 5 | 16 => 12 | 17 => 6 | 19 => 4 | 22 => 2 | _ => 0 := rfl

/-- Expected rank-two minimum-diameter multiplicity table from `S-tab:distribution`. -/
@[expose] def rank2DiamCount : ℕ → ℕ
  | 10 => 3 | 11 => 10 | 12 => 29 | 13 => 46 | 14 => 28 | 15 => 56 | 16 => 48
  | 17 => 28 | 18 => 24 | 19 => 8 | 20 => 14 | 22 => 8 | 24 => 4 | _ => 0

/-- Definitional unfolding of `rank2DiamCount`. -/
theorem rank2DiamCount_def (d : ℕ) : rank2DiamCount d = match d with
    | 10 => 3 | 11 => 10 | 12 => 29 | 13 => 46 | 14 => 28 | 15 => 56 | 16 => 48
    | 17 => 28 | 18 => 24 | 19 => 8 | 20 => 14 | 22 => 8 | 24 => 4 | _ => 0 := rfl

private lemma feasibleCerts_mem_of_slice0 {p : ℕ × Model5} (hp : p ∈ feasibleCerts0) :
    p ∈ feasibleCerts := by simp [feasibleCerts_def, hp]

private lemma feasibleCerts_all_prop {p : ℕ × Model5 → Bool}
    (h0 : feasibleCerts0.all p = true) (h1 : feasibleCerts1.all p = true)
    (h2 : feasibleCerts2.all p = true) (h3 : feasibleCerts3.all p = true) :
    ∀ x ∈ feasibleCerts, p x = true := fun x hx ↦ by
  rw [feasibleCerts_def, List.mem_append, List.mem_append, List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx <;>
    exact List.all_eq_true.mp (by first | exact h0 | exact h1 | exact h2 | exact h3) x hx

/-- Rank-zero exact minimum diameter (`17`) and unique extremal model `![0, 1, 4, 10, 12, 17]`. -/
theorem rank0_recordedDiam :
    recordedDiam 0 = 17 ∧ recordedModel 0 = ![0, 1, 4, 10, 12, 17] := by
  have ht : (0, 1, 4, 10, 12, 17) ∈ feasibleCerts := feasibleCerts_mem_of_slice0 (by decide)
  refine ⟨recordedDiam_eq_of_mem ht, ?_⟩
  rw [recordedModel_def, recordedModelTuple_eq_of_mem ht]; rfl

/-- Rank-one maximum minimum diameter is `22`, attained uniquely by `2 ^ 3` and `2 ^ 9`. -/
theorem rank1_recordedDiam_max :
    (∀ m ∈ rank1Flats, recordedDiam m ≤ 22) ∧
    (∀ m ∈ rank1Flats, recordedDiam m = 22 ↔ m = 2 ^ 3 ∨ m = 2 ^ 9) := by
  refine ⟨fun _ hm ↦ recordedDiam_le_22_of_rank1 hm, fun m hm ↦ ?_⟩
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem (rank1Flats_subset_feasibleFlats m hm)
  rw [recordedDiam_eq_of_mem ht]
  let P : ℕ × Model5 → Bool := fun p ↦ !rank1Flats.elem p.1 ||
    ((p.2.2.2.2.2 == 22) == (p.1 == 8 || p.1 == 512))
  have hall := feasibleCerts_all_prop (p := P)
    (by decide) (by decide) (by decide) (by decide) (m, t) ht
  simp only [P, Bool.or_eq_true, Bool.not_eq_true', List.elem_eq_mem,
    decide_eq_false_iff_not, beq_iff_eq] at hall
  have h22 := hall.resolve_left (not_not.mpr hm)
  rw [Bool.eq_iff_iff] at h22
  simpa [Bool.or_eq_true, beq_iff_eq] using h22

/-- Rank-two maximum minimum diameter is `24`, attained uniquely by `flatMask2 2 9`,
`flatMask2 7 9`, `flatMask2 3 12`, and `flatMask2 3 15`. -/
theorem rank2_recordedDiam_max :
    (∀ m ∈ feasibleRank2Flats, recordedDiam m ≤ 24) ∧
    (∀ m ∈ feasibleRank2Flats, recordedDiam m = 24 ↔
      m = flatMask2 2 9 ∨ m = flatMask2 7 9 ∨ m = flatMask2 3 12 ∨ m = flatMask2 3 15) := by
  have hm0 : flatMask2 2 9 = 516 := by decide
  have hm1 : flatMask2 7 9 = 640 := by decide
  have hm2 : flatMask2 3 12 = 4104 := by decide
  have hm3 : flatMask2 3 15 = 32776 := by decide
  rw [hm0, hm1, hm2, hm3]
  refine ⟨fun m hm ↦ recordedDiam_le_24 (mem_feasibleRank2Flats_iff.mp hm).1, fun m hm ↦ ?_⟩
  obtain ⟨hmf, hm0', hm1'⟩ := mem_feasibleRank2Flats_iff.mp hm
  obtain ⟨t, ht⟩ := feasibleCerts_exists_of_mem hmf
  rw [recordedDiam_eq_of_mem ht]
  let P : ℕ × Model5 → Bool := fun p ↦ !(p.1 != 0 && !rank1Flats.elem p.1) ||
    ((p.2.2.2.2.2 == 24) == (p.1 == 516 || p.1 == 640 || p.1 == 4104 || p.1 == 32776))
  have hall := feasibleCerts_all_prop (p := P)
    (by decide) (by decide) (by decide) (by decide) (m, t) ht
  simp only [P, Bool.or_eq_true, Bool.not_eq_true', List.elem_eq_mem, beq_iff_eq] at hall
  have h24 := hall.resolve_left (by simp [hm0', hm1'])
  rw [Bool.eq_iff_iff] at h24
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h24

private lemma countP_eq_of_slice_table (f0 : ℕ × Model5 → Bool)
    (chk : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (expected : ℕ → ℕ)
    (hc0 : chk.all (fun t ↦
      feasibleCerts0.countP (fun p ↦ (p.2.2.2.2.2 == t.1) && f0 p) == t.2.1) = true)
    (hc1 : chk.all (fun t ↦
      feasibleCerts1.countP (fun p ↦ (p.2.2.2.2.2 == t.1) && f0 p) == t.2.2.1) = true)
    (hc2 : chk.all (fun t ↦
      feasibleCerts2.countP (fun p ↦ (p.2.2.2.2.2 == t.1) && f0 p) == t.2.2.2.1) = true)
    (hc3 : chk.all (fun t ↦
      feasibleCerts3.countP (fun p ↦ (p.2.2.2.2.2 == t.1) && f0 p) == t.2.2.2.2) = true)
    (hsum : chk.all (fun t ↦ t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 == expected t.1) = true)
    {d : ℕ} (hd : d ∈ chk.map Prod.fst) :
    feasibleCerts0.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) +
      feasibleCerts1.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) +
      feasibleCerts2.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) +
      feasibleCerts3.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) = expected d := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
  have h0 := beq_iff_eq.mp (List.all_eq_true.mp hc0 t ht)
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp hc1 t ht)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp hc2 t ht)
  have h3 := beq_iff_eq.mp (List.all_eq_true.mp hc3 t ht)
  have hs := beq_iff_eq.mp (List.all_eq_true.mp hsum t ht)
  omega

private lemma countP_zero_of_support (f0 : ℕ × Model5 → Bool) (supp : List ℕ) (d : ℕ)
    (hd : d ∉ supp)
    {sl : List (ℕ × Model5)} (hsl : sl.all (fun p ↦ !f0 p || supp.elem p.2.2.2.2.2) = true) :
    sl.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) = 0 := by
  rw [List.countP_eq_zero]; intro p hp hpred
  have hqp := List.all_eq_true.mp hsl p hp
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.elem_eq_mem,
    decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hqp hpred
  rcases hqp with hnot | hmem
  · exact absurd hpred.2 (by simp [hnot])
  · exact hd (hpred.1 ▸ hmem)

private lemma countP_zero_all_slices (f0 : ℕ × Model5 → Bool) (supp : List ℕ) (d : ℕ)
    (hd : d ∉ supp)
    (hq0 : feasibleCerts0.all (fun p ↦ !f0 p || supp.elem p.2.2.2.2.2) = true)
    (hq1 : feasibleCerts1.all (fun p ↦ !f0 p || supp.elem p.2.2.2.2.2) = true)
    (hq2 : feasibleCerts2.all (fun p ↦ !f0 p || supp.elem p.2.2.2.2.2) = true)
    (hq3 : feasibleCerts3.all (fun p ↦ !f0 p || supp.elem p.2.2.2.2.2) = true) :
    feasibleCerts0.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) +
      feasibleCerts1.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) +
      feasibleCerts2.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) +
      feasibleCerts3.countP (fun p ↦ (p.2.2.2.2.2 == d) && f0 p) = 0 := by
  rw [countP_zero_of_support f0 supp d hd hq0, countP_zero_of_support f0 supp d hd hq1,
    countP_zero_of_support f0 supp d hd hq2, countP_zero_of_support f0 supp d hd hq3]

private lemma filter_feasibleFlats_countP_diam (g : ℕ → Bool) (d : ℕ) :
    (feasibleFlats.filter g).countP (fun m ↦ recordedDiam m == d) =
      feasibleCerts0.countP (fun p ↦ (p.2.2.2.2.2 == d) && g p.1) +
        feasibleCerts1.countP (fun p ↦ (p.2.2.2.2.2 == d) && g p.1) +
        feasibleCerts2.countP (fun p ↦ (p.2.2.2.2.2 == d) && g p.1) +
        feasibleCerts3.countP (fun p ↦ (p.2.2.2.2.2 == d) && g p.1) := by
  rw [feasibleFlats_def, List.filter_map, List.countP_map, List.countP_filter]
  simp only [Function.comp_def]
  rw [List.countP_congr fun p hp ↦ by rw [recordedDiam_eq_of_mem hp], feasibleCerts_def,
    List.countP_append, List.countP_append, List.countP_append]

/-- Exact diameter distribution for rank `1` (`S-tab:distribution`, all `35` flats). -/
theorem rank1Flats_diam_count (d : ℕ) :
    rank1Flats.countP (fun m ↦ recordedDiam m == d) = rank1DiamCount d := by
  have hperm : (feasibleFlats.filter fun m ↦ rank1Flats.elem m).Perm rank1Flats := by
    refine (List.perm_ext_iff_of_nodup (feasibleFlats_nodup.filter _)
      rank1Flats_nodup).mpr fun x ↦ ?_
    simp only [List.mem_filter, List.elem_eq_mem, decide_eq_true_eq]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨rank1Flats_subset_feasibleFlats x hx, hx⟩⟩
  rw [← hperm.countP_eq, filter_feasibleFlats_countP_diam]
  let f0 := fun p : ℕ × Model5 ↦ rank1Flats.elem p.1
  let supp : List ℕ := [13, 14, 15, 16, 17, 19, 22]
  by_cases hd : d ∈ supp
  · let chk : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
      [(13,0,1,0,1), (14,0,1,2,1), (15,0,1,3,1), (16,9,2,0,1),
       (17,4,2,0,0), (19,2,1,1,0), (22,2,0,0,0)]
    have hmap : chk.map Prod.fst = supp := by decide
    exact countP_eq_of_slice_table f0 chk rank1DiamCount
      (by decide) (by decide) (by decide) (by decide) (by decide) (hmap ▸ hd)
  · rw [countP_zero_all_slices f0 supp d hd (by decide) (by decide) (by decide) (by decide),
      rank1DiamCount_def]
    simp only [supp, List.mem_cons, List.not_mem_nil, or_false] at hd
    split <;> simp_all

/-- Exact diameter distribution for rank `2` (`S-tab:distribution`, all `306` feasible flats). -/
theorem feasibleRank2Flats_diam_count (d : ℕ) :
    feasibleRank2Flats.countP (fun m ↦ recordedDiam m == d) = rank2DiamCount d := by
  rw [feasibleRank2Flats_def, filter_feasibleFlats_countP_diam]
  let f0 := fun p : ℕ × Model5 ↦ p.1 != 0 && !rank1Flats.elem p.1
  let supp : List ℕ := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24]
  by_cases hd : d ∈ supp
  · let chk : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
      [(10,0,0,0,3), (11,0,0,2,8), (12,0,5,7,17), (13,2,9,19,16), (14,3,9,7,9),
       (15,11,15,17,13), (16,9,16,12,11), (17,11,12,5,0), (18,12,6,4,2), (19,2,2,4,0),
       (20,9,2,1,2), (22,5,2,1,0), (24,4,0,0,0)]
    have hmap : chk.map Prod.fst = supp := by decide
    exact countP_eq_of_slice_table f0 chk rank2DiamCount
      (by decide) (by decide) (by decide) (by decide) (by decide) (hmap ▸ hd)
  · rw [countP_zero_all_slices f0 supp d hd (by decide) (by decide) (by decide) (by decide),
      rank2DiamCount_def]
    simp only [supp, List.mem_cons, List.not_mem_nil, or_false] at hd
    split <;> simp_all

private lemma extremal_cert_spec (m a1 a2 a3 a4 a5 : ℕ)
    (ht0 : (m, a1, a2, a3, a4, a5) ∈ feasibleCerts0) :
    m ∈ feasibleFlats ∧
      recordedModel m = ![0, (a1 : ℤ), (a2 : ℤ), (a3 : ℤ), (a4 : ℤ), (a5 : ℤ)] ∧
      IsPrimitiveAlphabet (recordedModel m) ∧ intZeroMask2 (recordedModel m) = m ∧
      minModelDiam 2 (fun i ↦ (recordedModel m i : ℝ)) = a5 := by
  have ht := feasibleCerts_mem_of_slice0 ht0
  have hmf : m ∈ feasibleFlats := by
    rw [feasibleFlats_def]; exact List.mem_map.mpr ⟨(m, a1, a2, a3, a4, a5), ht, rfl⟩
  have hrm : recordedModel m = ![0, (a1 : ℤ), (a2 : ℤ), (a3 : ℤ), (a4 : ℤ), (a5 : ℤ)] := by
    rw [recordedModel_def, recordedModelTuple_eq_of_mem ht]
  have hatt := recordedModel_attains_minModelDiam hmf
  exact ⟨hmf, hrm, hatt.1, hatt.2.1, hatt.2.2.2.trans (recordedDiam_eq_of_mem ht)⟩

/-- **All seven extremal profiles and models (`S-supp:models`, lines 1374–1393, 2191–2197)**:
the unique rank-`0` profile (`17`), the two rank-`1` maxima (`22`), and the four rank-`2` maxima
(`24`), together with their exact basis masks, primitive models, and attained `minModelDiam`. -/
theorem extremal_models_six_two :
    (recordedModel 0 = ![0, 1, 4, 10, 12, 17] ∧
      IsPrimitiveAlphabet (recordedModel 0) ∧ intZeroMask2 (recordedModel 0) = 0 ∧
      minModelDiam 2 (fun i ↦ (recordedModel 0 i : ℝ)) = 17) ∧
    (2 ^ 3 ∈ rank1Flats ∧ 2 ^ 3 = 8 ∧ recordedModel (2 ^ 3) = ![0, 11, 12, 15, 20, 22] ∧
      IsPrimitiveAlphabet (recordedModel (2 ^ 3)) ∧
      intZeroMask2 (recordedModel (2 ^ 3)) = 2 ^ 3 ∧
      minModelDiam 2 (fun i ↦ (recordedModel (2 ^ 3) i : ℝ)) = 22) ∧
    (2 ^ 9 ∈ rank1Flats ∧ 2 ^ 9 = 512 ∧ recordedModel (2 ^ 9) = ![0, 1, 4, 9, 11, 22] ∧
      IsPrimitiveAlphabet (recordedModel (2 ^ 9)) ∧
      intZeroMask2 (recordedModel (2 ^ 9)) = 2 ^ 9 ∧
      minModelDiam 2 (fun i ↦ (recordedModel (2 ^ 9) i : ℝ)) = 22) ∧
    (flatMask2 2 9 ∈ feasibleRank2Flats ∧ flatMask2 2 9 = 516 ∧
      recordedModel (flatMask2 2 9) = ![0, 6, 7, 10, 12, 24] ∧
      IsPrimitiveAlphabet (recordedModel (flatMask2 2 9)) ∧
      intZeroMask2 (recordedModel (flatMask2 2 9)) = flatMask2 2 9 ∧
      minModelDiam 2 (fun i ↦ (recordedModel (flatMask2 2 9) i : ℝ)) = 24) ∧
    (flatMask2 7 9 ∈ feasibleRank2Flats ∧ flatMask2 7 9 = 640 ∧
      recordedModel (flatMask2 7 9) = ![0, 1, 4, 6, 12, 24] ∧
      IsPrimitiveAlphabet (recordedModel (flatMask2 7 9)) ∧
      intZeroMask2 (recordedModel (flatMask2 7 9)) = flatMask2 7 9 ∧
      minModelDiam 2 (fun i ↦ (recordedModel (flatMask2 7 9) i : ℝ)) = 24) ∧
    (flatMask2 3 12 ∈ feasibleRank2Flats ∧ flatMask2 3 12 = 4104 ∧
      recordedModel (flatMask2 3 12) = ![0, 12, 18, 19, 22, 24] ∧
      IsPrimitiveAlphabet (recordedModel (flatMask2 3 12)) ∧
      intZeroMask2 (recordedModel (flatMask2 3 12)) = flatMask2 3 12 ∧
      minModelDiam 2 (fun i ↦ (recordedModel (flatMask2 3 12) i : ℝ)) = 24) ∧
    (flatMask2 3 15 ∈ feasibleRank2Flats ∧ flatMask2 3 15 = 32776 ∧
      recordedModel (flatMask2 3 15) = ![0, 12, 13, 16, 18, 24] ∧
      IsPrimitiveAlphabet (recordedModel (flatMask2 3 15)) ∧
      intZeroMask2 (recordedModel (flatMask2 3 15)) = flatMask2 3 15 ∧
      minModelDiam 2 (fun i ↦ (recordedModel (flatMask2 3 15) i : ℝ)) = 24) := by
  have e0 := extremal_cert_spec 0 1 4 10 12 17 (by decide)
  have e1 := extremal_cert_spec 8 11 12 15 20 22 (by decide)
  have e2 := extremal_cert_spec 512 1 4 9 11 22 (by decide)
  have e3 := extremal_cert_spec 516 6 7 10 12 24 (by decide)
  have e4 := extremal_cert_spec 640 1 4 6 12 24 (by decide)
  have e5 := extremal_cert_spec 4104 12 18 19 22 24 (by decide)
  have e6 := extremal_cert_spec 32776 12 13 16 18 24 (by decide)
  have hm3 : flatMask2 2 9 = 516 := by decide
  have hm4 : flatMask2 7 9 = 640 := by decide
  have hm5 : flatMask2 3 12 = 4104 := by decide
  have hm6 : flatMask2 3 15 = 32776 := by decide
  exact ⟨e0.2, ⟨by decide, rfl, (rfl : (2 ^ 3 : ℕ) = 8) ▸ e1.2⟩,
    ⟨by decide, rfl, (rfl : (2 ^ 9 : ℕ) = 512) ▸ e2.2⟩,
    ⟨hm3 ▸ mem_feasibleRank2Flats_iff.mpr ⟨e3.1, by decide, by decide⟩, hm3, hm3 ▸ e3.2⟩,
    ⟨hm4 ▸ mem_feasibleRank2Flats_iff.mpr ⟨e4.1, by decide, by decide⟩, hm4, hm4 ▸ e4.2⟩,
    ⟨hm5 ▸ mem_feasibleRank2Flats_iff.mpr ⟨e5.1, by decide, by decide⟩, hm5, hm5 ▸ e5.2⟩,
    ⟨hm6 ▸ mem_feasibleRank2Flats_iff.mpr ⟨e6.1, by decide, by decide⟩, hm6, hm6 ▸ e6.2⟩⟩

/-- **Proposition (`M-prop:six-classification` (2)–(3))**: complete finite classification of
rank-at-most-two flats at `q = 2`, `m = 6`, dual infeasibility certificates, primitive integer
models of diameter `≤ 24`, exact minimum diameters, and maxima `17, 22, 24`. -/
theorem six_classification_prop :
    (feasibleFlats.length = 342 ∧ rank1Flats.length = 35 ∧
      feasibleRank2Flats.length = 306 ∧ infeasibleFlats.length = 145 ∧
      List.Disjoint feasibleFlats infeasibleFlats ∧
      (∀ m, m ∈ allFlats ↔ m ∈ feasibleFlats ∨ m ∈ infeasibleFlats) ∧
      (∀ m ∈ infeasibleFlats, m ∈ rank2Flats)) ∧
    (∀ m ∈ allFlats,
      (∃ T : Fin 6 → ℝ, StrictMono T ∧ zeroProfile 2 T = flatZeroProfile m) ↔
        m ∈ feasibleFlats) ∧
    (∀ m ∈ infeasibleFlats, ∃ i j : Fin 35, ∃ c1 c2 : ℤ,
      i < j ∧ flatMask2 i j = m ∧ m.testBit i.val = true ∧ m.testBit j.val = true ∧
      (∀ k : Fin 5, 0 ≤ (c1 • sixGapRows i + c2 • sixGapRows j) k) ∧
      (∃ k : Fin 5, 0 < (c1 • sixGapRows i + c2 • sixGapRows j) k)) ∧
    (∀ m ∈ feasibleFlats,
      IsPrimitiveAlphabet (recordedModel m) ∧ intZeroMask2 (recordedModel m) = m ∧
      alphabetDiam (recordedModel m) = recordedDiam m ∧ recordedDiam m ≤ 24 ∧
      ∀ T : Fin 6 → ℝ, StrictMono T → zeroMask2 T = m →
        IsOrderModel 2 T (recordedModel m) ∧ minModelDiam 2 T = recordedDiam m) ∧
    (recordedDiam 0 = 17 ∧ (∀ m ∈ rank1Flats, recordedDiam m ≤ 22) ∧
      (∀ m ∈ feasibleRank2Flats, recordedDiam m ≤ 24)) :=
  ⟨⟨feasibleFlats_length, rank1Flats_length, feasibleRank2Flats_length, infeasibleFlats_length,
      feasible_disjoint_infeasible, mem_allFlats_iff_feasible_or_infeasible,
      infeasibleFlats_subset_rank2Flats⟩,
    fun _ hm ↦ exists_strictMono_zeroProfile_iff_mem_feasibleFlats hm,
    fun _ hm ↦ exists_dual_gap_cert_of_mem_infeasibleFlats hm,
    fun _ hm ↦ ⟨recordedModel_isPrimitiveAlphabet hm, intZeroMask2_recordedModel hm,
      alphabetDiam_recordedModel hm, recordedDiam_le_24 hm, fun _ hT hmask ↦
        ⟨isOrderModel_recordedModel_of_zeroMask2_eq hT hm hmask,
         minModelDiam_eq_recordedDiam hT hm hmask⟩⟩,
    ⟨rank0_recordedDiam.1, rank1_recordedDiam_max.1, rank2_recordedDiam_max.1⟩⟩

end MaximaDistributionAndExtremals

end Papers.arxiv_2609_08915
