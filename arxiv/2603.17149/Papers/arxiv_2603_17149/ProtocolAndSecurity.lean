module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Jaudou, Hélène Gasnier, Elias
   Boudjella, Marc Canève, Victoria Bloquert, Vasily Shenshin, Tilio Pilet, Sacha Gaucher, Soo
   Hyeon Kim, Philippe Gaborit, Gouenou Coatrieux, Matthieu Labousse, Anthony Genot, Yannick
   Rondelez, "Synchronized DNA sources for unconditionally secure cryptography",
   arXiv:2603.17149, https://arxiv.org/abs/2603.17149. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2603_17149.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index-Sifting Synchronization, Two-Copy Molecular Security, and Attack Detection

Formalization of the synchronization and molecular security mechanisms in `arXiv:2603.17149`:

- **Index-sifting synchronization & secrecy (`main.tex:108, 210, 212`)**: unique-index DNA pads
  `DnaPad`, deterministic payload/mask synchronization over a shared public index ordering, and
  zero payload leakage during sifting via `posteriorDist_eq_prior_of_outputIndist`.
- **Two-copy splitting & Attack Scenario 1 (`main.tex:106, 129, 135 Fig 3d, 138, 142`)**:
  tripartite exclusion `(Alice ∩ Bob) ∩ Eve = ∅` under stealing without replacement, general
  `c`-copy multi-party exclusion, and uncompromised UMI multiplicity classification (`m = 1` on
  shared keys, `m = 2` exclusively on unshared keys).
- **Attack Scenario 2 & Interference Index (`main.tex:129, 135-138, 191-193`)**: necessity of
  molecular amplification for tripartite leakage, exact binomial law for anomalous UMI
  multiplicity `m'_B ≥ 2` under `A`-copy PCR amplification and independent splitting (strictly
  positive iff `A ≥ 2`, equaling `1/4` for 1-cycle copy-and-replace), and algebraic/monotonicity
  properties of the Fig. 3f interference index.

## Main definitions

- `Papers.arxiv_2603_17149.DnaPad`, `Papers.arxiv_2603_17149.DnaPad.sift`,
  `Papers.arxiv_2603_17149.DnaPad.siftPayloads`.
- `Papers.arxiv_2603_17149.observedKeys`, `Papers.arxiv_2603_17149.sharedKeys`.
- `Papers.arxiv_2603_17149.coinPMF`, `Papers.arxiv_2603_17149.bobPostCount`,
  `Papers.arxiv_2603_17149.interferenceIndex`.

## Main results

- `Papers.arxiv_2603_17149.DnaPad.siftPayloads_mask_sync`,
  `Papers.arxiv_2603_17149.sift_transcript_zero_payload_leakage`.
- `Papers.arxiv_2603_17149.tripartite_shared_empty_of_two_copy_split`,
  `Papers.arxiv_2603_17149.shared_multiplicity_eq_one_of_two_copy`,
  `Papers.arxiv_2603_17149.card_shared_multiplicity_ge_two_eq_zero`.
- `Papers.arxiv_2603_17149.amplification_necessary_for_tripartite_leak`,
  `Papers.arxiv_2603_17149.prob_bobPostCount_ge_two`,
  `Papers.arxiv_2603_17149.prob_bobPostCount_ge_two_pos_iff`,
  `Papers.arxiv_2603_17149.oneCycle_copyAndReplace_anomalous_prob`.
- `Papers.arxiv_2603_17149.interferenceIndex_strictAnti_sharedHighMult`.
-/

public section

namespace Papers.arxiv_2603_17149

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Index-Sifting Synchronization and Zero Payload Leakage (`main.tex:108, 210, 212`) -/

/-- A sequenced, unique-index filtered DNA pad associating each retained index sequence to its
consensus payload (`main.tex:210`). -/
@[ext] structure DnaPad (ι π : Type*) where
  /-- Lookup table mapping an index sequence to its unique retained consensus payload, if any. -/
  lookup : ι → Option π

namespace DnaPad

variable {ι π : Type*}

/-- Predicate asserting that index `i` is present in `pad`. -/
def hasIndex (pad : DnaPad ι π) (i : ι) : Prop :=
  (pad.lookup i).isSome

/-- Sifting a pad along an ordered public index list `order` (`main.tex:108, 212`). -/
def sift (pad : DnaPad ι π) (order : List ι) : List (Option π) :=
  order.map pad.lookup

/-- Extracting the synchronized sequence of `M` payloads indexed by a public ordering `order`
consisting of indices present in `pad`. -/
def siftPayloads {M : ℕ} (pad : DnaPad ι π) (order : Fin M → ι)
    (hmem : ∀ m : Fin M, pad.hasIndex (order m)) : Fin M → π :=
  fun m ↦ (pad.lookup (order m)).get (hmem m)

/-- If Alice and Bob agree on payloads at every index in the public sifting list `order`, they
extract identical sifted payload lists. -/
theorem sift_sync (alice bob : DnaPad ι π) (order : List ι)
    (hagree : ∀ i ∈ order, alice.lookup i = bob.lookup i) :
    alice.sift order = bob.sift order := by
  exact List.map_congr_left hagree

/-- Synchronized `kPPD` binary mask equality (`main.tex:108, 212`): when Alice and Bob hold
consistent payloads on every index in the public ordering `order`, their assembled binary masks
are identical. -/
theorem siftPayloads_mask_sync {B M k : ℕ}
    (alice bob : DnaPad ι (DnaDomain B k)) (order : Fin M → ι)
    (hA : ∀ m : Fin M, alice.hasIndex (order m))
    (hB : ∀ m : Fin M, bob.hasIndex (order m))
    (hagree : ∀ m : Fin M, alice.lookup (order m) = bob.lookup (order m)) :
    assembleMaskBitVec (alice.siftPayloads order hA) =
      assembleMaskBitVec (bob.siftPayloads order hB) := by
  apply assembleMaskBitVec_eq_of_payloads_eq
  funext m
  have h1 : some (alice.siftPayloads order hA m) = alice.lookup (order m) :=
    Option.some_get (hA m)
  have h2 : some (bob.siftPayloads order hB m) = bob.lookup (order m) :=
    Option.some_get (hB m)
  exact Option.some.inj (h1.trans ((hagree m).trans h2.symm))

end DnaPad

/-- **Zero payload leakage during index sifting (`main.tex:108`)**: if the public sifting
transcript (Bob's index list and Alice's ordered intersection `O_r`) is generated independently of
the secret payloads, conditioning on any observable transcript leaves the payload prior completely
unchanged. -/
theorem sift_transcript_zero_payload_leakage {Payloads Transcript : Type*}
    (payloadPrior : PMF Payloads) (transcriptDist : PMF Transcript)
    (t : Transcript) (ht : t ∈ (payloadPrior.bind fun _ ↦ transcriptDist).support) :
    posteriorDist payloadPrior (fun _ ↦ transcriptDist) t ht = payloadPrior :=
  posteriorDist_eq_prior_of_outputIndist payloadPrior (fun _ ↦ transcriptDist) (fun _ _ ↦ rfl) t ht

/-! ### Two-Copy Molecular Splitting and Attack Scenario 1 (`main.tex:106, 129, 135, 138, 142`) -/

/-- Set of DNA keys observed by a party (having molecular copy count at least `1`). -/
def observedKeys {κ : Type*} (count : κ → ℕ) : Set κ :=
  {x | 1 ≤ count x}

/-- Set of DNA keys shared by Alice and Bob (present in at least one copy in both pads). -/
def sharedKeys {κ : Type*} (countA countB : κ → ℕ) : Set κ :=
  observedKeys countA ∩ observedKeys countB

/-- **Attack Scenario 1 — Tripartite exclusion (`main.tex:135 Fig 3d, 138, 142`)**: in a denatured
2-copy DNA pool partitioned without amplification among Alice, Bob, and Eve (`countA x + countB x
+ countE x ≤ 2`), the tripartite shared set `(Alice ∩ Bob) ∩ Eve` is strictly empty. -/
theorem tripartite_shared_empty_of_two_copy_split {κ : Type*}
    (countA countB countE : κ → ℕ)
    (htwo : ∀ x : κ, countA x + countB x + countE x ≤ 2) :
    sharedKeys countA countB ∩ observedKeys countE = ∅ := by
  ext x
  simp only [sharedKeys, observedKeys, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro ⟨hA, hB⟩ hE
  have hsum := htwo x
  omega

/-- Equivalent disjointness formulation of Scenario 1 tripartite exclusion: Eve's stolen subset is
disjoint from Alice and Bob's shared key set. -/
theorem disjoint_shared_eve_of_two_copy_split {κ : Type*}
    (countA countB countE : κ → ℕ)
    (htwo : ∀ x : κ, countA x + countB x + countE x ≤ 2) :
    Disjoint (sharedKeys countA countB) (observedKeys countE) :=
  Set.disjoint_iff_inter_eq_empty.mpr
    (tripartite_shared_empty_of_two_copy_split countA countB countE htwo)

/-- Generalized `c`-copy multi-party exclusion: when a key exists in at most `c` physical copies
partitioned among `r` parties without amplification, at most `c` parties can hold it. -/
theorem card_holding_parties_le_copyCount {κ : Type*} {r c : ℕ}
    (count : Fin r → κ → ℕ) (x : κ) (hbound : ∑ p : Fin r, count p x ≤ c) :
    (Finset.univ.filter fun p : Fin r ↦ 1 ≤ count p x).card ≤ c := by
  calc (Finset.univ.filter fun p : Fin r ↦ 1 ≤ count p x).card
      = ∑ _p ∈ Finset.univ.filter (fun p : Fin r ↦ 1 ≤ count p x), 1 := by simp
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin r ↦ 1 ≤ count p x), count p x := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        exact (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p : Fin r, count p x :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ c := hbound

/-- **Uncompromised 2-copy UMI multiplicity on shared keys (`main.tex:129`)**: under a 2-copy
partition without amplification, every shared key has exact UMI multiplicity `1` in both Alice's
and Bob's pads. -/
theorem shared_multiplicity_eq_one_of_two_copy {κ : Type*}
    (countA countB : κ → ℕ) (htwo : ∀ x : κ, countA x + countB x ≤ 2)
    {x : κ} (hx : x ∈ sharedKeys countA countB) :
    countA x = 1 ∧ countB x = 1 := by
  rcases hx with ⟨hA, hB⟩
  have hsum := htwo x
  simp only [observedKeys, Set.mem_ofPred_eq] at hA hB
  omega

/-- Under a 2-copy partition without amplification, any key with multiplicity `≥ 2` in Alice's pad
is absent from Bob's pad (strictly unshared; `main.tex:129`). -/
theorem unshared_of_multiplicity_ge_two_left {κ : Type*}
    (countA countB : κ → ℕ) (htwo : ∀ x : κ, countA x + countB x ≤ 2)
    {x : κ} (hA : 2 ≤ countA x) :
    countB x = 0 := by
  have hsum := htwo x
  omega

/-- Under a 2-copy partition without amplification, any key with multiplicity `≥ 2` in Bob's pad
is absent from Alice's pad (strictly unshared; `main.tex:129`). -/
theorem unshared_of_multiplicity_ge_two_right {κ : Type*}
    (countA countB : κ → ℕ) (htwo : ∀ x : κ, countA x + countB x ≤ 2)
    {x : κ} (hB : 2 ≤ countB x) :
    countA x = 0 := by
  have hsum := htwo x
  omega

/-- In an ideal uncompromised 2-copy split, zero shared keys have UMI multiplicity `≥ 2` in Bob's
pad (`main.tex:129, 135`). -/
theorem card_shared_multiplicity_ge_two_eq_zero {κ : Type*}
    (U : Finset κ) (countA countB : κ → ℕ) (htwo : ∀ x : κ, countA x + countB x ≤ 2) :
    (U.filter fun x ↦ 1 ≤ countA x ∧ 1 ≤ countB x ∧ 2 ≤ countB x).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  have hsum := htwo x
  omega

/-! ### Attack Scenario 2: Amplification Necessity, Binomial UMI Law, and Interference Index -/

/-- **Amplification necessity for Scenario 2 (`main.tex:129, 142`)**: if Alice holds at least one
copy from a 2-copy key (`countA x + countB₀ x ≤ 2`), then any attack leaving both Bob's
replacement pad (`countB' x ≥ 1`) and Eve (`countE x ≥ 1`) with key `x` strictly increases the
copy count beyond Bob's original share (`countB₀ x < countB' x + countE x`). -/
theorem amplification_necessary_for_tripartite_leak {κ : Type*}
    (countA countB₀ countB' countE : κ → ℕ)
    (htwo : ∀ x : κ, countA x + countB₀ x ≤ 2)
    {x : κ} (hA : 1 ≤ countA x) (hB' : 1 ≤ countB' x) (hE : 1 ≤ countE x) :
    countB₀ x < countB' x + countE x ∧ 2 ≤ countB' x + countE x := by
  have hsum := htwo x
  omega

/-- Bernoulli probability mass function on `Bool` returning `true` with probability `p ∈ [0, 1]`
and `false` with probability `1 - p`. -/
noncomputable def coinPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num)

/-- Real-valued probability that `coinPMF p` outputs `true`. -/
@[simp] theorem coinPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p hp0 hp1 true).toReal = p := by
  simp [coinPMF, ENNReal.toReal_ofReal hp0]

/-- Real-valued probability that `coinPMF p` outputs `false`. -/
@[simp] theorem coinPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [coinPMF, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

/-- Number of amplified copies of a key routed back into Bob's replacement pad out of `A` copies
produced by Eve's PCR amplification (`main.tex:135-138, 191-193`). -/
def bobPostCount {A : ℕ} (v : Fin A → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin A ↦ v i = true).card

private lemma toOuterMeasure_pred_toReal {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] :
    (μ.toOuterMeasure {a | P a}).toReal = ∑ a : α, if P a then (μ a).toReal else 0 := by
  rw [toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : P a <;> simp [h]

/-- Exact probability that Bob loses the key (`m'_B = 0`) when Eve amplifies his single strand to
`A` copies and returns each copy independently with probability `p`. -/
theorem prob_bobPostCount_eq_zero (A : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((iid (coinPMF p hp0 hp1) A).toOuterMeasure {v | bobPostCount v = 0}).toReal =
      (1 - p) ^ A := by
  rw [toOuterMeasure_pred_toReal]
  have hsingle :
      ∑ v : Fin A → Bool,
          (if bobPostCount v = 0 then (iid (coinPMF p hp0 hp1) A v).toReal else 0) =
        (iid (coinPMF p hp0 hp1) A (fun _ ↦ false)).toReal := by
    rw [Finset.sum_eq_single (fun _ : Fin A ↦ false)]
    · have h0 : bobPostCount (fun _ : Fin A ↦ false) = 0 := by simp [bobPostCount]
      simp [h0]
    · intro v _ hv
      have hne : bobPostCount v ≠ 0 := by
        intro h0
        apply hv
        ext i
        by_contra htrue
        have hti : v i = true := by cases hv' : v i <;> simp_all
        have hmem : i ∈ Finset.univ.filter (fun j : Fin A ↦ v j = true) := by simp [hti]
        have hpos : 0 < bobPostCount v := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsingle, iid_apply, ENNReal.toReal_prod]
  simp only [coinPMF_false_toReal p hp0 hp1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact probability that Bob receives a single copy (`m'_B = 1`) when Eve amplifies his single
strand to `A` copies and returns each copy independently with probability `p`. -/
theorem prob_bobPostCount_eq_one (A : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((iid (coinPMF p hp0 hp1) A).toOuterMeasure {v | bobPostCount v = 1}).toReal =
      (A : ℝ) * p * (1 - p) ^ (A - 1) := by
  rw [toOuterMeasure_pred_toReal, ← Finset.sum_filter]
  have hbij :
      ∑ v ∈ Finset.univ.filter (fun v : Fin A → Bool ↦ bobPostCount v = 1),
          (iid (coinPMF p hp0 hp1) A v).toReal =
        ∑ i : Fin A,
          (iid (coinPMF p hp0 hp1) A (fun j ↦ decide (j = i))).toReal := by
    refine Finset.sum_bij (fun v hv ↦ ?_) ?_ ?_ ?_ ?_
    · have h1 : (Finset.univ.filter fun j : Fin A ↦ v j = true).card = 1 :=
        (Finset.mem_filter.mp hv).2
      exact (Finset.card_eq_one.mp h1).choose
    · intro _ _
      exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ hchoose
      have h1 : (Finset.univ.filter fun j : Fin A ↦ v₁ j = true).card = 1 :=
        (Finset.mem_filter.mp hv₁).2
      have h2 : (Finset.univ.filter fun j : Fin A ↦ v₂ j = true).card = 1 :=
        (Finset.mem_filter.mp hv₂).2
      have hs1 := (Finset.card_eq_one.mp h1).choose_spec
      have hs2 := (Finset.card_eq_one.mp h2).choose_spec
      ext j
      have hm1 : v₁ j = true ↔ j = (Finset.card_eq_one.mp h1).choose := by
        simpa using (Finset.ext_iff.mp hs1 j)
      have hm2 : v₂ j = true ↔ j = (Finset.card_eq_one.mp h2).choose := by
        simpa using (Finset.ext_iff.mp hs2 j)
      rw [hchoose] at hm1
      have hiff : v₁ j = true ↔ v₂ j = true := hm1.trans hm2.symm
      cases hv1 : v₁ j <;> cases hv2 : v₂ j
      · rfl
      · exact absurd (hiff.mpr hv2) (by rw [hv1]; decide)
      · exact absurd (hiff.mp hv1) (by rw [hv2]; decide)
      · rfl
    · intro i _
      refine ⟨fun j ↦ decide (j = i), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold bobPostCount
        have hfilt : (Finset.univ.filter fun j : Fin A ↦ decide (j = i) = true) = {i} := by
          ext j
          simp
        rw [hfilt, Finset.card_singleton]
      · have h1 : (Finset.univ.filter fun j : Fin A ↦ decide (j = i) = true).card = 1 := by
          have hfilt : (Finset.univ.filter fun j : Fin A ↦ decide (j = i) = true) = {i} := by
            ext j
            simp
          rw [hfilt, Finset.card_singleton]
        have hs := (Finset.card_eq_one.mp h1).choose_spec
        have hmem : i ∈ ({(Finset.card_eq_one.mp h1).choose} : Finset (Fin A)) := by
          rw [← hs]
          simp
        exact (Finset.mem_singleton.mp hmem).symm
    · intro v hv
      have h1 : (Finset.univ.filter fun j : Fin A ↦ v j = true).card = 1 :=
        (Finset.mem_filter.mp hv).2
      have hs := (Finset.card_eq_one.mp h1).choose_spec
      have hv_eq : v = fun j : Fin A ↦ decide (j = (Finset.card_eq_one.mp h1).choose) := by
        ext j
        have hmj : v j = true ↔ j = (Finset.card_eq_one.mp h1).choose := by
          simpa using (Finset.ext_iff.mp hs j)
        by_cases hjeq : j = (Finset.card_eq_one.mp h1).choose
        · rw [hmj.mpr hjeq, decide_eq_true hjeq]
        · have hf : v j ≠ true := mt hmj.mp hjeq
          cases hvj : v j
          · simp [hjeq]
          · exact absurd hvj hf
      conv_lhs => rw [hv_eq]
  rw [hbij]
  have hterm : ∀ i : Fin A,
      (iid (coinPMF p hp0 hp1) A (fun j ↦ decide (j = i))).toReal =
        p * (1 - p) ^ (A - 1) := by
    intro i
    rw [iid_apply, ENNReal.toReal_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [decide_true, coinPMF_true_toReal]
    congr 1
    have herase :
        ∏ x ∈ Finset.univ.erase i, (coinPMF p hp0 hp1 (decide (x = i))).toReal =
          ∏ _x ∈ Finset.univ.erase i, (1 - p) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ i := (Finset.mem_erase.mp hx).1
      simp [hne, coinPMF_false_toReal p hp0 hp1]
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Exact anomalous UMI multiplicity probability (`m'_B ≥ 2`) under Attack Scenario 2
(`main.tex:129, 135-138`)**: when Eve amplifies Bob's single strand to `A` copies and returns
each copy independently with probability `p`, the probability that Bob observes `≥ 2` UMI copies
is `1 - (1 - p)^A - A p (1 - p)^(A - 1)`. -/
theorem prob_bobPostCount_ge_two (A : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((iid (coinPMF p hp0 hp1) A).toOuterMeasure {v | 2 ≤ bobPostCount v}).toReal =
      1 - (1 - p) ^ A - (A : ℝ) * p * (1 - p) ^ (A - 1) := by
  have hsum :
      ((iid (coinPMF p hp0 hp1) A).toOuterMeasure {v | bobPostCount v = 0}).toReal +
        ((iid (coinPMF p hp0 hp1) A).toOuterMeasure {v | bobPostCount v = 1}).toReal +
        ((iid (coinPMF p hp0 hp1) A).toOuterMeasure {v | 2 ≤ bobPostCount v}).toReal = 1 := by
    simp only [toOuterMeasure_pred_toReal, ← Finset.sum_add_distrib]
    have hpt :
        ∀ v : Fin A → Bool,
          (if bobPostCount v = 0 then (iid (coinPMF p hp0 hp1) A v).toReal else 0) +
            (if bobPostCount v = 1 then (iid (coinPMF p hp0 hp1) A v).toReal else 0) +
            (if 2 ≤ bobPostCount v then (iid (coinPMF p hp0 hp1) A v).toReal else 0) =
            (iid (coinPMF p hp0 hp1) A v).toReal := by
      intro v
      rcases lt_trichotomy (bobPostCount v) 1 with h0 | h1 | h2
      · have h0' : bobPostCount v = 0 := by omega
        simp [h0']
      · simp [h1]
      · have hge : 2 ≤ bobPostCount v := by omega
        have hne0 : bobPostCount v ≠ 0 := by omega
        have hne1 : bobPostCount v ≠ 1 := by omega
        simp [hge, hne0, hne1]
    simp_rw [hpt]
    have htot : ∑ v : Fin A → Bool, iid (coinPMF p hp0 hp1) A v = 1 := by
      simpa only [tsum_fintype] using (iid (coinPMF p hp0 hp1) A).tsum_coe
    rw [← ENNReal.toReal_sum (fun v _ ↦ PMF.apply_ne_top _ _), htot, ENNReal.toReal_one]
  rw [prob_bobPostCount_eq_zero A hp0 hp1, prob_bobPostCount_eq_one A hp0 hp1] at hsum
  linarith

/-- Without amplification (`A = 1`), the anomalous multiplicity event `m'_B ≥ 2` has probability
identically `0`. -/
theorem prob_bobPostCount_ge_two_eq_zero_of_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((iid (coinPMF p hp0 hp1) 1).toOuterMeasure {v | 2 ≤ bobPostCount v}).toReal = 0 := by
  rw [prob_bobPostCount_ge_two 1 hp0 hp1]
  norm_num

/-- **Sharp amplification detection threshold (`main.tex:129, 138`)**: for any non-trivial return
probability `0 < p ≤ 1`, Bob observes anomalous UMI multiplicity `m'_B ≥ 2` on a shared key with
strictly positive probability if and only if Eve amplified (`2 ≤ A`). -/
theorem prob_bobPostCount_ge_two_pos_iff (A : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < ((iid (coinPMF p hp0.le hp1) A).toOuterMeasure {v | 2 ≤ bobPostCount v}).toReal ↔
      2 ≤ A := by
  constructor
  · intro hpos
    by_contra hlt
    have hA : A = 0 ∨ A = 1 := by omega
    rcases hA with rfl | rfl
    · rw [prob_bobPostCount_ge_two 0 hp0.le hp1] at hpos
      norm_num at hpos
    · rw [prob_bobPostCount_ge_two_eq_zero_of_one hp0.le hp1] at hpos
      exact lt_irrefl 0 hpos
  · intro hA2
    rw [toOuterMeasure_pred_toReal]
    have hall : (2 : ℕ) ≤ bobPostCount (fun _ : Fin A ↦ true) := by
      simp [bobPostCount, hA2]
    have hterm_pos : 0 < (iid (coinPMF p hp0.le hp1) A (fun _ ↦ true)).toReal := by
      rw [iid_apply, ENNReal.toReal_prod]
      simp only [coinPMF_true_toReal p hp0.le hp1, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact pow_pos hp0 A
    have hle :
        (iid (coinPMF p hp0.le hp1) A (fun _ ↦ true)).toReal ≤
          ∑ v : Fin A → Bool,
            if 2 ≤ bobPostCount v then (iid (coinPMF p hp0.le hp1) A v).toReal else 0 := by
      calc (iid (coinPMF p hp0.le hp1) A (fun _ ↦ true)).toReal
          = if 2 ≤ bobPostCount (fun _ : Fin A ↦ true) then
              (iid (coinPMF p hp0.le hp1) A (fun _ ↦ true)).toReal else 0 := by simp [hall]
        _ ≤ ∑ v : Fin A → Bool,
              if 2 ≤ bobPostCount v then (iid (coinPMF p hp0.le hp1) A v).toReal else 0 := by
            refine Finset.single_le_sum
              (f := fun v : Fin A → Bool ↦
                if 2 ≤ bobPostCount v then (iid (coinPMF p hp0.le hp1) A v).toReal else 0)
              (fun v _ ↦ ?_) (Finset.mem_univ (fun _ : Fin A ↦ true))
            split_ifs
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
    exact lt_of_lt_of_le hterm_pos hle

/-- **1-cycle copy-and-replace signature (`main.tex:138, 191-193`)**: when Eve performs a single
PCR doubling (`A = 2`) and returns each copy with probability `1/2`, Bob observes anomalous
multiplicity `m'_B ≥ 2` with probability `1/4` and Eve shares a `m'_B = 1` key with probability
`1/2`. -/
theorem oneCycle_copyAndReplace_anomalous_prob :
    ((iid (coinPMF (1 / 2) (by norm_num) (by norm_num)) 2).toOuterMeasure
        {v | 2 ≤ bobPostCount v}).toReal = 1 / 4 ∧
      ((iid (coinPMF (1 / 2) (by norm_num) (by norm_num)) 2).toOuterMeasure
        {v | bobPostCount v = 1}).toReal = 1 / 2 := by
  constructor
  · rw [prob_bobPostCount_ge_two 2 (by norm_num) (by norm_num)]
    norm_num
  · rw [prob_bobPostCount_eq_one 2 (by norm_num) (by norm_num)]
    norm_num

/-! ### Interference Index (`main.tex:135 Fig 3f, 138`) -/

/-- The paper's Interference Index (`main.tex:135 Fig 3f`): ratio of normalized high-multiplicity
(`i ≥ 2`) cluster frequencies between unshared keys and shared keys,
`(∑_{i=2}^{M} N_unshared(i) / N_unshared(1)) / (∑_{i=2}^{M} N_shared(i) / N_shared(1))`. -/
noncomputable def interferenceIndex (unshared shared : ℕ → ℝ) (maxMult : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 2 maxMult, unshared i / unshared 1) /
    (∑ i ∈ Finset.Icc 2 maxMult, shared i / shared 1)

/-- Simplified ratio form of the Interference Index when single-UMI counts `N(1)` are nonzero. -/
theorem interferenceIndex_eq_ratio (unshared shared : ℕ → ℝ) (maxMult : ℕ)
    (hu1 : unshared 1 ≠ 0) (hs1 : shared 1 ≠ 0) :
    interferenceIndex unshared shared maxMult =
      ((∑ i ∈ Finset.Icc 2 maxMult, unshared i) * shared 1) /
        ((∑ i ∈ Finset.Icc 2 maxMult, shared i) * unshared 1) := by
  unfold interferenceIndex
  rw [← Finset.sum_div, ← Finset.sum_div]
  field_simp [hu1, hs1]

/-- Positivity of the Interference Index when baseline and high-multiplicity counts are positive. -/
theorem interferenceIndex_pos (unshared shared : ℕ → ℝ) (maxMult : ℕ)
    (hu1 : 0 < unshared 1) (hs1 : 0 < shared 1)
    (huHigh : 0 < ∑ i ∈ Finset.Icc 2 maxMult, unshared i)
    (hsHigh : 0 < ∑ i ∈ Finset.Icc 2 maxMult, shared i) :
    0 < interferenceIndex unshared shared maxMult := by
  rw [interferenceIndex_eq_ratio unshared shared maxMult hu1.ne' hs1.ne']
  positivity

/-- **Interference Index sensitivity to copy-and-replace amplification
(`main.tex:135 Fig 3f, 138`)**: holding the unshared UMI distribution and `shared(1) > 0` fixed,
strictly increasing the total high-multiplicity (`i ≥ 2`) count among shared keys strictly
decreases the Interference Index. -/
theorem interferenceIndex_strictAnti_sharedHighMult
    (unshared shared₁ shared₂ : ℕ → ℝ) (maxMult : ℕ)
    (hu1 : 0 < unshared 1) (hs1 : 0 < shared₁ 1) (heq1 : shared₂ 1 = shared₁ 1)
    (huHigh : 0 < ∑ i ∈ Finset.Icc 2 maxMult, unshared i)
    (hsHigh₁ : 0 < ∑ i ∈ Finset.Icc 2 maxMult, shared₁ i)
    (hinc : ∑ i ∈ Finset.Icc 2 maxMult, shared₁ i < ∑ i ∈ Finset.Icc 2 maxMult, shared₂ i) :
    interferenceIndex unshared shared₂ maxMult < interferenceIndex unshared shared₁ maxMult := by
  rw [interferenceIndex_eq_ratio unshared shared₂ maxMult hu1.ne' (heq1.symm ▸ hs1.ne'),
    interferenceIndex_eq_ratio unshared shared₁ maxMult hu1.ne' hs1.ne', heq1]
  have hnum : 0 < (∑ i ∈ Finset.Icc 2 maxMult, unshared i) * shared₁ 1 := mul_pos huHigh hs1
  have hden₁ : 0 < (∑ i ∈ Finset.Icc 2 maxMult, shared₁ i) * unshared 1 := mul_pos hsHigh₁ hu1
  have hden_lt :
      (∑ i ∈ Finset.Icc 2 maxMult, shared₁ i) * unshared 1 <
        (∑ i ∈ Finset.Icc 2 maxMult, shared₂ i) * unshared 1 :=
    mul_lt_mul_of_pos_right hinc hu1
  exact div_lt_div_of_pos_left hnum hden₁ hden_lt

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete 4-key denatured DNA pool witness for Scenario 1 tripartite exclusion and Scenario 2
interference-index drop (keys `0` shared by Alice & Bob, `1` Alice-only with 2 copies, `2`
Bob-only stolen by Eve with 1 copy each, `3` Eve-only with 2 copies). -/
theorem molecularSecurity_nonvacuity_witness :
    let countA : Fin 4 → ℕ := ![1, 2, 0, 0]
    let countB : Fin 4 → ℕ := ![1, 0, 1, 0]
    let countE : Fin 4 → ℕ := ![0, 0, 1, 2]
    (sharedKeys countA countB ∩ observedKeys countE = ∅) ∧
      (0 ∈ sharedKeys countA countB ∧ countA 0 = 1 ∧ countB 0 = 1) ∧
      (interferenceIndex (fun i ↦ if i = 1 then 100 else if i = 2 then 50 else 0)
          (fun i ↦ if i = 1 then 100 else if i = 2 then 25 else 0) 3 <
        interferenceIndex (fun i ↦ if i = 1 then 100 else if i = 2 then 50 else 0)
          (fun i ↦ if i = 1 then 100 else if i = 2 then 5 else 0) 3) := by
  refine ⟨?_, ?_, ?_⟩
  · apply tripartite_shared_empty_of_two_copy_split
    intro x
    fin_cases x <;> decide
  · refine ⟨⟨by simp [observedKeys], by simp [observedKeys]⟩, rfl, rfl⟩
  · apply interferenceIndex_strictAnti_sharedHighMult
    · norm_num
    · norm_num
    · norm_num
    · norm_num [Finset.sum_Icc_succ_top]
    · norm_num [Finset.sum_Icc_succ_top]
    · norm_num [Finset.sum_Icc_succ_top]

end Papers.arxiv_2603_17149
