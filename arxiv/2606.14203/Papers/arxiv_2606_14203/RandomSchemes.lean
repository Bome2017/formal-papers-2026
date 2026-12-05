module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "Practical
   Low-Weight Codes for Energy-Efficient Bus Encoding", arXiv:2606.14203 (v1),
   https://arxiv.org/abs/2606.14203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14203.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pure Random and Random & Inversion Bus-Encoding Schemes

Exact round-trip invertibility, candidate Hamming distance distributions, and closed-form average
bit-flip expressions for the Pure Random (PR) and Random & Inversion (RI) bus-encoding schemes.

## Main declarations

- `PRCodebook`, `prCandidate`, `prEncode`, `prDecode`: Pure Random codebook, candidate generator,
  minimum-distance encoder, and decoder.
- `prDecode_prEncode`: exact round-trip invertibility of the Pure Random scheme.
- `pr_candidate_dist_pmf`: binomial distance distribution $\binom{k}{d} 2^{-k}$ of each PR
  candidate's data portion over a uniform random codebook.
- `card_index_hammingDist_eq`: count $\binom{b}{w}$ of $b$-bit index words at Hamming distance $w$
  from a fixed $b$-bit word.
- `dPR`, `expectedDist_prEncode_eq_dPR`, `expectedDist_prEncode_avg_eq_dPR`: exact expected
  Hamming distance $D_{\mathrm{PR}}(k, b)$ of the Pure Random scheme.
- `dPRApprox`, `expectedDist_iidUniform_eq_dPRApprox`: i.i.d. uniform $(k + b)$-bit approximation
  for the Pure Random scheme.
- `RICodebook`, `riCandidatePos`, `riCandidateNeg`, `riEncode`, `riDecode`, `riDecode_riEncode`:
  Random & Inversion codebook, positive and complemented candidates, encoder, decoder, and exact
  round-trip invertibility.
- `riEffectiveDist`, `riEffectivePMF`, `ri_effective_dist_pmf`: folded binomial PMF of the
  effective distance $\min(D + w, k + 1 - D + w)$ derived via Pascal's identity.
- `dRI`, `expectedDist_riEncode_eq_dRI`, `expectedDist_riEncode_avg_eq_dRI`: exact expected
  Hamming distance $D_{\mathrm{RI}}(k, b)$ of the Random & Inversion scheme.

## Source correspondence

- Pure Random scheme in `submittedICC2026Final.tex`, Section III-B (`subsec:PureRnd`, `eq:xjiPR`,
  `eq:xjargmin`, `eq:PdistGivenk`, `eq:DPR`, `eq:DPRApprox`).
- Random & Inversion scheme in `submittedICC2026Final.tex`, Section III-C (`subsec:RndInv`,
  `eq:DRIa`, `eq:DRIb`, `eq:DRI`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14203

/-! ### Auxiliary Combinatorial & Probability Helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma word_add_self {n : ℕ} (y : Word n) : y + y = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (y i)

private lemma add_add_cancel_word {n : ℕ} (u z : Word n) : u + (u + z) = z := by
  rw [← add_assoc, word_add_self, zero_add]

private lemma card_filter_mem_biUnion {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (S : Finset β) (c : β → ℕ)
    (hfiber : ∀ d ∈ S, (Finset.univ.filter (fun x : α ↦ f x = d)).card = c d) :
    (Finset.univ.filter (fun x : α ↦ f x ∈ S)).card = ∑ d ∈ S, c d := by
  classical
  have hdecomp :
      Finset.univ.filter (fun x : α ↦ f x ∈ S) =
      S.biUnion (fun d ↦ Finset.univ.filter (fun x : α ↦ f x = d)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨d, hd, hEq⟩ ↦ hEq ▸ hd⟩
  rw [hdecomp, Finset.card_biUnion]
  · exact Finset.sum_congr rfl hfiber
  · intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

private lemma card_word_filter_add_hammingDist_eq {k : ℕ} (u y : Word k) (d : ℕ) :
    (Finset.univ.filter (fun r : Word k ↦ hammingDist (u + r) y = d)).card = k.choose d := by
  have hbij :
      (Finset.univ.filter (fun r : Word k ↦ hammingDist (u + r) y = d)).card =
      (Finset.univ.filter (fun z : Word k ↦ hammingDist z y = d)).card := by
    refine Finset.card_bij (fun r _ ↦ u + r) ?_ ?_ ?_
    · intro r hr
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hr
    · intro r₁ _ r₂ _ hEq
      exact add_left_cancel hEq
    · intro z hz
      refine ⟨u + z, ?_, add_add_cancel_word u z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rwa [add_add_cancel_word]
  rw [hbij, card_hammingDist_eq]

private lemma card_word_filter_add_hammingDist_mem {k : ℕ} (u y : Word k) (S : Finset ℕ) :
    (Finset.univ.filter (fun r : Word k ↦ hammingDist (u + r) y ∈ S)).card =
      ∑ d ∈ S, k.choose d :=
  card_filter_mem_biUnion (fun r : Word k ↦ hammingDist (u + r) y) S (fun d ↦ k.choose d)
    (fun d _ ↦ card_word_filter_add_hammingDist_eq u y d)

private lemma card_word_filter_hammingDist_gt {n m : ℕ} (y : Word n) :
    (Finset.univ.filter (fun x : Word n ↦ m < hammingDist x y)).card =
      ∑ l ∈ Finset.Icc (m + 1) n, n.choose l := by
  have hflt :
      Finset.univ.filter (fun x : Word n ↦ m < hammingDist x y) =
      Finset.univ.filter (fun x : Word n ↦ hammingDist x y ∈ Finset.Icc (m + 1) n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    have hle : hammingDist x y ≤ n :=
      hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
    omega
  rw [hflt]
  exact card_filter_mem_biUnion (fun x : Word n ↦ hammingDist x y) (Finset.Icc (m + 1) n)
    (fun l ↦ n.choose l) (fun l _ ↦ card_hammingDist_eq y l)

private lemma prod_fiber_const {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : Finset α)
    (f : ι → α) (g : α → ℝ) (hmap : ∀ i ∈ s, f i ∈ t) :
    (∏ i ∈ s, g (f i)) = ∏ a ∈ t, (g a) ^ (s.filter (fun i ↦ f i = a)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to hmap]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hcongr : (∏ i ∈ s.filter (fun i ↦ f i = a), g (f i)) =
      ∏ _i ∈ s.filter (fun i ↦ f i = a), g a := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.prod_const]

private lemma expected_nat_eq_sum_tail_prob {α : Type*} [Fintype α] (g : α → ℕ) (M : ℕ)
    (hg : ∀ a : α, g a ≤ M) :
    ((∑ a : α, (g a : ℝ)) / (Fintype.card α : ℝ)) =
      ∑ m ∈ Finset.range M,
        ((Finset.univ.filter (fun a : α ↦ m < g a)).card : ℝ) / (Fintype.card α : ℝ) := by
  have h1 :
      (∑ a : α, (g a : ℝ)) =
        ∑ a : α, ∑ m ∈ Finset.range M, (if m < g a then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (sum_tail_indicator (hg a)).symm
  rw [h1, Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_boole, ← div_eq_mul_inv]

private lemma avg_codebook_state_data {α : Type*} [Fintype α] [Nonempty α] (k b : ℕ)
    (f : α → Word (k + b) → Word k → ℝ) (d : ℝ)
    (hf : ∀ xPrev : Word (k + b), ∀ u : Word k,
      ((∑ C : α, f C xPrev u) / (Fintype.card α : ℝ)) = d) :
    ((∑ C : α, ∑ xPrev : Word (k + b), ∑ u : Word k, f C xPrev u) /
      ((Fintype.card α : ℝ) *
        (Fintype.card (Word (k + b)) : ℝ) * (Fintype.card (Word k) : ℝ))) = d := by
  have hcomm :
      (∑ C : α, ∑ xPrev : Word (k + b), ∑ u : Word k, f C xPrev u) =
      ∑ xPrev : Word (k + b), ∑ u : Word k, ∑ C : α, f C xPrev u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
    rw [Finset.sum_comm]
  have hc1 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc2 : (Fintype.card (Word (k + b)) : ℝ) ≠ 0 := by rw [card_word]; positivity
  have hc3 : (Fintype.card (Word k) : ℝ) ≠ 0 := by rw [card_word]; positivity
  have hinner :
      (∑ xPrev : Word (k + b), ∑ u : Word k, ∑ C : α, f C xPrev u) =
      ∑ _xPrev : Word (k + b), ∑ _u : Word k, (Fintype.card α : ℝ) * d := by
    refine Finset.sum_congr rfl fun xPrev _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    exact ((div_eq_iff hc1).mp (hf xPrev u)).trans (mul_comm _ _)
  rw [hcomm, hinner, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp

/-! ### Pure Random (PR) Scheme -/

/-- Pure Random codebook storing $2^b$ random $k$-bit words. -/
abbrev PRCodebook (k b : ℕ) := Fin (2 ^ b) → Word k

theorem PRCodebook_def (k b : ℕ) : PRCodebook k b = (Fin (2 ^ b) → Word k) := rfl

/-- The $i$-th candidate $(k + b)$-bit codeword $\mathbf{x}_j^{(i)} = (\mathbf{u} \oplus
\mathbf{r}^{(i)}) \,\|\, \mathbf{a}^{(i)}$ in the Pure Random scheme. -/
def prCandidate {k b : ℕ} (C : PRCodebook k b) (u : Word k) (i : Fin (2 ^ b)) : Word (k + b) :=
  appendWord (u + C i) (natToWord b i)

theorem prCandidate_def {k b : ℕ} (C : PRCodebook k b) (u : Word k) (i : Fin (2 ^ b)) :
    prCandidate C u i = appendWord (u + C i) (natToWord b i) := by
  unfold prCandidate
  rfl

/-- Index $i \in \mathrm{Fin}(2^b)$ achieving minimum Hamming distance to `xPrev` in the Pure
Random scheme. -/
noncomputable def prBestIdx {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b))
    (u : Word k) : Fin (2 ^ b) :=
  Classical.choose (Finset.univ.exists_min_image
    (fun i : Fin (2 ^ b) ↦ hammingDist (prCandidate C u i) xPrev)
    ⟨⟨0, Nat.two_pow_pos b⟩, Finset.mem_univ _⟩)

private lemma prBestIdx_spec {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b)) (u : Word k)
    (i : Fin (2 ^ b)) :
    hammingDist (prCandidate C u (prBestIdx C xPrev u)) xPrev ≤
      hammingDist (prCandidate C u i) xPrev :=
  (Classical.choose_spec (Finset.univ.exists_min_image
    (fun j : Fin (2 ^ b) ↦ hammingDist (prCandidate C u j) xPrev)
    ⟨⟨0, Nat.two_pow_pos b⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)

/-- Pure Random encoder selecting the candidate minimizing Hamming distance to `xPrev`. -/
noncomputable def prEncode {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b))
    (u : Word k) : Word (k + b) :=
  prCandidate C u (prBestIdx C xPrev u)

theorem prEncode_def {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b)) (u : Word k) :
    prEncode C xPrev u = prCandidate C u (prBestIdx C xPrev u) := by
  unfold prEncode
  rfl

theorem exists_prEncode_eq_candidate {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b))
    (u : Word k) :
    ∃ i : Fin (2 ^ b), prEncode C xPrev u = prCandidate C u i :=
  ⟨prBestIdx C xPrev u, rfl⟩

theorem prEncode_le_candidate {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b))
    (u : Word k) (i : Fin (2 ^ b)) :
    hammingDist (prEncode C xPrev u) xPrev ≤ hammingDist (prCandidate C u i) xPrev :=
  prBestIdx_spec C xPrev u i

theorem lt_hammingDist_prEncode_iff {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b))
    (u : Word k) (m : ℕ) :
    m < hammingDist (prEncode C xPrev u) xPrev ↔
      ∀ i : Fin (2 ^ b), m < hammingDist (prCandidate C u i) xPrev := by
  constructor
  · intro hm i
    exact lt_of_lt_of_le hm (prEncode_le_candidate C xPrev u i)
  · intro hall
    exact hall (prBestIdx C xPrev u)

theorem hammingDist_prEncode_le {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b))
    (u : Word k) :
    hammingDist (prEncode C xPrev u) xPrev ≤ k := by
  let i₀ : Fin (2 ^ b) := wordToNat (splitRight xPrev)
  have hle := prEncode_le_candidate C xPrev u i₀
  have hdist :
      hammingDist (prCandidate C u i₀) xPrev =
        hammingDist (u + C i₀) (splitLeft xPrev) := by
    rw [prCandidate_def]
    conv_lhs => rw [← appendWord_split xPrev]
    rw [hammingDist_appendWord]
    simp [i₀]
  have hk : hammingDist (u + C i₀) (splitLeft xPrev) ≤ k :=
    hammingDist_le_card_fintype.trans_eq (Fintype.card_fin k)
  omega

/-- Pure Random decoder recovering the $k$-bit data word from the $b$-bit index suffix. -/
def prDecode {k b : ℕ} (C : PRCodebook k b) (x : Word (k + b)) : Word k :=
  splitLeft x + C (wordToNat (splitRight x))

theorem prDecode_def {k b : ℕ} (C : PRCodebook k b) (x : Word (k + b)) :
    prDecode C x = splitLeft x + C (wordToNat (splitRight x)) := by
  unfold prDecode
  rfl

/-- Exact round-trip invertibility of the Pure Random encoder and decoder. -/
theorem prDecode_prEncode {k b : ℕ} (C : PRCodebook k b) (xPrev : Word (k + b)) (u : Word k) :
    prDecode C (prEncode C xPrev u) = u := by
  rcases exists_prEncode_eq_candidate C xPrev u with ⟨i, hi⟩
  rw [hi, prDecode_def, prCandidate_def, splitLeft_appendWord, splitRight_appendWord,
    wordToNat_natToWord, add_assoc, word_add_self, add_zero]

/-- Candidate data-part distance distribution $\binom{k}{d} 2^{-k}$ under a uniform PR codebook. -/
theorem pr_candidate_dist_pmf (k b : ℕ) (xPrev : Word (k + b)) (u : Word k)
    (i : Fin (2 ^ b)) (d : ℕ) :
    ((Finset.univ.filter (fun C : PRCodebook k b ↦
      hammingDist (u + C i) (splitLeft xPrev) = d)).card : ℝ) /
      (Fintype.card (PRCodebook k b) : ℝ) = (k.choose d : ℝ) / (2 : ℝ) ^ k := by
  let S : Fin (2 ^ b) → Finset (Word k) := fun j ↦
    if j = i then Finset.univ.filter (fun r : Word k ↦ hammingDist (u + r) (splitLeft xPrev) = d)
    else Finset.univ
  have hflt :
      Finset.univ.filter (fun C : PRCodebook k b ↦ hammingDist (u + C i) (splitLeft xPrev) = d) =
        Fintype.piFinset S := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro h j
      split_ifs with hj
      · subst hj
        simpa using h
      · exact Finset.mem_univ _
    · intro hall
      have hi := hall i
      simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
  rw [hflt, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, card_word]
  have hprod :
      (∏ j : Fin (2 ^ b), (S j).card) = k.choose d * (2 ^ k) ^ (2 ^ b - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hSi : (S i).card = k.choose d := by
      simp only [S, ↓reduceIte]
      exact card_word_filter_add_hammingDist_eq u (splitLeft xPrev) d
    have hrest :
        (∏ j ∈ Finset.univ.erase i, (S j).card) = (2 ^ k) ^ (2 ^ b - 1) := by
      have hcongr :
          (∏ j ∈ Finset.univ.erase i, (S j).card) = ∏ _j ∈ Finset.univ.erase i, (2 ^ k) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        simp [S, hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [hSi, hrest]
  have hpow : (2 ^ k) ^ (2 ^ b) = 2 ^ k * (2 ^ k) ^ (2 ^ b - 1) := by
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  rw [hprod, hpow]
  push_cast
  have hne0 : ((2 : ℝ) ^ k) ^ (2 ^ b - 1) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hne0

/-- Number of $b$-bit indices whose binary representation is at Hamming distance $w$ from `yIdx`.
-/
theorem card_index_hammingDist_eq (b : ℕ) (yIdx : Word b) (w : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 ^ b) ↦ hammingDist (natToWord b i) yIdx = w)).card =
      b.choose w := by
  have hbij :
      (Finset.univ.filter (fun i : Fin (2 ^ b) ↦ hammingDist (natToWord b i) yIdx = w)).card =
      (Finset.univ.filter (fun a : Word b ↦ hammingDist a yIdx = w)).card := by
    refine Finset.card_bij (fun i _ ↦ natToWord b i) ?_ ?_ ?_
    · intro i hi
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
    · intro i₁ _ i₂ _ hEq
      have h := congrArg wordToNat hEq
      simpa only [wordToNat_natToWord] using h
    · intro a ha
      refine ⟨wordToNat a, ?_, natToWord_wordToNat a⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, natToWord_wordToNat] using ha
  rw [hbij, card_hammingDist_eq]

/-- Closed-form expected bit-flip distance $D_{\mathrm{PR}}(k, b)$ of the Pure Random scheme. -/
noncomputable def dPR (k b : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k,
    ∏ w ∈ Finset.range (b + 1),
      (∑ l ∈ Finset.Icc (m + 1 - w) k, (k.choose l : ℝ) / (2 : ℝ) ^ k) ^ (b.choose w)

theorem dPR_def (k b : ℕ) :
    dPR k b =
      ∑ m ∈ Finset.range k,
        ∏ w ∈ Finset.range (b + 1),
          (∑ l ∈ Finset.Icc (m + 1 - w) k, (k.choose l : ℝ) / (2 : ℝ) ^ k) ^ (b.choose w) := by
  unfold dPR
  rfl

/-- Exact expected Hamming distance of `prEncode` over uniform `C : PRCodebook k b` equals
`dPR k b`. -/
theorem expectedDist_prEncode_eq_dPR (k b : ℕ) (xPrev : Word (k + b)) (u : Word k) :
    ((∑ C : PRCodebook k b, (hammingDist (prEncode C xPrev u) xPrev : ℝ)) /
      (Fintype.card (PRCodebook k b) : ℝ)) = dPR k b := by
  rw [expected_nat_eq_sum_tail_prob
    (fun C : PRCodebook k b ↦ hammingDist (prEncode C xPrev u) xPrev)
    k (fun C ↦ hammingDist_prEncode_le C xPrev u), dPR_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let wIdx : Fin (2 ^ b) → ℕ := fun i ↦ hammingDist (natToWord b i) (splitRight xPrev)
  let S : Fin (2 ^ b) → Finset (Word k) := fun i ↦
    Finset.univ.filter (fun r : Word k ↦
      hammingDist (u + r) (splitLeft xPrev) ∈ Finset.Icc (m + 1 - wIdx i) k)
  have hflt :
      Finset.univ.filter (fun C : PRCodebook k b ↦ m < hammingDist (prEncode C xPrev u) xPrev) =
        Fintype.piFinset S := by
    ext C
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, lt_hammingDist_prEncode_iff]
    refine forall_congr' fun i ↦ ?_
    have hdist :
        hammingDist (prCandidate C u i) xPrev =
          hammingDist (u + C i) (splitLeft xPrev) + wIdx i := by
      rw [prCandidate_def]
      conv_lhs => rw [← appendWord_split xPrev]
      rw [hammingDist_appendWord]
    have hle : hammingDist (u + C i) (splitLeft xPrev) ≤ k :=
      hammingDist_le_card_fintype.trans_eq (Fintype.card_fin k)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, hdist]
    omega
  rw [hflt, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, card_word]
  have hden :
      (((2 ^ k) ^ (2 ^ b) : ℕ) : ℝ) = ∏ _i : Fin (2 ^ b), (2 : ℝ) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  rw [hden, Nat.cast_prod, ← Finset.prod_div_distrib]
  have hterm :
      (∏ i : Fin (2 ^ b), ((S i).card : ℝ) / (2 : ℝ) ^ k) =
        ∏ i : Fin (2 ^ b),
          (∑ l ∈ Finset.Icc (m + 1 - wIdx i) k, (k.choose l : ℝ) / (2 : ℝ) ^ k) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hSi :
        ((S i).card : ℝ) = ∑ l ∈ Finset.Icc (m + 1 - wIdx i) k, (k.choose l : ℝ) := by
      exact_mod_cast card_word_filter_add_hammingDist_mem u (splitLeft xPrev)
        (Finset.Icc (m + 1 - wIdx i) k)
    rw [hSi, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← div_eq_mul_inv]
  rw [hterm]
  have hmap : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ b))), wIdx i ∈ Finset.range (b + 1) := by
    intro i _
    rw [Finset.mem_range]
    have hw : wIdx i ≤ b := hammingDist_le_card_fintype.trans_eq (Fintype.card_fin b)
    omega
  rw [prod_fiber_const Finset.univ (Finset.range (b + 1)) wIdx
    (fun w ↦ ∑ l ∈ Finset.Icc (m + 1 - w) k, (k.choose l : ℝ) / (2 : ℝ) ^ k) hmap]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [card_index_hammingDist_eq b (splitRight xPrev) w]

/-- Exact expected Hamming distance of `prEncode` averaged uniformly over codebooks, previous
bus states, and data words equals `dPR k b`. -/
theorem expectedDist_prEncode_avg_eq_dPR (k b : ℕ) :
    ((∑ C : PRCodebook k b, ∑ xPrev : Word (k + b), ∑ u : Word k,
      (hammingDist (prEncode C xPrev u) xPrev : ℝ)) /
      ((Fintype.card (PRCodebook k b) : ℝ) *
        (Fintype.card (Word (k + b)) : ℝ) * (Fintype.card (Word k) : ℝ))) = dPR k b :=
  avg_codebook_state_data k b
    (fun C xPrev u ↦ (hammingDist (prEncode C xPrev u) xPrev : ℝ)) (dPR k b)
    (expectedDist_prEncode_eq_dPR k b)

/-- Independent uniform $(k + b)$-bit approximation $D_{\mathrm{PR}}(k, b) \approx
\sum_{m=0}^{n-1} \left[\sum_{\ell = m+1}^n \binom{n}{\ell} 2^{-n}\right]^{2^b}$ with $n = k + b$.
-/
noncomputable def dPRApprox (k b : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + b),
    (∑ l ∈ Finset.Icc (m + 1) (k + b), ((k + b).choose l : ℝ) / (2 : ℝ) ^ (k + b)) ^ (2 ^ b)

theorem dPRApprox_def (k b : ℕ) :
    dPRApprox k b =
      ∑ m ∈ Finset.range (k + b),
        (∑ l ∈ Finset.Icc (m + 1) (k + b), ((k + b).choose l : ℝ) / (2 : ℝ) ^ (k + b)) ^
          (2 ^ b) := by
  unfold dPRApprox
  rfl

/-- Expected minimum Hamming distance of $2^b$ i.i.d. uniform $(k + b)$-bit candidates equals
`dPRApprox k b`. -/
theorem expectedDist_iidUniform_eq_dPRApprox (k b : ℕ) (xPrev : Word (k + b)) :
    ((∑ X : Fin (2 ^ b) → Word (k + b),
      (Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (2 ^ b) ↦ hammingDist (X i) xPrev) : ℝ)) /
      (Fintype.card (Fin (2 ^ b) → Word (k + b)) : ℝ)) = dPRApprox k b := by
  let minD : (Fin (2 ^ b) → Word (k + b)) → ℕ := fun X ↦
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (2 ^ b) ↦ hammingDist (X i) xPrev)
  have hmin_le : ∀ X, minD X ≤ k + b := by
    intro X
    let i₀ : Fin (2 ^ b) := ⟨0, Nat.two_pow_pos b⟩
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
      (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin (k + b)))
  have hcast :
      (∑ X : Fin (2 ^ b) → Word (k + b),
        (Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (2 ^ b) ↦ hammingDist (X i) xPrev) : ℝ)) =
        ∑ X : Fin (2 ^ b) → Word (k + b), (minD X : ℝ) := by
    refine Finset.sum_congr rfl fun X _ ↦ le_antisymm ?_ ?_
    · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : Fin (2 ^ b) ↦ hammingDist (X i) xPrev) with ⟨i, _, hi⟩
      rw [show (minD X : ℝ) = (hammingDist (X i) xPrev : ℝ) by exact_mod_cast hi]
      exact Finset.inf'_le (fun j : Fin (2 ^ b) ↦ (hammingDist (X j) xPrev : ℝ))
        (Finset.mem_univ i)
    · exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
        Nat.cast_le.mpr (Finset.inf'_le _ (Finset.mem_univ i))
  rw [hcast, expected_nat_eq_sum_tail_prob minD (k + b) hmin_le, dPRApprox_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let S : Fin (2 ^ b) → Finset (Word (k + b)) := fun _ ↦
    Finset.univ.filter (fun x : Word (k + b) ↦ m < hammingDist x xPrev)
  have hflt : Finset.univ.filter (fun X ↦ m < minD X) = Fintype.piFinset S := by
    ext X
    simp [minD, Finset.lt_inf'_iff, Fintype.mem_piFinset, S]
  rw [hflt, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, card_word]
  have hprod :
      (∏ _i : Fin (2 ^ b), (S _i).card) =
        (∑ l ∈ Finset.Icc (m + 1) (k + b), (k + b).choose l) ^ (2 ^ b) := by
    have hcongr :
        (∏ i : Fin (2 ^ b), (S i).card) =
          ∏ _i : Fin (2 ^ b), (∑ l ∈ Finset.Icc (m + 1) (k + b), (k + b).choose l) := by
      refine Finset.prod_congr rfl fun _ _ ↦ ?_
      exact card_word_filter_hammingDist_gt xPrev
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  push_cast
  rw [← div_pow, div_eq_mul_inv, Finset.sum_mul]
  congr 1

/-! ### Random & Inversion (RI) Scheme -/

/-- Random & Inversion codebook storing $2^{b-1}$ random $k$-bit words (paired with their bitwise
complements). -/
abbrev RICodebook (k b : ℕ) := Fin (2 ^ (b - 1)) → Word k

theorem RICodebook_def (k b : ℕ) : RICodebook k b = (Fin (2 ^ (b - 1)) → Word k) := rfl

private def liftRedundancy {b : ℕ} (hb : 1 ≤ b) (yIdx : Word b) : Word ((b - 1) + 1) :=
  fun j ↦ yIdx (j.cast (Nat.sub_add_cancel hb))

private def unliftRedundancy {b : ℕ} (hb : 1 ≤ b) (z : Word ((b - 1) + 1)) : Word b :=
  fun j ↦ z (j.cast (Nat.sub_add_cancel hb).symm)

private lemma lift_unliftRedundancy {b : ℕ} (hb : 1 ≤ b) (z : Word ((b - 1) + 1)) :
    liftRedundancy hb (unliftRedundancy hb z) = z := by
  ext j
  simp [liftRedundancy, unliftRedundancy]

private lemma unlift_liftRedundancy {b : ℕ} (hb : 1 ≤ b) (yIdx : Word b) :
    unliftRedundancy hb (liftRedundancy hb yIdx) = yIdx := by
  ext j
  simp [liftRedundancy, unliftRedundancy]

private lemma hammingDist_unliftRedundancy {b : ℕ} (hb : 1 ≤ b)
    (z : Word ((b - 1) + 1)) (yIdx : Word b) :
    hammingDist (unliftRedundancy hb z) yIdx = hammingDist z (liftRedundancy hb yIdx) := by
  have hbij :
      (Finset.univ.filter (fun j : Fin b ↦ unliftRedundancy hb z j ≠ yIdx j)).card =
      (Finset.univ.filter (fun j : Fin ((b - 1) + 1) ↦ z j ≠ liftRedundancy hb yIdx j)).card := by
    refine Finset.card_bij (fun j _ ↦ j.cast (Nat.sub_add_cancel hb).symm) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [unliftRedundancy, liftRedundancy, Fin.cast_cast, Fin.cast_eq_self] using hj.2
    · intro j₁ _ j₂ _ hEq
      exact Fin.cast_injective _ hEq
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨j.cast (Nat.sub_add_cancel hb), ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [unliftRedundancy, liftRedundancy, Fin.cast_cast, Fin.cast_eq_self] using hj.2
  exact hbij

/-- Encode index $i \in \mathrm{Fin}(2^{b-1})$ and inversion flag into a $b$-bit suffix. -/
def riIndexWord {b : ℕ} (hb : 1 ≤ b) (i : Fin (2 ^ (b - 1))) (inv : Bool) : Word b :=
  unliftRedundancy hb (appendWord (natToWord (b - 1) i) (fun _ : Fin 1 ↦ if inv then 1 else 0))

/-- Extract the $(b - 1)$-bit codebook index word from a $b$-bit redundancy suffix. -/
def riExtractIdx {b : ℕ} (hb : 1 ≤ b) (yIdx : Word b) : Word (b - 1) :=
  splitLeft (liftRedundancy hb yIdx)

/-- Extract the inversion flag from a $b$-bit redundancy suffix. -/
def riExtractInv {b : ℕ} (hb : 1 ≤ b) (yIdx : Word b) : Bool :=
  decide (splitRight (liftRedundancy hb yIdx) 0 = 1)

@[simp]
theorem riExtractIdx_riIndexWord {b : ℕ} (hb : 1 ≤ b)
    (i : Fin (2 ^ (b - 1))) (inv : Bool) :
    riExtractIdx hb (riIndexWord hb i inv) = natToWord (b - 1) i := by
  unfold riExtractIdx riIndexWord
  rw [lift_unliftRedundancy, splitLeft_appendWord]

@[simp]
theorem riExtractInv_riIndexWord {b : ℕ} (hb : 1 ≤ b)
    (i : Fin (2 ^ (b - 1))) (inv : Bool) :
    riExtractInv hb (riIndexWord hb i inv) = inv := by
  unfold riExtractInv riIndexWord
  rw [lift_unliftRedundancy, splitRight_appendWord]
  cases inv <;> decide

private lemma riIndexWord_extract {b : ℕ} (hb : 1 ≤ b) (yIdx : Word b) :
    riIndexWord hb (wordToNat (riExtractIdx hb yIdx)) (riExtractInv hb yIdx) = yIdx := by
  unfold riIndexWord riExtractIdx riExtractInv
  rw [natToWord_wordToNat]
  have h1 :
      (fun _ : Fin 1 ↦
        if decide (splitRight (liftRedundancy hb yIdx) 0 = 1) then (1 : ZMod 2) else 0) =
        splitRight (liftRedundancy hb yIdx) := by
    ext ⟨j, hj⟩
    have hj0 : j = 0 := by omega
    subst hj0
    generalize hbit : splitRight (liftRedundancy hb yIdx) ⟨0, hj⟩ = bit
    have h0 : splitRight (liftRedundancy hb yIdx) 0 = bit := hbit
    rw [h0]
    rcases zmod2_cases bit with rfl | rfl <;> decide
  rw [h1, appendWord_split, unlift_liftRedundancy]

/-- Uninverted ($i$-th) candidate $(k + b)$-bit codeword in the Random & Inversion scheme. -/
def riCandidatePos {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b) (u : Word k)
    (i : Fin (2 ^ (b - 1))) : Word (k + b) :=
  appendWord (u + C i) (riIndexWord hb i false)

theorem riCandidatePos_def {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b) (u : Word k)
    (i : Fin (2 ^ (b - 1))) :
    riCandidatePos hb C u i = appendWord (u + C i) (riIndexWord hb i false) := by
  unfold riCandidatePos
  rfl

/-- Complemented ($(i + L/2)$-th) candidate $(k + b)$-bit codeword in the Random & Inversion
scheme. -/
def riCandidateNeg {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b) (u : Word k)
    (i : Fin (2 ^ (b - 1))) : Word (k + b) :=
  appendWord (u + bitNot (C i)) (riIndexWord hb i true)

theorem riCandidateNeg_def {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b) (u : Word k)
    (i : Fin (2 ^ (b - 1))) :
    riCandidateNeg hb C u i = appendWord (u + bitNot (C i)) (riIndexWord hb i true) := by
  unfold riCandidateNeg
  rfl

/-- Candidate $(k + b)$-bit codeword indexed by $(i, \mathrm{inv}) \in \mathrm{Fin}(2^{b-1}) \times
\mathrm{Bool}$ in the Random & Inversion scheme. -/
def riCandidate {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b) (u : Word k)
    (p : Fin (2 ^ (b - 1)) × Bool) : Word (k + b) :=
  if p.2 then riCandidateNeg hb C u p.1 else riCandidatePos hb C u p.1

/-- Choice $(i, \mathrm{inv})$ achieving minimum Hamming distance to `xPrev` in the Random &
Inversion scheme. -/
noncomputable def riBestChoice {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) : Fin (2 ^ (b - 1)) × Bool :=
  Classical.choose (Finset.univ.exists_min_image
    (fun p : Fin (2 ^ (b - 1)) × Bool ↦ hammingDist (riCandidate hb C u p) xPrev)
    ⟨(⟨0, Nat.two_pow_pos (b - 1)⟩, false), Finset.mem_univ _⟩)

private lemma riBestChoice_spec {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) (p : Fin (2 ^ (b - 1)) × Bool) :
    hammingDist (riCandidate hb C u (riBestChoice hb C xPrev u)) xPrev ≤
      hammingDist (riCandidate hb C u p) xPrev :=
  (Classical.choose_spec (Finset.univ.exists_min_image
    (fun q : Fin (2 ^ (b - 1)) × Bool ↦ hammingDist (riCandidate hb C u q) xPrev)
    ⟨(⟨0, Nat.two_pow_pos (b - 1)⟩, false), Finset.mem_univ _⟩)).2 p (Finset.mem_univ p)

/-- Random & Inversion encoder selecting the candidate among $\{0, \dots, 2^{b-1}-1\} \times
\{\mathrm{false}, \mathrm{true}\}$ minimizing Hamming distance to `xPrev`. -/
noncomputable def riEncode {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) : Word (k + b) :=
  riCandidate hb C u (riBestChoice hb C xPrev u)

theorem riEncode_def {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) :
    riEncode hb C xPrev u = riCandidate hb C u (riBestChoice hb C xPrev u) := by
  unfold riEncode
  rfl

theorem exists_riEncode_eq_candidate {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) :
    ∃ i : Fin (2 ^ (b - 1)),
      riEncode hb C xPrev u = riCandidatePos hb C u i ∨
        riEncode hb C xPrev u = riCandidateNeg hb C u i := by
  rcases hp : riBestChoice hb C xPrev u with ⟨i, inv⟩
  refine ⟨i, ?_⟩
  have henc : riEncode hb C xPrev u = riCandidate hb C u (i, inv) := by
    unfold riEncode
    rw [hp]
  cases inv
  · exact Or.inl henc
  · exact Or.inr henc

theorem riEncode_le_candidatePos {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) (i : Fin (2 ^ (b - 1))) :
    hammingDist (riEncode hb C xPrev u) xPrev ≤ hammingDist (riCandidatePos hb C u i) xPrev :=
  riBestChoice_spec hb C xPrev u (i, false)

theorem riEncode_le_candidateNeg {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) (i : Fin (2 ^ (b - 1))) :
    hammingDist (riEncode hb C xPrev u) xPrev ≤ hammingDist (riCandidateNeg hb C u i) xPrev :=
  riBestChoice_spec hb C xPrev u (i, true)

theorem lt_hammingDist_riEncode_iff {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) (m : ℕ) :
    m < hammingDist (riEncode hb C xPrev u) xPrev ↔
      ∀ i : Fin (2 ^ (b - 1)),
        m < min (hammingDist (riCandidatePos hb C u i) xPrev)
          (hammingDist (riCandidateNeg hb C u i) xPrev) := by
  constructor
  · intro hm i
    rw [lt_min_iff]
    exact ⟨lt_of_lt_of_le hm (riEncode_le_candidatePos hb C xPrev u i),
      lt_of_lt_of_le hm (riEncode_le_candidateNeg hb C xPrev u i)⟩
  · intro hall
    rcases exists_riEncode_eq_candidate hb C xPrev u with ⟨i, hi | hi⟩
    · have hmin := hall i
      rw [lt_min_iff] at hmin
      rw [hi]
      exact hmin.1
    · have hmin := hall i
      rw [lt_min_iff] at hmin
      rw [hi]
      exact hmin.2

theorem hammingDist_riEncode_le {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) :
    hammingDist (riEncode hb C xPrev u) xPrev ≤ k := by
  let i₀ : Fin (2 ^ (b - 1)) := wordToNat (riExtractIdx hb (splitRight xPrev))
  have hidx :
      riIndexWord hb i₀ (riExtractInv hb (splitRight xPrev)) = splitRight xPrev :=
    riIndexWord_extract hb (splitRight xPrev)
  cases hinv : riExtractInv hb (splitRight xPrev)
  · have hle := riEncode_le_candidatePos hb C xPrev u i₀
    have h0 : riIndexWord hb i₀ false = splitRight xPrev := by rw [← hinv]; exact hidx
    have hdist :
        hammingDist (riCandidatePos hb C u i₀) xPrev =
          hammingDist (u + C i₀) (splitLeft xPrev) := by
      rw [riCandidatePos_def, h0]
      conv_lhs => rw [← appendWord_split xPrev]
      rw [hammingDist_appendWord]
      simp
    have hk : hammingDist (u + C i₀) (splitLeft xPrev) ≤ k :=
      hammingDist_le_card_fintype.trans_eq (Fintype.card_fin k)
    omega
  · have hle := riEncode_le_candidateNeg hb C xPrev u i₀
    have h1 : riIndexWord hb i₀ true = splitRight xPrev := by rw [← hinv]; exact hidx
    have hdist :
        hammingDist (riCandidateNeg hb C u i₀) xPrev =
          hammingDist (u + bitNot (C i₀)) (splitLeft xPrev) := by
      rw [riCandidateNeg_def, h1]
      conv_lhs => rw [← appendWord_split xPrev]
      rw [hammingDist_appendWord]
      simp
    have hk : hammingDist (u + bitNot (C i₀)) (splitLeft xPrev) ≤ k :=
      hammingDist_le_card_fintype.trans_eq (Fintype.card_fin k)
    omega

/-- Random & Inversion decoder extracting both the codebook index and the inversion bit. -/
def riDecode {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b) (x : Word (k + b)) : Word k :=
  let i := wordToNat (riExtractIdx hb (splitRight x))
  if riExtractInv hb (splitRight x) then splitLeft x + bitNot (C i) else splitLeft x + C i

theorem riDecode_def {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b) (x : Word (k + b)) :
    riDecode hb C x =
      let i := wordToNat (riExtractIdx hb (splitRight x))
      if riExtractInv hb (splitRight x) then splitLeft x + bitNot (C i)
      else splitLeft x + C i := by
  unfold riDecode
  rfl

/-- Exact round-trip invertibility of the Random & Inversion encoder and decoder. -/
theorem riDecode_riEncode {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) :
    riDecode hb C (riEncode hb C xPrev u) = u := by
  rcases exists_riEncode_eq_candidate hb C xPrev u with ⟨i, hi | hi⟩
  · rw [hi, riDecode_def, riCandidatePos_def, splitLeft_appendWord, splitRight_appendWord,
      riExtractIdx_riIndexWord, riExtractInv_riIndexWord, wordToNat_natToWord]
    simp [add_assoc, word_add_self]
  · rw [hi, riDecode_def, riCandidateNeg_def, splitLeft_appendWord, splitRight_appendWord,
      riExtractIdx_riIndexWord, riExtractInv_riIndexWord, wordToNat_natToWord]
    simp [add_assoc, word_add_self]

/-- Effective Hamming distance $\min(d + w, k + 1 - d + w)$ of a complementary candidate pair. -/
def riEffectiveDist (k d w : ℕ) : ℕ :=
  min (d + w) (k + 1 - d + w)

theorem riEffectiveDist_def (k d w : ℕ) :
    riEffectiveDist k d w = min (d + w) (k + 1 - d + w) := by
  unfold riEffectiveDist
  rfl

/-- Closed-form probability mass function $\mathbb{P}(Y^{(w)} = \ell)$ for the Random &
Inversion effective distance. -/
noncomputable def riEffectivePMF (k w l : ℕ) : ℝ :=
  if w ≤ l ∧ 2 * (l - w) < k + 1 then
    ((k + 1).choose (l - w) : ℝ) / (2 : ℝ) ^ k
  else if w ≤ l ∧ 2 * (l - w) = k + 1 then
    (k.choose (l - w) : ℝ) / (2 : ℝ) ^ k
  else
    0

theorem riEffectivePMF_def (k w l : ℕ) :
    riEffectivePMF k w l =
      if w ≤ l ∧ 2 * (l - w) < k + 1 then
        ((k + 1).choose (l - w) : ℝ) / (2 : ℝ) ^ k
      else if w ≤ l ∧ 2 * (l - w) = k + 1 then
        (k.choose (l - w) : ℝ) / (2 : ℝ) ^ k
      else
        0 := by
  unfold riEffectivePMF
  rfl

/-- Folded binomial PMF identity for `riEffectiveDist` via Pascal's identity. -/
theorem ri_effective_dist_pmf (k w l : ℕ) :
    ((∑ d ∈ (Finset.range (k + 1)).filter (fun d ↦ riEffectiveDist k d w = l),
      k.choose d : ℕ) : ℝ) / (2 : ℝ) ^ k = riEffectivePMF k w l := by
  rw [riEffectivePMF_def]
  by_cases hwl : w ≤ l
  · set r := l - w
    have hlr : l = w + r := by omega
    by_cases hlt : 2 * r < k + 1
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hwl, hlt⟩ hnot)]
      by_cases hr0 : r = 0
      · have hflt :
            (Finset.range (k + 1)).filter (fun d ↦ riEffectiveDist k d w = l) = {0} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
            riEffectiveDist_def]
          omega
        rw [hflt, Finset.sum_singleton, hr0, Nat.choose_zero_right, Nat.choose_zero_right]
      · have hflt :
            (Finset.range (k + 1)).filter (fun d ↦ riEffectiveDist k d w = l) =
              {r, k + 1 - r} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton, riEffectiveDist_def]
          omega
        have hne : r ≠ k + 1 - r := by omega
        rw [hflt, Finset.sum_pair hne]
        have hsymm : k.choose (k + 1 - r) = k.choose (r - 1) := by
          have hsub : k - (r - 1) = k + 1 - r := by omega
          rw [← hsub, Nat.choose_symm (by omega)]
        have hpascal : k.choose (r - 1) + k.choose r = (k + 1).choose r := by
          have h := Nat.choose_succ_succ k (r - 1)
          have hr1 : (r - 1).succ = r := Nat.succ_pred_eq_of_ne_zero hr0
          rw [hr1] at h
          linarith
        rw [hsymm, add_comm, hpascal]
    · by_cases heq : 2 * r = k + 1
      · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2 hlt),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hwl, heq⟩ hnot)]
        have hflt :
            (Finset.range (k + 1)).filter (fun d ↦ riEffectiveDist k d w = l) = {r} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
            riEffectiveDist_def]
          omega
        rw [hflt, Finset.sum_singleton]
      · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2 hlt),
          ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2 heq)]
        have hflt :
            (Finset.range (k + 1)).filter (fun d ↦ riEffectiveDist k d w = l) = ∅ := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
            riEffectiveDist_def]
          omega
        rw [hflt, Finset.sum_empty, Nat.cast_zero, zero_div]
  · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.1 hwl),
      ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.1 hwl)]
    have hflt :
        (Finset.range (k + 1)).filter (fun d ↦ riEffectiveDist k d w = l) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        riEffectiveDist_def]
      omega
    rw [hflt, Finset.sum_empty, Nat.cast_zero, zero_div]

private lemma min_riCandidate_eq {k b : ℕ} (hb : 1 ≤ b) (C : RICodebook k b)
    (xPrev : Word (k + b)) (u : Word k) (i : Fin (2 ^ (b - 1))) :
    min (hammingDist (riCandidatePos hb C u i) xPrev)
        (hammingDist (riCandidateNeg hb C u i) xPrev) =
      riEffectiveDist k
        (if riExtractInv hb (splitRight xPrev) then
          k - hammingDist (u + C i) (splitLeft xPrev)
        else
          hammingDist (u + C i) (splitLeft xPrev))
        (hammingDist (natToWord (b - 1) i) (riExtractIdx hb (splitRight xPrev))) := by
  let w := hammingDist (natToWord (b - 1) i) (riExtractIdx hb (splitRight xPrev))
  let d := hammingDist (u + C i) (splitLeft xPrev)
  have hd_le : d ≤ k := hammingDist_le_card_fintype.trans_eq (Fintype.card_fin k)
  have hcomp_dist :
      hammingDist (u + bitNot (C i)) (splitLeft xPrev) = k - d := by
    have heq : u + bitNot (C i) = bitNot (u + C i) := by
      ext j
      simp [bitNot_apply, add_assoc]
    rw [heq, hammingDist_bitNot_left]
  have hidx_pos :
      hammingDist (riIndexWord hb i false) (splitRight xPrev) =
        w + hammingDist (fun _ : Fin 1 ↦ (0 : ZMod 2))
          (splitRight (liftRedundancy hb (splitRight xPrev))) := by
    unfold riIndexWord
    rw [hammingDist_unliftRedundancy]
    conv_lhs => rw [← appendWord_split (liftRedundancy hb (splitRight xPrev))]
    rw [hammingDist_appendWord]
    rfl
  have hidx_neg :
      hammingDist (riIndexWord hb i true) (splitRight xPrev) =
        w + hammingDist (fun _ : Fin 1 ↦ (1 : ZMod 2))
          (splitRight (liftRedundancy hb (splitRight xPrev))) := by
    unfold riIndexWord
    rw [hammingDist_unliftRedundancy]
    conv_lhs => rw [← appendWord_split (liftRedundancy hb (splitRight xPrev))]
    rw [hammingDist_appendWord]
    rfl
  have hpos :
      hammingDist (riCandidatePos hb C u i) xPrev =
        d + hammingDist (riIndexWord hb i false) (splitRight xPrev) := by
    rw [riCandidatePos_def]
    conv_lhs => rw [← appendWord_split xPrev]
    rw [hammingDist_appendWord]
  have hneg :
      hammingDist (riCandidateNeg hb C u i) xPrev =
        (k - d) + hammingDist (riIndexWord hb i true) (splitRight xPrev) := by
    rw [riCandidateNeg_def]
    conv_lhs => rw [← appendWord_split xPrev]
    rw [hammingDist_appendWord, hcomp_dist]
  rw [hpos, hneg, hidx_pos, hidx_neg, riEffectiveDist_def]
  unfold riExtractInv
  generalize hbit : splitRight (liftRedundancy hb (splitRight xPrev)) 0 = bit
  have hbit_dist :
      ∀ c : ZMod 2,
        hammingDist (fun _ : Fin 1 ↦ c) (splitRight (liftRedundancy hb (splitRight xPrev))) =
          if c = bit then 0 else 1 := by
    intro c
    unfold hammingDist
    by_cases hcb : c = bit
    · have hemp :
          Finset.univ.filter (fun j : Fin 1 ↦
            c ≠ splitRight (liftRedundancy hb (splitRight xPrev)) j) = ∅ := by
        ext ⟨j, hj⟩
        have hj0 : j = 0 := by omega
        subst hj0
        simp [hcb, hbit]
      rw [hemp, Finset.card_empty, ite_eq_left_iff.mpr (fun h ↦ absurd hcb h)]
    · have huniv :
          Finset.univ.filter (fun j : Fin 1 ↦
            c ≠ splitRight (liftRedundancy hb (splitRight xPrev)) j) = Finset.univ := by
        ext ⟨j, hj⟩
        have hj0 : j = 0 := by omega
        subst hj0
        simp [hcb, hbit]
      rw [huniv, Finset.card_univ, Fintype.card_fin, ite_eq_right_iff.mpr (fun h ↦ absurd h hcb)]
  rw [hbit_dist 0, hbit_dist 1]
  rcases zmod2_cases bit with rfl | rfl <;> simp <;> omega

private lemma card_word_filter_riEffectiveDist_eq {k : ℕ} (u y : Word k) (invBit : Bool)
    (w l : ℕ) :
    ((Finset.univ.filter (fun r : Word k ↦
      riEffectiveDist k
        (if invBit then k - hammingDist (u + r) y else hammingDist (u + r) y) w = l)).card : ℝ) /
      (2 : ℝ) ^ k = riEffectivePMF k w l := by
  have hbase :
      (Finset.univ.filter (fun r : Word k ↦
        riEffectiveDist k
          (if invBit then k - hammingDist (u + r) y else hammingDist (u + r) y) w = l)).card =
      (Finset.univ.filter (fun r : Word k ↦
        riEffectiveDist k (hammingDist (u + r) y) w = l)).card := by
    cases invBit
    · rfl
    · refine Finset.card_bij (fun r _ ↦ bitNot r) ?_ (fun _ _ _ _ h ↦ bitNot_bijective k |>.1 h) ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at hr ⊢
        have heq : u + bitNot r = bitNot (u + r) := by
          ext j
          simp [bitNot_apply, add_assoc]
        rwa [heq, hammingDist_bitNot_left]
      · intro z hz
        refine ⟨bitNot z, ?_, bitNot_bitNot z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at hz ⊢
        have heq : u + bitNot z = bitNot (u + z) := by
          ext j
          simp [bitNot_apply, add_assoc]
        rw [heq, hammingDist_bitNot_left]
        have hd_le : hammingDist (u + z) y ≤ k :=
          hammingDist_le_card_fintype.trans_eq (Fintype.card_fin k)
        have hsub : k - (k - hammingDist (u + z) y) = hammingDist (u + z) y := by omega
        rwa [hsub]
  rw [hbase]
  have hflt :
      Finset.univ.filter (fun r : Word k ↦ riEffectiveDist k (hammingDist (u + r) y) w = l) =
      Finset.univ.filter (fun r : Word k ↦
        hammingDist (u + r) y ∈
          (Finset.range (k + 1)).filter (fun d ↦ riEffectiveDist k d w = l)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    have hd_le : hammingDist (u + r) y ≤ k :=
      hammingDist_le_card_fintype.trans_eq (Fintype.card_fin k)
    omega
  rw [hflt, card_word_filter_add_hammingDist_mem]
  exact ri_effective_dist_pmf k w l

/-- Closed-form expected bit-flip distance $D_{\mathrm{RI}}(k, b)$ of the Random & Inversion
scheme. -/
noncomputable def dRI (k b : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k,
    ∏ w ∈ Finset.range b,
      (∑ l ∈ Finset.Icc (m + 1) (w + (k + 1) / 2), riEffectivePMF k w l) ^ ((b - 1).choose w)

theorem dRI_def (k b : ℕ) :
    dRI k b =
      ∑ m ∈ Finset.range k,
        ∏ w ∈ Finset.range b,
          (∑ l ∈ Finset.Icc (m + 1) (w + (k + 1) / 2), riEffectivePMF k w l) ^
            ((b - 1).choose w) := by
  unfold dRI
  rfl

/-- Exact expected Hamming distance of `riEncode` over uniform `C : RICodebook k b` equals
`dRI k b` for all $b \ge 1$. -/
theorem expectedDist_riEncode_eq_dRI (k b : ℕ) (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    ((∑ C : RICodebook k b, (hammingDist (riEncode hb C xPrev u) xPrev : ℝ)) /
      (Fintype.card (RICodebook k b) : ℝ)) = dRI k b := by
  rw [expected_nat_eq_sum_tail_prob
    (fun C : RICodebook k b ↦ hammingDist (riEncode hb C xPrev u) xPrev)
    k (fun C ↦ hammingDist_riEncode_le hb C xPrev u), dRI_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let wIdx : Fin (2 ^ (b - 1)) → ℕ := fun i ↦
    hammingDist (natToWord (b - 1) i) (riExtractIdx hb (splitRight xPrev))
  let invBit : Bool := riExtractInv hb (splitRight xPrev)
  let effDist : Fin (2 ^ (b - 1)) → Word k → ℕ := fun i r ↦
    riEffectiveDist k
      (if invBit then k - hammingDist (u + r) (splitLeft xPrev)
      else hammingDist (u + r) (splitLeft xPrev))
      (wIdx i)
  let S : Fin (2 ^ (b - 1)) → Finset (Word k) := fun i ↦
    Finset.univ.filter (fun r : Word k ↦ effDist i r ∈ Finset.Icc (m + 1) (wIdx i + (k + 1) / 2))
  have hflt :
      Finset.univ.filter (fun C : RICodebook k b ↦ m < hammingDist (riEncode hb C xPrev u) xPrev) =
        Fintype.piFinset S := by
    ext C
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, lt_hammingDist_riEncode_iff]
    refine forall_congr' fun i ↦ ?_
    have hmin :
        min (hammingDist (riCandidatePos hb C u i) xPrev)
          (hammingDist (riCandidateNeg hb C u i) xPrev) = effDist i (C i) :=
      min_riCandidate_eq hb C xPrev u i
    have hle : effDist i (C i) ≤ wIdx i + (k + 1) / 2 := by
      simp only [effDist, riEffectiveDist_def]
      omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, hmin]
    omega
  rw [hflt, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, card_word]
  have hden :
      (((2 ^ k) ^ (2 ^ (b - 1)) : ℕ) : ℝ) = ∏ _i : Fin (2 ^ (b - 1)), (2 : ℝ) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  rw [hden, Nat.cast_prod, ← Finset.prod_div_distrib]
  have hterm :
      (∏ i : Fin (2 ^ (b - 1)), ((S i).card : ℝ) / (2 : ℝ) ^ k) =
        ∏ i : Fin (2 ^ (b - 1)),
          (∑ l ∈ Finset.Icc (m + 1) (wIdx i + (k + 1) / 2), riEffectivePMF k (wIdx i) l) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hSi :
        ((S i).card : ℝ) =
          ∑ l ∈ Finset.Icc (m + 1) (wIdx i + (k + 1) / 2),
            ((Finset.univ.filter (fun r : Word k ↦ effDist i r = l)).card : ℝ) := by
      exact_mod_cast card_filter_mem_biUnion (effDist i)
        (Finset.Icc (m + 1) (wIdx i + (k + 1) / 2))
        (fun l ↦ (Finset.univ.filter (fun r : Word k ↦ effDist i r = l)).card)
        (fun _ _ ↦ rfl)
    rw [hSi, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← div_eq_mul_inv]
    exact card_word_filter_riEffectiveDist_eq u (splitLeft xPrev) invBit (wIdx i) l
  rw [hterm]
  have hmap :
      ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ (b - 1)))), wIdx i ∈ Finset.range b := by
    intro i _
    rw [Finset.mem_range]
    have hw : wIdx i ≤ b - 1 :=
      hammingDist_le_card_fintype.trans_eq (Fintype.card_fin (b - 1))
    omega
  rw [prod_fiber_const Finset.univ (Finset.range b) wIdx
    (fun w ↦ ∑ l ∈ Finset.Icc (m + 1) (w + (k + 1) / 2), riEffectivePMF k w l) hmap]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [card_index_hammingDist_eq (b - 1) (riExtractIdx hb (splitRight xPrev)) w]

/-- Exact expected Hamming distance of `riEncode` averaged uniformly over codebooks, previous
bus states, and data words equals `dRI k b` for all $b \ge 1$. -/
theorem expectedDist_riEncode_avg_eq_dRI (k b : ℕ) (hb : 1 ≤ b) :
    ((∑ C : RICodebook k b, ∑ xPrev : Word (k + b), ∑ u : Word k,
      (hammingDist (riEncode hb C xPrev u) xPrev : ℝ)) /
      ((Fintype.card (RICodebook k b) : ℝ) *
        (Fintype.card (Word (k + b)) : ℝ) * (Fintype.card (Word k) : ℝ))) = dRI k b :=
  avg_codebook_state_data k b
    (fun C xPrev u ↦ (hammingDist (riEncode hb C xPrev u) xPrev : ℝ)) (dRI k b)
    (expectedDist_riEncode_eq_dRI k b hb)

end Papers.arxiv_2606_14203
