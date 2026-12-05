module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Charikar, Prasanna Ramakrishnan,
   Kangning Wang, "Pessimal Elections for Approximately Dominating Sets", arXiv:2608.06872 (v1),
   https://arxiv.org/abs/2608.06872v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Junta
public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Papers.arxiv_2608_06872.Defs

import Mathlib.Data.Fintype.Pi

/-!
# First Proof: Pessimal Elections via Boolean $k$-Juntas and Paired Sets

This module formalizes Section 3 (`\label{sec:fp}`, "First proof", lines 247–299) of
Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang,
*Pessimal Elections for Approximately Dominating Sets* (`arXiv:2608.06872v1`):

1. **Majority Boolean function on odd-sized coordinate subsets (`majOn`, `isBoolValued_majOn`,
   `dependsOnlyOn_majOn`, `cubeExpect_majOn_of_odd`, `cubeExpect_majOn_mul_boolSign_of_notMem`,
   `cubeExpect_majOn_mul_boolSign_of_mem`)**: For any subset $L \subseteq \iota$ of odd cardinality
   $|L| = 2m + 1$, $\mathrm{Maj}_L(x) = \mathrm{sgn}\bigl(\sum_{\ell \in L} \sigma(x_\ell)\bigr)$ is
   a balanced ($\mathbb{E}[\mathrm{Maj}_L(x)] = 0$) Boolean-valued $L$-junta whose correlation with
   $\sigma(x_\ell)$ equals `0` for $\ell \notin L$ and
   $$\mathbb{E}[\mathrm{Maj}_L(x)\,\sigma(x_\ell)] =
     \Pr\left[\sum_{i \in L \setminus \{\ell\}} \sigma(x_i) = 0\right] =
     \frac{1}{2^{2m}} \binom{2m}{m} = \mathrm{Real.centralBinomHalf}\;m$$
   for $\ell \in L$.
2. **Paired sets from balanced $k$-juntas (`FirstProofCandidate`, `firstProofSetP`,
   `firstProofSetQ`, `uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne`,
   `uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_eq`)**: On the $N$-dimensional Boolean
   hypercube $\Omega = \{\pm 1\}^N$, candidates are pairs $a = (j, f)$ where $j \in \mathrm{Fin}\;N$
   and $f : \Omega \to \{\pm 1\}$ is a balanced $k$-junta with $j \notin \mathrm{supp}(f)$, paired
   with disjoint sets $P_a = \{x \in \Omega : x_j = -1 \land f(x) = 1\}$ and
   $Q_a = \{x \in \Omega : x_j = 1\}$. For $j \ne \ell$,
   $$\mu(P_{(j,f)} \cap Q_{(\ell,g)}) = \frac{1 + \mathbb{E}[f(x)\,\sigma(x_\ell)]}{8}.$$
3. **First-proof election and $\Omega(1/\sqrt{k})$ pairwise margin (`firstProofElection`,
   `firstProofElection_voteFraction`, `first_proof_committee_lower_bound`)**: Applying Lemma 2.2
   gives
   $$\frac{1}{n}|(j, f) \succ (\ell, g)| =
     \frac{1}{2} + \frac{\mathbb{E}[f(x)\,\sigma(x_\ell)] - \mathbb{E}[g(x)\,\sigma(x_j)]}{16}$$
   for all distinct candidates $(j, f) \ne (\ell, g)$. For odd $k = 2m + 1$ and $N > k(k + 1)$,
   against any committee $S$ of at most $k$ candidates there exists a candidate
   $a = (j, \mathrm{Maj}_L) \notin S$ beating every $b \in S$ with vote fraction
   $$\frac{1}{n}|a \succ b| = \frac{1}{2} + \frac{1}{2^{k+3}} \binom{k-1}{(k-1)/2} =
     \frac{1}{2} + \frac{\mathrm{Real.centralBinomHalf}\;m}{16}.$$

## Main declarations

- `Papers.arxiv_2608_06872.majOn`, `Papers.arxiv_2608_06872.isBoolValued_majOn`,
  `Papers.arxiv_2608_06872.dependsOnlyOn_majOn`,
  `Papers.arxiv_2608_06872.cubeExpect_majOn_of_odd`,
  `Papers.arxiv_2608_06872.cubeExpect_majOn_mul_boolSign_of_notMem`,
  `Papers.arxiv_2608_06872.cubeExpect_majOn_mul_boolSign_of_mem`
- `Papers.arxiv_2608_06872.IsFirstProofJunta`,
  `Papers.arxiv_2608_06872.FirstProofCandidate`,
  `Papers.arxiv_2608_06872.firstProofSetP`, `Papers.arxiv_2608_06872.firstProofSetQ`,
  `Papers.arxiv_2608_06872.disjoint_firstProofSetP_firstProofSetQ`,
  `Papers.arxiv_2608_06872.uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne`,
  `Papers.arxiv_2608_06872.uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_eq`
- `Papers.arxiv_2608_06872.firstProofElection`,
  `Papers.arxiv_2608_06872.firstProofElection_voteFraction`,
  `Papers.arxiv_2608_06872.first_proof_committee_lower_bound`

## Source correspondence

- `main.tex` (`arXiv:2608.06872v1`), Section 3 (`\label{sec:fp}`,
  lines 247–299):
  - Paragraph "Set systems from Boolean functions" (lines 253–274):
    `IsFirstProofJunta`, `FirstProofCandidate`, `firstProofSetP`, `firstProofSetQ`,
    `disjoint_firstProofSetP_firstProofSetQ`.
  - Paragraph "Applying Lemma 2.2" (lines 276–286):
    `uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne`,
    `uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_eq`,
    `firstProofElection`, `firstProofElection_voteFraction`.
  - Majority correlation and first-proof conclusion (lines 287–298):
    `majOn`, `cubeExpect_majOn_of_odd`, `cubeExpect_majOn_mul_boolSign_of_notMem`,
    `cubeExpect_majOn_mul_boolSign_of_mem`, `first_proof_committee_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_06872

open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not
  boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Exact Binomial Coordinate Sums and Majority on Odd-Sized Subsets -/

section MajorityCorrelation

variable {ι : Type*}

/-- The coordinate vote sum $\sum_{\ell \in L} \sigma(x_\ell)$ over a finite subset
$L \subseteq \iota$. -/
def coordVoteSum (L : Finset ι) (x : Ω[ι]) : ℝ :=
  ∑ ℓ ∈ L, σ (x ℓ)

/-- Definitional unfolding of `coordVoteSum`. -/
theorem coordVoteSum_def (L : Finset ι) (x : Ω[ι]) :
    coordVoteSum L x = ∑ ℓ ∈ L, σ (x ℓ) :=
  rfl

/-- The majority Boolean function $\mathrm{Maj}_L(x) = \mathrm{sgn}\bigl(\sum_{\ell \in L}
\sigma(x_\ell)\bigr)$ on a coordinate subset $L \subseteq \iota$, defined via
`BooleanFunction.boolRound`. -/
def majOn (L : Finset ι) (x : Ω[ι]) : ℝ :=
  boolRound (coordVoteSum L) x

/-- Definitional unfolding of `majOn`. -/
theorem majOn_def (L : Finset ι) (x : Ω[ι]) :
    majOn L x = boolRound (coordVoteSum L) x :=
  rfl

/-- `majOn L` is Boolean-valued ($\pm 1$ at every point of the hypercube). -/
theorem isBoolValued_majOn (L : Finset ι) : IsBoolValued (majOn L) :=
  isBoolValued_boolRound (coordVoteSum L)

/-- The coordinate vote sum `coordVoteSum L` depends only on coordinates in `L`. -/
theorem dependsOnlyOn_coordVoteSum (L : Finset ι) : DependsOnlyOn L (coordVoteSum L) :=
  fun _ _ hxy ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hxy ℓ hℓ]

/-- The majority function `majOn L` is an `L`-junta (`DependsOnlyOn L (majOn L)`). -/
theorem dependsOnlyOn_majOn (L : Finset ι) : DependsOnlyOn L (majOn L) :=
  (dependsOnlyOn_coordVoteSum L).boolRound

/-- Expressing `coordVoteSum L x` in terms of the number of `true` coordinates in `L`:
$\sum_{\ell \in L} \sigma(x_\ell) = |L| - 2 \cdot |\{\ell \in L : x_\ell = \mathrm{true}\}|$. -/
theorem coordVoteSum_eq_card_sub_two_mul_card_filter (L : Finset ι) (x : Ω[ι]) :
    coordVoteSum L x = (L.card : ℝ) - 2 * ((L.filter fun ℓ ↦ x ℓ = true).card : ℝ) := by
  have hpoint : ∀ ℓ : ι, σ (x ℓ) = 1 - 2 * (if x ℓ = true then (1 : ℝ) else 0) := fun ℓ ↦ by
    cases hx : x ℓ <;> norm_num [boolSign_false, boolSign_true]
  rw [coordVoteSum_def]
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- When `L` has odd cardinality `L.card = 2 * m + 1`, the coordinate vote sum `coordVoteSum L x`
is never zero. -/
theorem coordVoteSum_ne_zero_of_card_eq {L : Finset ι} {m : ℕ} (hL : L.card = 2 * m + 1)
    (x : Ω[ι]) : coordVoteSum L x ≠ 0 := by
  rw [coordVoteSum_eq_card_sub_two_mul_card_filter, hL]
  intro h
  have hnat : (2 * m + 1 : ℤ) = 2 * ((L.filter fun ℓ ↦ x ℓ = true).card : ℤ) := by
    exact_mod_cast (by push_cast at h ⊢; linarith :
      ((2 * m + 1 : ℕ) : ℝ) = 2 * ((L.filter fun ℓ ↦ x ℓ = true).card : ℝ))
  omega

/-- Bitwise negation involution $\neg x = (\ell \mapsto \neg x_\ell)$ on the Boolean hypercube
$\Omega[\iota]$. -/
def negCubeEquiv (ι : Type*) : Ω[ι] ≃ Ω[ι] where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i ↦ Bool.not_not (x i)
  right_inv x := funext fun i ↦ Bool.not_not (x i)

@[simp, grind =]
theorem coordVoteSum_negCubeEquiv (L : Finset ι) (x : Ω[ι]) :
    coordVoteSum L (negCubeEquiv ι x) = -coordVoteSum L x := by
  change (∑ ℓ ∈ L, σ (!(x ℓ))) = -(∑ ℓ ∈ L, σ (x ℓ))
  simp_rw [boolSign_not, Finset.sum_neg_distrib]

/-- For odd-sized `L` (`L.card = 2 * m + 1`), `majOn L` is odd under bitwise negation:
$\mathrm{Maj}_L(-x) = -\mathrm{Maj}_L(x)$. -/
theorem majOn_negCubeEquiv_of_card_eq {L : Finset ι} {m : ℕ} (hL : L.card = 2 * m + 1)
    (x : Ω[ι]) : majOn L (negCubeEquiv ι x) = -majOn L x := by
  have hne : coordVoteSum L x ≠ 0 := coordVoteSum_ne_zero_of_card_eq hL x
  rw [majOn_def, majOn_def, boolRound_def, boolRound_def, coordVoteSum_negCubeEquiv]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 ≤ -coordVoteSum L x := by linarith
    have hnot : ¬ 0 ≤ coordVoteSum L x := not_le.mpr hlt
    simp [hpos, hnot]
  · have hnot : ¬ 0 ≤ -coordVoteSum L x := not_le.mpr (by linarith)
    have hpos : 0 ≤ coordVoteSum L x := hgt.le
    simp [hnot, hpos]

private lemma filter_true_update_false [DecidableEq ι] {S : Finset ι} {a : ι} (ha : a ∉ S)
    (x : Ω[ι]) :
    ((insert a S).filter fun i ↦ Function.update x a false i = true) =
      S.filter fun i ↦ x i = true := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert]
  by_cases hia : i = a
  · subst hia
    simp [ha]
  · simp [hia]

private lemma filter_true_update_true [DecidableEq ι] {S : Finset ι} {a : ι} (x : Ω[ι]) :
    ((insert a S).filter fun i ↦ Function.update x a true i = true) =
      insert a (S.filter fun i ↦ x i = true) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert]
  by_cases hia : i = a
  · subst hia
    simp
  · simp [hia]

variable [Fintype ι]

/-- For any odd-sized coordinate subset `L` (`L.card = 2 * m + 1`), the majority function `majOn L`
is balanced: $\mathbb{E}_{x \in \Omega_\iota}[\mathrm{Maj}_L(x)] = 0$. -/
theorem cubeExpect_majOn_of_card_eq {L : Finset ι} {m : ℕ} (hL : L.card = 2 * m + 1) :
    cubeExpect (majOn L) = 0 := by
  have hinv := cubeExpect_comp_equiv (negCubeEquiv ι) (majOn L)
  simp_rw [majOn_negCubeEquiv_of_card_eq hL] at hinv
  rw [cubeExpect_neg] at hinv
  linarith

/-- For any odd-sized coordinate subset `L` (`Odd L.card`), `majOn L` is balanced:
$\mathbb{E}_{x \in \Omega_\iota}[\mathrm{Maj}_L(x)] = 0$. -/
theorem cubeExpect_majOn_of_odd {L : Finset ι} (hL : Odd L.card) :
    cubeExpect (majOn L) = 0 := by
  rcases hL with ⟨m, hm⟩
  exact cubeExpect_majOn_of_card_eq hm

/-- If $j \notin L$, the correlation of `majOn L` with coordinate $x_j$ vanishes:
$\mathbb{E}_{x \in \Omega_\iota}[\mathrm{Maj}_L(x)\,\sigma(x_j)] = 0$. -/
theorem cubeExpect_majOn_mul_boolSign_of_notMem {L : Finset ι} {j : ι} (hj : j ∉ L) :
    cubeExpect (fun x : Ω[ι] ↦ majOn L x * σ (x j)) = 0 := by
  have hnot : ¬ ({j} : Finset ι) ⊆ L := fun hsub ↦ hj (hsub (Finset.mem_singleton_self j))
  have hf := (dependsOnlyOn_iff_fourierCoeff_eq_zero.mp (dependsOnlyOn_majOn L)) {j} hnot
  simpa only [fourierCoeff_def, cubeInner_def, walshChar_singleton] using hf

/-- Binomial distribution of the number of `true` coordinates in any subset `S : Finset ι` under the
uniform measure on the Boolean hypercube:
$\Pr_{x \in \Omega_\iota}\bigl[|\{i \in S : x_i = \mathrm{true}\}| = r\bigr] =
\binom{|S|}{r} / 2^{|S|}$. -/
theorem cubeExpect_card_filter_true_eq (S : Finset ι) (r : ℕ) :
    cubeExpect (fun x : Ω[ι] ↦
      if (S.filter fun i ↦ x i = true).card = r then (1 : ℝ) else 0) =
      (S.card.choose r : ℝ) / (2 : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    cases r with
    | zero =>
      rw [cubeExpect_split_coord a]
      have hpoint :
          (fun x : Ω[ι] ↦
              ((if ((insert a S).filter fun i ↦
                  Function.update x a false i = true).card = 0 then (1 : ℝ) else 0) +
                (if ((insert a S).filter fun i ↦
                  Function.update x a true i = true).card = 0 then (1 : ℝ) else 0)) / 2) =
            fun x : Ω[ι] ↦
              (1 / 2 : ℝ) *
                (if (S.filter fun i ↦ x i = true).card = 0 then (1 : ℝ) else 0) := by
        funext x
        rw [filter_true_update_false ha x, filter_true_update_true x,
          Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_filter a h))]
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
        ring
      rw [hpoint, cubeExpect_smul, ih 0, Nat.choose_zero_right, Nat.choose_zero_right, pow_succ]
      ring
    | succ r =>
      rw [cubeExpect_split_coord a]
      have hpoint :
          (fun x : Ω[ι] ↦
              ((if ((insert a S).filter fun i ↦
                  Function.update x a false i = true).card = r + 1 then (1 : ℝ) else 0) +
                (if ((insert a S).filter fun i ↦
                  Function.update x a true i = true).card = r + 1 then (1 : ℝ) else 0)) / 2) =
            fun x : Ω[ι] ↦
              (1 / 2 : ℝ) *
                ((if (S.filter fun i ↦ x i = true).card = r + 1 then (1 : ℝ) else 0) +
                  (if (S.filter fun i ↦ x i = true).card = r then (1 : ℝ) else 0)) := by
        funext x
        rw [filter_true_update_false ha x, filter_true_update_true x,
          Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_filter a h))]
        simp only [Nat.add_right_cancel_iff]
        ring
      rw [hpoint, cubeExpect_smul, cubeExpect_add, ih (r + 1), ih r, Nat.choose_succ_succ,
        Nat.cast_add, pow_succ]
      ring

/-- **Correlation of majority with an active coordinate (Section 3, lines 290–293 of
`arXiv:2608.06872v1`)**:
For any coordinate subset $L \subseteq \iota$ of odd cardinality $|L| = 2m + 1$ and any coordinate
$\ell \in L$,
$$\mathbb{E}_{x \in \Omega_\iota}[\mathrm{Maj}_L(x)\,\sigma(x_\ell)] =
  \frac{1}{2^{2m}} \binom{2m}{m} = \mathrm{Real.centralBinomHalf}\;m.$$ -/
theorem cubeExpect_majOn_mul_boolSign_of_mem {L : Finset ι} {m : ℕ} (hL : L.card = 2 * m + 1)
    {ℓ : ι} (hℓ : ℓ ∈ L) :
    cubeExpect (fun x : Ω[ι] ↦ majOn L x * σ (x ℓ)) = Real.centralBinomHalf m := by
  classical
  let S : Finset ι := L.erase ℓ
  have hℓS : ℓ ∉ S := Finset.notMem_erase ℓ L
  have hins : insert ℓ S = L := Finset.insert_erase hℓ
  have hScard : S.card = 2 * m := by
    have h1 : (insert ℓ S).card = S.card + 1 := Finset.card_insert_of_notMem hℓS
    rw [hins, hL] at h1
    omega
  rw [cubeExpect_split_coord ℓ]
  have hpoint :
      (fun x : Ω[ι] ↦
          (majOn L (Function.update x ℓ false) * σ (Function.update x ℓ false ℓ) +
            majOn L (Function.update x ℓ true) * σ (Function.update x ℓ true ℓ)) / 2) =
        fun x : Ω[ι] ↦
          if (S.filter fun i ↦ x i = true).card = m then (1 : ℝ) else 0 := by
    funext x
    let r : ℕ := (S.filter fun i ↦ x i = true).card
    have hsum_false : coordVoteSum L (Function.update x ℓ false) =
        2 * ((m : ℝ) - (r : ℝ)) + 1 := by
      rw [← hins, coordVoteSum_eq_card_sub_two_mul_card_filter, filter_true_update_false hℓS x,
        hins, hL]
      push_cast
      ring
    have hsum_true : coordVoteSum L (Function.update x ℓ true) =
        2 * ((m : ℝ) - (r : ℝ)) - 1 := by
      rw [← hins, coordVoteSum_eq_card_sub_two_mul_card_filter, filter_true_update_true x,
        Finset.card_insert_of_notMem (fun h ↦ hℓS (Finset.mem_of_mem_filter ℓ h)), hins, hL]
      push_cast
      ring
    rw [Function.update_self, Function.update_self, boolSign_false, boolSign_true,
      majOn_def, majOn_def, boolRound_def, boolRound_def, hsum_false, hsum_true]
    change ((if 0 ≤ 2 * ((m : ℝ) - (r : ℝ)) + 1 then (1 : ℝ) else -1) * 1 +
        (if 0 ≤ 2 * ((m : ℝ) - (r : ℝ)) - 1 then (1 : ℝ) else -1) * (-1)) / 2 =
      if r = m then 1 else 0
    rcases lt_trichotomy r m with hlt | rfl | hgt
    · have hle : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      have h1 : 0 ≤ 2 * ((m : ℝ) - (r : ℝ)) + 1 := by linarith
      have h2 : 0 ≤ 2 * ((m : ℝ) - (r : ℝ)) - 1 := by linarith
      have hne : r ≠ m := hlt.ne
      simp [h1, h2, hne]
    · norm_num
    · have hle : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hgt
      have h1 : ¬ 0 ≤ 2 * ((m : ℝ) - (r : ℝ)) + 1 := not_le.mpr (by linarith)
      have h2 : ¬ 0 ≤ 2 * ((m : ℝ) - (r : ℝ)) - 1 := not_le.mpr (by linarith)
      have hne : r ≠ m := hgt.ne'
      simp [h1, h2, hne]
  rw [hpoint, cubeExpect_card_filter_true_eq S m, hScard, Real.centralBinomHalf_def,
    Nat.centralBinom_eq_two_mul_choose]
  have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [pow_mul]
    norm_num
  rw [hpow]

/-- Exact dichotomous correlation formula for `majOn L` when `L.card = 2 * m + 1`:
$$\mathbb{E}_{x \in \Omega_\iota}[\mathrm{Maj}_L(x)\,\sigma(x_\ell)] =
  \begin{cases} \mathrm{Real.centralBinomHalf}\;m & \text{if } \ell \in L, \\
  0 & \text{if } \ell \notin L. \end{cases}$$ -/
theorem cubeExpect_majOn_mul_boolSign {L : Finset ι} {m : ℕ} (hL : L.card = 2 * m + 1) (ℓ : ι)
    [Decidable (ℓ ∈ L)] :
    cubeExpect (fun x : Ω[ι] ↦ majOn L x * σ (x ℓ)) =
      if ℓ ∈ L then Real.centralBinomHalf m else 0 := by
  by_cases hℓ : ℓ ∈ L
  · simp [hℓ, cubeExpect_majOn_mul_boolSign_of_mem hL hℓ]
  · simp [hℓ, cubeExpect_majOn_mul_boolSign_of_notMem hℓ]

end MajorityCorrelation

/-! ### 2. Set Systems from Balanced Boolean $k$-Juntas (Section 3, lines 253–286) -/

section FirstProofConstruction

variable {N k : ℕ}

/-- Predicate characterizing the candidate pairs `(j, f)` in the first proof (Section 3, lines
255–261 of `arXiv:2608.06872v1`):
1. `f` is Boolean-valued ($f : \Omega[\mathrm{Fin}\;N] \to \{\pm 1\}$),
2. `f` is a $k$-junta supported on a set `J` of size at most `k` with $j \notin J$,
3. `f` is balanced ($\mathbb{E}[f(x)] = 0$). -/
def IsFirstProofJunta (k : ℕ) (j : Fin N) (f : Ω[Fin N] → ℝ) : Prop :=
  IsBoolValued f ∧
    (∃ J : Finset (Fin N), J.card ≤ k ∧ j ∉ J ∧ DependsOnlyOn J f) ∧
    cubeExpect f = 0

/-- Definitional unfolding of `IsFirstProofJunta`. -/
theorem isFirstProofJunta_def (k : ℕ) (j : Fin N) (f : Ω[Fin N] → ℝ) :
    IsFirstProofJunta k j f =
      (IsBoolValued f ∧
        (∃ J : Finset (Fin N), J.card ≤ k ∧ j ∉ J ∧ DependsOnlyOn J f) ∧
        cubeExpect f = 0) :=
  rfl

/-- Characterization of `IsFirstProofJunta`. -/
@[simp, grind =]
theorem isFirstProofJunta_iff {k : ℕ} {j : Fin N} {f : Ω[Fin N] → ℝ} :
    IsFirstProofJunta k j f ↔
      IsBoolValued f ∧
        (∃ J : Finset (Fin N), J.card ≤ k ∧ j ∉ J ∧ DependsOnlyOn J f) ∧
        cubeExpect f = 0 :=
  Iff.rfl

/-- Any candidate `(j, f)` satisfying `IsFirstProofJunta k j f` has zero correlation with its own
designated coordinate $x_j$: $\mathbb{E}[f(x)\,\sigma(x_j)] = 0$. -/
theorem IsFirstProofJunta.cubeExpect_mul_self_coord {j : Fin N} {f : Ω[Fin N] → ℝ}
    (hf : IsFirstProofJunta k j f) :
    cubeExpect (fun x : Ω[Fin N] ↦ f x * σ (x j)) = 0 := by
  rcases hf with ⟨_, ⟨J, _, hjJ, hdep⟩, _⟩
  have hnot : ¬ ({j} : Finset (Fin N)) ⊆ J := fun hsub ↦ hjJ (hsub (Finset.mem_singleton_self j))
  have h0 := (dependsOnlyOn_iff_fourierCoeff_eq_zero.mp hdep) {j} hnot
  simpa only [fourierCoeff_def, cubeInner_def, walshChar_singleton] using h0

/-- For any odd-sized coordinate subset $L \subseteq \mathrm{Fin}\;N$ with $|L| = 2m + 1 \le k$ and
any coordinate $j \notin L$, the pair $(j, \mathrm{Maj}_L)$ satisfies `IsFirstProofJunta k j`. -/
theorem isFirstProofJunta_majOn {L : Finset (Fin N)} {m : ℕ} (hL : L.card = 2 * m + 1)
    (hle : L.card ≤ k) {j : Fin N} (hj : j ∉ L) :
    IsFirstProofJunta k j (majOn L) :=
  ⟨isBoolValued_majOn L, ⟨L, hle, hj, dependsOnlyOn_majOn L⟩, cubeExpect_majOn_of_card_eq hL⟩

/-- The candidate type of the first proof (Section 3, lines 255–261 of `arXiv:2608.06872v1`),
consisting of pairs $a = (j, f)$ where $j \in \mathrm{Fin}\;N$ and $f : \Omega[\mathrm{Fin}\;N] \to
\{\pm 1\}$ satisfies `IsFirstProofJunta k j f`. -/
def FirstProofCandidate (N k : ℕ) : Type :=
  {p : Fin N × (Ω[Fin N] → ℝ) // IsFirstProofJunta k p.1 p.2}

/-- The designated coordinate $j \in \mathrm{Fin}\;N$ of a first-proof candidate $a = (j, f)$. -/
def FirstProofCandidate.coord (a : FirstProofCandidate N k) : Fin N :=
  a.1.1

/-- The Boolean $k$-junta $f : \Omega[\mathrm{Fin}\;N] \to \{\pm 1\}$ of a first-proof candidate
$a = (j, f)$. -/
def FirstProofCandidate.fn (a : FirstProofCandidate N k) : Ω[Fin N] → ℝ :=
  a.1.2

/-- Proof that `a.fn` satisfies `IsFirstProofJunta k a.coord a.fn`. -/
theorem FirstProofCandidate.prop (a : FirstProofCandidate N k) :
    IsFirstProofJunta k a.coord a.fn :=
  a.2

@[ext]
theorem FirstProofCandidate.ext {a b : FirstProofCandidate N k}
    (hc : a.coord = b.coord) (hf : a.fn = b.fn) : a = b :=
  Subtype.ext (Prod.ext hc hf)

/-- The first subset $P_a = \{x \in \Omega : x_j = -1 \land f(x) = 1\}$ associated to a candidate
$a = (j, f)$ in Section 3 (line 270 of `arXiv:2608.06872v1`). -/
def firstProofSetP (j : Fin N) (f : Ω[Fin N] → ℝ) : Finset Ω[Fin N] := by
  classical exact Finset.univ.filter fun x : Ω[Fin N] ↦ σ (x j) = -1 ∧ f x = 1

/-- The second subset $Q_a = \{x \in \Omega : x_j = 1\}$ associated to a candidate $a = (j, f)$ in
Section 3 (line 271 of `arXiv:2608.06872v1`). -/
def firstProofSetQ (j : Fin N) : Finset Ω[Fin N] :=
  Finset.univ.filter fun x : Ω[Fin N] ↦ σ (x j) = 1

@[simp, grind =]
theorem mem_firstProofSetP (j : Fin N) (f : Ω[Fin N] → ℝ) (x : Ω[Fin N]) :
    x ∈ firstProofSetP j f ↔ σ (x j) = -1 ∧ f x = 1 := by
  classical
  simp [firstProofSetP]

@[simp, grind =]
theorem mem_firstProofSetQ (j : Fin N) (x : Ω[Fin N]) :
    x ∈ firstProofSetQ j ↔ σ (x j) = 1 := by
  simp [firstProofSetQ]

/-- The subsets $P_a$ and $Q_a$ of a candidate $a = (j, f)$ are disjoint because their elements
disagree on $x_j$ (line 273 of `arXiv:2608.06872v1`). -/
theorem disjoint_firstProofSetP_firstProofSetQ (j : Fin N) (f : Ω[Fin N] → ℝ) :
    Disjoint (firstProofSetP j f) (firstProofSetQ j) := by
  rw [Finset.disjoint_left]
  intro x hxP hxQ
  rw [mem_firstProofSetP] at hxP
  rw [mem_firstProofSetQ] at hxQ
  linarith [hxP.1, hxQ]

/-- When two candidates share the same designated coordinate $j = \ell$, the intersection
$P_{(j,f)} \cap Q_{(j,g)}$ is empty and has uniform measure `0` (line 285 of
`arXiv:2608.06872v1`). -/
theorem uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_eq (j : Fin N) (f : Ω[Fin N] → ℝ) :
    uniformMeasure (firstProofSetP j f ∩ firstProofSetQ j) = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty.mp (disjoint_firstProofSetP_firstProofSetQ j f),
    uniformMeasure_empty]

/-- **Intersection measure formula for $j \ne \ell$ (Section 3, lines 277–282 of
`arXiv:2608.06872v1`)**:
For any candidate $(j, f)$ satisfying `IsFirstProofJunta k j f` and any coordinate $\ell \ne j$,
$$\mu(P_{(j,f)} \cap Q_\ell) =
  \frac{1}{2}\,\mathbb{E}\left[\frac{1 + f(x)}{2} \cdot \frac{1 + \sigma(x_\ell)}{2}\right] =
  \frac{1 + \mathbb{E}[f(x)\,\sigma(x_\ell)]}{8}.$$ -/
theorem uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne {j ℓ : Fin N}
    {f : Ω[Fin N] → ℝ} (hf : IsFirstProofJunta k j f) (hne : j ≠ ℓ) :
    uniformMeasure (firstProofSetP j f ∩ firstProofSetQ ℓ) =
      (1 + cubeExpect (fun x : Ω[Fin N] ↦ f x * σ (x ℓ))) / 8 := by
  rcases hf with ⟨hbool, ⟨J, _, hjJ, hdep⟩, hbal⟩
  rw [uniformMeasure_boolCube_eq_cubeExpect]
  have hind :
      (fun x : Ω[Fin N] ↦ if x ∈ firstProofSetP j f ∩ firstProofSetQ ℓ then (1 : ℝ) else 0) =
        fun x : Ω[Fin N] ↦
          ((1 - σ (x j)) / 2) * ((1 + f x) / 2) * ((1 + σ (x ℓ)) / 2) := by
    funext x
    simp only [Finset.mem_inter, mem_firstProofSetP, mem_firstProofSetQ]
    rcases boolSign_eq_one_or_neg_one (x j) with hxj | hxj <;>
      rcases hbool x with hfx | hfx <;>
      rcases boolSign_eq_one_or_neg_one (x ℓ) with hxℓ | hxℓ <;>
      simp [hxj, hfx, hxℓ] <;> norm_num
  rw [hind]
  have hflip_zero :
      cubeExpect (fun x : Ω[Fin N] ↦ σ (x j) * (((1 + f x) / 2) * ((1 + σ (x ℓ)) / 2))) = 0 := by
    have hf_inv : ∀ x : Ω[Fin N], f (flipCoord j x) = f x := fun x ↦
      hdep fun i hi ↦ flipCoord_of_ne x (fun hEq ↦ hjJ (hEq ▸ hi))
    have hℓ_inv : ∀ x : Ω[Fin N], σ (flipCoord j x ℓ) = σ (x ℓ) := fun x ↦ by
      rw [flipCoord_of_ne x hne.symm]
    have hfl := cubeExpect_flipCoord j
      (fun x : Ω[Fin N] ↦ σ (x j) * (((1 + f x) / 2) * ((1 + σ (x ℓ)) / 2)))
    simp only [flipCoord_same, boolSign_not, hf_inv, hℓ_inv, neg_mul, cubeExpect_neg] at hfl
    linarith
  have hsplit :
      (fun x : Ω[Fin N] ↦ ((1 - σ (x j)) / 2) * ((1 + f x) / 2) * ((1 + σ (x ℓ)) / 2)) =
        fun x : Ω[Fin N] ↦
          (1 / 8 : ℝ) * ((1 + f x) + (σ (x ℓ) + f x * σ (x ℓ))) -
            (1 / 2 : ℝ) * (σ (x j) * (((1 + f x) / 2) * ((1 + σ (x ℓ)) / 2))) := by
    funext x
    ring
  have hxℓ_zero : cubeExpect (fun x : Ω[Fin N] ↦ σ (x ℓ)) = 0 := by
    have hfl := cubeExpect_flipCoord ℓ (fun x : Ω[Fin N] ↦ σ (x ℓ))
    simp only [flipCoord_same, boolSign_not, cubeExpect_neg] at hfl
    linarith
  rw [hsplit, cubeExpect_sub, cubeExpect_smul, cubeExpect_smul, hflip_zero, mul_zero, sub_zero,
    cubeExpect_add, cubeExpect_add, cubeExpect_add, cubeExpect_const, hbal, hxℓ_zero]
  ring

/-- The paired-set election on `FirstProofCandidate N k` constructed via Lemma 2.2 from
`firstProofSetP` and `firstProofSetQ` (Section 3, lines 276–285
of `arXiv:2608.06872v1`). -/
def firstProofElection (N k : ℕ) : Election (FirstProofCandidate N k) (Ω[Fin N] × Bool) :=
  pairedSetElection (IsWellOrder.linearOrder (WellOrderingRel (α := FirstProofCandidate N k)))
    (fun a ↦ firstProofSetP a.coord a.fn) (fun a ↦ firstProofSetQ a.coord)

/-- **Pairwise vote fraction in `firstProofElection` (Section 3, lines 283–285 of
`arXiv:2608.06872v1`)**:
In `firstProofElection N k`, for any distinct candidates $a = (j, f)$ and $b = (\ell, g)$
(whether $j \ne \ell$ or $j = \ell$),
$$\frac{1}{n}|(j, f) \succ (\ell, g)| =
  \frac{1}{2} + \frac{\mathbb{E}[f(x)\,\sigma(x_\ell)] - \mathbb{E}[g(x)\,\sigma(x_j)]}{16}.$$ -/
theorem firstProofElection_voteFraction {a b : FirstProofCandidate N k} (hne : a ≠ b) :
    (firstProofElection N k).voteFraction a b =
      1 / 2 +
        (cubeExpect (fun x : Ω[Fin N] ↦ a.fn x * σ (x b.coord)) -
          cubeExpect (fun x : Ω[Fin N] ↦ b.fn x * σ (x a.coord))) / 16 := by
  rw [firstProofElection, pairedSetElection_voteFraction _ _ _
    (fun c ↦ disjoint_firstProofSetP_firstProofSetQ c.coord c.fn) hne]
  by_cases hcoord : a.coord = b.coord
  · have ha0 : cubeExpect (fun x : Ω[Fin N] ↦ a.fn x * σ (x b.coord)) = 0 := by
      rw [← hcoord]
      exact a.prop.cubeExpect_mul_self_coord
    have hb0 : cubeExpect (fun x : Ω[Fin N] ↦ b.fn x * σ (x a.coord)) = 0 := by
      rw [hcoord]
      exact b.prop.cubeExpect_mul_self_coord
    have hP1 : uniformMeasure (firstProofSetP a.coord a.fn ∩ firstProofSetQ b.coord) = 0 := by
      rw [← hcoord]
      exact uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_eq a.coord a.fn
    have hP2 : uniformMeasure (firstProofSetP b.coord b.fn ∩ firstProofSetQ a.coord) = 0 := by
      rw [hcoord]
      exact uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_eq b.coord b.fn
    rw [hP1, hP2, ha0, hb0]
    ring
  · rw [uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne a.prop hcoord,
      uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne b.prop (Ne.symm hcoord)]
    ring

/-- **First-Proof Committee Lower Bound (Section 3, lines 287–298 of `arXiv:2608.06872v1`)**:
Let $k = 2m + 1$ be odd and $N > k(k + 1)$. In `firstProofElection N k`, for every committee
$S$ of at most $k$ candidates (`S.card ≤ k`), there exists a candidate $a \notin S$ such that for
all $b \in S$,
$$\frac{1}{n}|a \succ b| = \frac{1}{2} + \frac{\mathrm{Real.centralBinomHalf}\;m}{16} =
  \frac{1}{2} + \frac{1}{2^{k+3}} \binom{k-1}{(k-1)/2}.$$ -/
theorem first_proof_committee_lower_bound {N k m : ℕ} (hk : k = 2 * m + 1)
    (hN : k * (k + 1) < N) (S : Finset (FirstProofCandidate N k)) (hS : S.card ≤ k) :
    ∃ a : FirstProofCandidate N k, a ∉ S ∧
      ∀ b ∈ S,
        (firstProofElection N k).voteFraction a b =
          1 / 2 + Real.centralBinomHalf m / 16 := by
  classical
  -- Step 1: Extend `{b.coord | b ∈ S}` (of size ≤ k ≤ N) to a subset `L ⊆ Fin N` of size `k`.
  let coordsS : Finset (Fin N) := S.image FirstProofCandidate.coord
  have hcoords_le : coordsS.card ≤ k := Finset.card_image_le.trans hS
  have hk_le_N : k ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    nlinarith
  obtain ⟨L, hcoordsL, hLcard⟩ := Finset.exists_superset_card_eq hcoords_le hk_le_N
  -- Step 2: For each `b ∈ S`, choose a support `suppB b ⊆ Fin N` of size `≤ k`.
  choose suppB hsupp_card hcoord_notMem hsupp_dep using fun b : FirstProofCandidate N k ↦ b.prop.2.1
  let forbidden : Finset (Fin N) := L ∪ S.biUnion suppB
  have hforbidden_card : forbidden.card < N := by
    have hbi : (S.biUnion suppB).card ≤ k * k := by
      calc (S.biUnion suppB).card
        _ ≤ ∑ b ∈ S, (suppB b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ S, k := Finset.sum_le_sum fun b _ ↦ hsupp_card b
        _ = S.card * k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k * k := Nat.mul_le_mul_right k hS
    calc forbidden.card
      _ ≤ L.card + (S.biUnion suppB).card := Finset.card_union_le _ _
      _ ≤ k + k * k := Nat.add_le_add (le_of_eq hLcard) hbi
      _ = k * (k + 1) := by ring
      _ < N := hN
  have hnonempty : ((Finset.univ : Finset (Fin N)) \ forbidden).Nonempty :=
    Finset.nonempty_of_ne_empty fun h ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
  obtain ⟨j, hj⟩ := hnonempty
  have hj_not_forb : j ∉ forbidden := (Finset.mem_sdiff.mp hj).2
  have hj_not_L : j ∉ L := fun hjL ↦ hj_not_forb (Finset.mem_union_left _ hjL)
  have hj_not_supp : ∀ b ∈ S, j ∉ suppB b := fun b hb hjB ↦
    hj_not_forb (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hjB⟩))
  -- Step 3: Form candidate `a = (j, majOn L)` and verify `a ∉ S` and exact pairwise vote fraction.
  have hL_odd : L.card = 2 * m + 1 := hLcard.trans hk
  let a : FirstProofCandidate N k :=
    ⟨(j, majOn L), isFirstProofJunta_majOn hL_odd (le_of_eq hLcard) hj_not_L⟩
  have ha_notMem : a ∉ S := fun haS ↦
    hj_not_L (hcoordsL (Finset.mem_image_of_mem FirstProofCandidate.coord haS))
  refine ⟨a, ha_notMem, fun b hbS ↦ ?_⟩
  have hne : a ≠ b := fun hEq ↦ ha_notMem (hEq ▸ hbS)
  rw [firstProofElection_voteFraction hne]
  have hb_coord_L : b.coord ∈ L :=
    hcoordsL (Finset.mem_image_of_mem FirstProofCandidate.coord hbS)
  have hcorr_a : cubeExpect (fun x : Ω[Fin N] ↦ a.fn x * σ (x b.coord)) =
      Real.centralBinomHalf m :=
    cubeExpect_majOn_mul_boolSign_of_mem hL_odd hb_coord_L
  have hcorr_b : cubeExpect (fun x : Ω[Fin N] ↦ b.fn x * σ (x a.coord)) = 0 := by
    have hnot : ¬ ({j} : Finset (Fin N)) ⊆ suppB b := fun hsub ↦
      hj_not_supp b hbS (hsub (Finset.mem_singleton_self j))
    have h0 := (dependsOnlyOn_iff_fourierCoeff_eq_zero.mp (hsupp_dep b)) {j} hnot
    simpa only [fourierCoeff_def, cubeInner_def, walshChar_singleton,
      FirstProofCandidate.coord] using h0
  rw [hcorr_a, hcorr_b, sub_zero]

end FirstProofConstruction

end Papers.arxiv_2608_06872
