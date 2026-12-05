module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Error correction methods
   based on two-faced processes", arXiv:2601.06447 (v1), https://arxiv.org/abs/2601.06447.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06447.ErasureChannelBounds

/-!
# Binary Symmetric Channel Code $Code_{BSC}$ and Theorem 3

This module formalizes Section 3.B (lines 377–415) of Boris Ryabko, *"Error correction methods
based on two-faced processes"* (`arXiv:2601.06447v1`):

1. **BSC Channel Model, Threshold $\Delta$ (eq. (12)), and Decoder $Code_{BSC}$ (eq. (13))**
   (`bscTransmit`, `bscThresholdCond`, `bscDelta`, `bscNuPrime`, `bscPreDecode`, `bscDecode`):
   Defines transmission over a Binary Symmetric Channel with crossover probability $\pi$, the
   likelihood-ratio threshold $\Delta$ from eq. (12), the local zero-count statistic $\nu'_i$, and
   the two-step $Code_{BSC}$ decoder $v^* \mapsto v' \mapsto x' = \psi_{l,w}(v')$.
2. **Exact Isolated-Window Error Law and Repaired Theorem 3** (`bscIsolatedWindowErrorProb`,
   `bscIsolatedWindowErrorProb_eq_binomial`, `bscIsolatedBER`, `thm3_bsc_ber_isolated_bound`,
   `bscBER`, `thm3_bsc_ber_full_bound`):
   Proves the exact isolated-window per-position error identity matching the two cases in the proof
   of Theorem 3 (lines 409–410, with the full upper summation limit $l + 1$ for the $\nu'_i = l + 1$
   boundary term), the resulting isolated-window BER bound, and the full i.i.d. BSC BER bound
   incorporating the neighbor-corruption term $1 - (1 - \pi)^{2l}$.
3. **Counterexample to the Unguarded Literal Printed Eq. (14)**
   (`thm3_isolated_exceeds_printed_eq14`, `thm3_literal_eq14_counterexample`):
   Proves that the isolated-window error probability exceeds the printed inner sum (which stops at
   $i = l$) by $\pi (1 - p)^{l+1} > 0$, and exhibits a concrete compiling counterexample
   ($l = 2, n = 5, p = 99/100 \in (1/2, 1), \pi = 1/50 \in (0, 1/2)$) where the full i.i.d. bit
   error rate `bscBER` strictly exceeds the literal unguarded right-hand side of eq. (14).
4. **Hoeffding Exponential Bound for $Code_{BSC}$** (`bsc_isolated_window_hoeffding_bound`):
   Applies Claim 1 (`claim1_hoeffding_lower_tail` and `claim1_hoeffding_upper_tail`) to both
   binomial tails of Theorem 3 (lines 412–414).
-/

@[expose] public section

namespace Papers.arxiv_2601_06447

open Filter Finset
open scoped BigOperators Topology

/-! ### Section 3.B: BSC Transmission, Threshold $\Delta$ (eq. (12)), and $Code_{BSC}$ (eq. (13)) -/

/-- Transmission of a binary word $v \in \{0, 1\}^n$ over a Binary Symmetric Channel with error mask
$e \in \{0, 1\}^n$: coordinate $i$ is flipped ($v^*_i = \overline{v_i}$) when `e i = true`, and
unchanged ($v^*_i = v_i$) when `e i = false`. -/
def bscTransmit {n : ℕ} (v e : Fin n → Bool) (i : Fin n) : Bool :=
  if e i then !(v i) else v i

@[simp]
lemma bscTransmit_false {n : ℕ} (v e : Fin n → Bool) (i : Fin n) (h : e i = false) :
    bscTransmit v e i = v i := by
  simp [bscTransmit, h]

@[simp]
lemma bscTransmit_true {n : ℕ} (v e : Fin n → Bool) (i : Fin n) (h : e i = true) :
    bscTransmit v e i = !(v i) := by
  simp [bscTransmit, h]

/-- Likelihood inequality in the definition of $\Delta$ (eq. (12), Section 3.B, line 383):
$(1 - \pi) p^s (1 - p)^{l+1-s} \ge \pi (1 - p)^s p^{l+1-s}$. -/
def bscThresholdCond (p π : ℝ) (l s : ℕ) : Prop :=
  π * (1 - p) ^ s * p ^ (l + 1 - s) ≤ (1 - π) * p ^ s * (1 - p) ^ (l + 1 - s)

noncomputable instance instDecidableBscThresholdCond (p π : ℝ) (l s : ℕ) :
    Decidable (bscThresholdCond p π l s) :=
  Classical.propDecidable _

/-- The threshold $\Delta$ from eq. (12) (Section 3.B, line 383):
$$\Delta = \min \{ s \in \{1, \dots, l + 1\} \mid
  (1 - \pi) p^s (1 - p)^{l+1-s} \ge \pi (1 - p)^s p^{l+1-s} \},$$
defaulting to $l + 1$ if the set is empty. -/
noncomputable def bscDelta (p π : ℝ) (l : ℕ) : ℕ :=
  if h : ((Finset.Icc 1 (l + 1)).filter fun s ↦ bscThresholdCond p π l s).Nonempty then
    ((Finset.Icc 1 (l + 1)).filter fun s ↦ bscThresholdCond p π l s).min' h
  else
    l + 1

lemma bscDelta_le (p π : ℝ) (l : ℕ) : bscDelta p π l ≤ l + 1 := by
  unfold bscDelta
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    exact hmem.1.2
  · exact le_rfl

lemma one_le_bscDelta (p π : ℝ) (l : ℕ) : 1 ≤ bscDelta p π l := by
  unfold bscDelta
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    exact hmem.1.1
  · omega

/-- For $p \in (1/2, 1)$ and $\pi \le 1/2$, $s = l + 1$ always satisfies `bscThresholdCond`, so the
set in eq. (12) is nonempty and $\Delta = \text{bscDelta } p \, \pi \, l$ satisfies
`bscThresholdCond p π l (bscDelta p π l)`. -/
theorem bscThresholdCond_bscDelta {p π : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hπ : π ≤ 1 / 2) (l : ℕ) :
    bscThresholdCond p π l (bscDelta p π l) := by
  have hl1 : bscThresholdCond p π l (l + 1) := by
    unfold bscThresholdCond
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hq : 0 ≤ 1 - p := by linarith
    have hqp : 1 - p ≤ p := by linarith
    have hpow : (1 - p) ^ (l + 1) ≤ p ^ (l + 1) := pow_le_pow_left₀ hq hqp (l + 1)
    have hpow_nn : 0 ≤ (1 - p) ^ (l + 1) := pow_nonneg hq (l + 1)
    nlinarith
  have hne : ((Finset.Icc 1 (l + 1)).filter fun s ↦ bscThresholdCond p π l s).Nonempty := by
    refine ⟨l + 1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, hl1⟩
  unfold bscDelta
  simp only [hne, ↓reduceDIte]
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hmem
  exact hmem.2

/-- The statistic $\nu'_i = \nu_0^{l, v^*_{i-l}\dots v^*_{i-1}}(\psi_{l, v^*_{i-l}\dots v^*_{i-1}}
(v^*_i \dots v^*_{i+l}))$ in $Code_{BSC}$ (Section 3.B, line 387) for $i + l < n$. -/
def bscNuPrime {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool) (i : ℕ) (hi : i + l < n) : ℕ :=
  nuCount false (historyWindow w vStar ⟨i, by omega⟩) (subwordWindow vStar i hi)

/-- First stage $v^* \mapsto v'$ of $Code_{BSC}$ using threshold $\Delta \in \mathbb{N}$
(eq. (13), Section 3.B, lines 386–398): for $i + l < n$ (1-indexed $i = 1, \dots, n - l$),
$v'_i = v^*_i$ if $\nu'_i \ge \Delta$ and $\overline{v^*_i}$ otherwise; for trailing positions
$i + l \ge n$, $v'_i = v^*_i$. -/
def bscPreDecodeWithDelta (Δ : ℕ) {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool)
    (i : Fin n) : Bool :=
  if hi : i.1 + l < n then
    if Δ ≤ bscNuPrime w vStar i.1 hi then vStar i else !(vStar i)
  else
    vStar i

/-- Two-step $Code_{BSC}$ decoder with threshold $\Delta$:
$v^* \mapsto v' \mapsto x' = \psi_{l,w}(v')$. -/
def bscDecodeWithDelta (Δ : ℕ) {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool) :
    Fin n → Bool :=
  psi w (bscPreDecodeWithDelta Δ w vStar)

/-- First stage $v^* \mapsto v'$ of $Code_{BSC}$ using the threshold
$\Delta = \text{bscDelta } p \, \pi \, l$ from eq. (12). -/
noncomputable def bscPreDecode (p π : ℝ) {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool)
    (i : Fin n) : Bool :=
  bscPreDecodeWithDelta (bscDelta p π l) w vStar i

/-- Complete two-step $Code_{BSC}$ decoder (Section 3.B, lines 380–399). -/
noncomputable def bscDecode (p π : ℝ) {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool) :
    Fin n → Bool :=
  bscDecodeWithDelta (bscDelta p π l) w vStar

/-! ### Exact Evaluation of $\nu'_i$ When Neighboring Positions Are Unflipped -/

/-- When all $2l$ neighboring positions $m \in \text{ecNeighborFinset } l \, i$ are unflipped
(`e m = false`), the statistic $\nu'_i$ in $Code_{BSC}$ equals the number of zeros in
$(x_i, \dots, x_{i+l})$ if $e_i = \text{false}$ ($v^*_i = v_i$), and $(l + 1)$ minus that number if
$e_i = \text{true}$ ($v^*_i = \overline{v_i}$). -/
theorem bscNuPrime_bscTransmit_phi {l n : ℕ} (w : Fin l → Bool) (x e : Fin n → Bool)
    (i : Fin n) (hi : i.1 + l < n) (hmask : ∀ m ∈ ecNeighborFinset l i, e m = false) :
    bscNuPrime w (bscTransmit (phi w x) e) i.1 hi =
      if e i then
        (l + 1) - countBit false (subwordWindow x i.1 hi)
      else
        countBit false (subwordWindow x i.1 hi) := by
  have hfin : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
  have hhist :
      historyWindow w (bscTransmit (phi w x) e) ⟨i.1, by omega⟩ =
        historyWindow w (phi w x) i := by
    rw [hfin]; ext j; rw [historyWindow_def, historyWindow_def, extendWithPrefix_def,
      extendWithPrefix_def]
    by_cases hlt : i.1 + j.1 < l
    · simp [hlt]
    · have hsub : i.1 + j.1 - l < n := by omega
      simp only [hlt, ↓reduceDIte, hsub]
      have hem := hmask ⟨i.1 + j.1 - l, hsub⟩
        (mem_ecNeighborFinset_of_bounds i _ hsub (by omega) (by omega) (by omega))
      simp [bscTransmit, hem]
  have hpsi_sub :
      psi (historyWindow w (phi w x) i) (subwordWindow (phi w x) i.1 hi) =
        subwordWindow x i.1 hi := by
    ext k
    have hstep := psi_subwordWindow w (phi w x) i.1 hi k
    rw [hfin] at hstep; rw [hstep, psi_phi]; rfl
  have hnu_sub :
      nuCount false (historyWindow w (phi w x) i) (subwordWindow (phi w x) i.1 hi) =
        countBit false (subwordWindow x i.1 hi) := by
    rw [nuCount_def, hpsi_sub]
  unfold bscNuPrime; rw [hhist]
  cases hei : e i
  · have hsub_eq :
        subwordWindow (bscTransmit (phi w x) e) i.1 hi = subwordWindow (phi w x) i.1 hi := by
      ext k; rw [subwordWindow_def, subwordWindow_def]
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hidx : (⟨i.1 + k.1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rw [hidx]; simp [bscTransmit, hei]
      · have hlt : i.1 + k.1 < n := by omega
        have hem := hmask ⟨i.1 + k.1, hlt⟩
          (mem_ecNeighborFinset_of_bounds i _ hlt (by omega) (by omega) (by omega))
        simp [bscTransmit, hem]
    rw [hsub_eq, hnu_sub]; simp
  · have hsub_eq :
        subwordWindow (bscTransmit (phi w x) e) i.1 hi =
          flipFirstBit (subwordWindow (phi w x) i.1 hi) := by
      ext k; rw [subwordWindow_def, flipFirstBit_def, subwordWindow_def]
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp only [hk0, ↓reduceIte]
        have hidx : (⟨i.1 + 0, by omega⟩ : Fin n) = i := by ext; simp
        rw [hidx]; simp [bscTransmit, hei]
      · have hk_ne : k.1 ≠ 0 := by omega
        have hlt : i.1 + k.1 < n := by omega
        simp only [hk_ne, ↓reduceIte]
        have hem := hmask ⟨i.1 + k.1, hlt⟩
          (mem_ecNeighborFinset_of_bounds i _ hlt (by omega) (by omega) (by omega))
        simp [bscTransmit, hem]
    rw [hsub_eq, nuCount_false_flipFirstBit, hnu_sub]; simp

/-- When all $2l$ neighboring positions $m \in \text{ecNeighborFinset } l \, i$ are unflipped, a
pre-decoding error `bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i` at an
interior position $i + l < n$ occurs if and only if either:
- $e_i = \text{false}$ and $\text{countBit false } (x_i, \dots, x_{i+l}) < \Delta$, or
- $e_i = \text{true}$ and $\Delta \le (l + 1) - \text{countBit false } (x_i, \dots, x_{i+l})$. -/
theorem bscPreDecodeWithDelta_ne_iff_of_neighbors_intact {l n : ℕ} (Δ : ℕ) (w : Fin l → Bool)
    (x e : Fin n → Bool) (i : Fin n) (hi : i.1 + l < n)
    (hmask : ∀ m ∈ ecNeighborFinset l i, e m = false) :
    (bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i) ↔
      (if e i then
        Δ ≤ (l + 1) - countBit false (subwordWindow x i.1 hi)
      else
        countBit false (subwordWindow x i.1 hi) < Δ) := by
  unfold bscPreDecodeWithDelta
  simp only [hi, ↓reduceDIte]
  rw [bscNuPrime_bscTransmit_phi w x e i hi hmask]
  cases hei : e i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hle : Δ ≤ countBit false (subwordWindow x i.1 hi) <;>
      cases hbit : phi w x i <;> simp_all [bscTransmit]
  · simp only [↓reduceIte]
    by_cases hle : Δ ≤ l + 1 - countBit false (subwordWindow x i.1 hi) <;>
      cases hbit : phi w x i <;> simp_all [bscTransmit]

/-! ### Theorem 3: Isolated-Window and Full i.i.d. BSC Error Bounds -/

/-- Exact conditional pre-decoding error probability at an interior coordinate $i + l < n$ given
that the $2l$ neighboring positions in the window are unflipped (Proof of Theorem 3,
lines 409–410):
- First term ($e_i = \text{false}$): $(1 - \pi) \mathbb{P}(\nu'_i < \Delta)$
- Second term ($e_i = \text{true}$): $\pi \mathbb{P}(\nu'_i \ge \Delta)$. -/
noncomputable def bscIsolatedWindowErrorProb (Δ l : ℕ) (p π : ℝ) : ℝ :=
  (1 - π) * (∑ x : Fin (l + 1) → Bool,
      if countBit false x < Δ then bernoulliWordProb p x else 0) +
    π * (∑ x : Fin (l + 1) → Bool,
      if Δ ≤ (l + 1) - countBit false x then bernoulliWordProb p x else 0)

/-- Exact binomial expansion of `bscIsolatedWindowErrorProb Δ l p π` for $\Delta \le l + 1$:
$$(1 - \pi) \sum_{k=0}^{\Delta - 1} \binom{l+1}{k} p^k (1 - p)^{l+1-k} +
  \pi \sum_{k=\Delta}^{l+1} \binom{l+1}{k} (1 - p)^k p^{l+1-k}.$$ -/
theorem bscIsolatedWindowErrorProb_eq_binomial (Δ l : ℕ) (hΔ : Δ ≤ l + 1) (p π : ℝ) :
    bscIsolatedWindowErrorProb Δ l p π =
      (1 - π) * (∑ k ∈ Finset.range Δ,
        (Nat.choose (l + 1) k : ℝ) * p ^ k * (1 - p) ^ (l + 1 - k)) +
      π * (∑ k ∈ Finset.Icc Δ (l + 1),
        (Nat.choose (l + 1) k : ℝ) * (1 - p) ^ k * p ^ (l + 1 - k)) := by
  unfold bscIsolatedWindowErrorProb
  congr 1
  · congr 1
    rw [sum_bernoulliWordProb_filter_countBit_false (l + 1) p (· < Δ)]
    congr 1; ext k; simp; omega
  · congr 1
    let complEquiv : (Fin (l + 1) → Bool) ≃ (Fin (l + 1) → Bool) :=
      { toFun := fun u j ↦ !(u j)
        invFun := fun u j ↦ !(u j)
        left_inv := fun u ↦ by ext j; simp
        right_inv := fun u ↦ by ext j; simp }
    have hprob_compl : ∀ u : Fin (l + 1) → Bool,
        bernoulliWordProb p (complEquiv u) = bernoulliWordProb (1 - p) u := fun u ↦ by
      rw [bernoulliWordProb_eq_pow_countBit, bernoulliWordProb_eq_pow_countBit]
      change p ^ countBit false (fun j ↦ !(u j)) * (1 - p) ^ countBit true (fun j ↦ !(u j)) = _
      rw [countBit_not, countBit_not, Bool.not_false, Bool.not_true]; ring
    have hcount_compl : ∀ u : Fin (l + 1) → Bool,
        (l + 1) - countBit false (complEquiv u) = countBit false u := fun u ↦ by
      have hsum := countBit_false_add_countBit_true u
      change (l + 1) - countBit false (fun j ↦ !(u j)) = countBit false u
      rw [countBit_not, Bool.not_false]; omega
    rw [← Equiv.sum_comp complEquiv
      (fun u ↦ if Δ ≤ (l + 1) - countBit false u then bernoulliWordProb p u else 0)]
    simp_rw [hcount_compl, hprob_compl]
    rw [sum_bernoulliWordProb_filter_countBit_false (l + 1) (1 - p) (fun k ↦ Δ ≤ k)]
    have hfilt : (Finset.range (l + 2)).filter (fun k ↦ Δ ≤ k) = Finset.Icc Δ (l + 1) := by
      ext k; simp; omega
    rw [hfilt]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma card_filter_lt_and_ge {l n : ℕ} (hln : l ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 + l < n).card = n - l ∧
    (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + l < n)).card = l := by
  have hlt : (Finset.univ.filter fun i : Fin n ↦ i.1 + l < n).card = n - l := by
    let emb : Fin (n - l) ↪ Fin n :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦
        Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)⟩
    have hmap : (Finset.univ : Finset (Fin (n - l))).map emb =
        Finset.univ.filter fun i : Fin n ↦ i.1 + l < n := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨by rintro ⟨j, rfl⟩; change j.1 + l < n; omega,
        fun hi ↦ ⟨⟨i.1, by omega⟩, by ext; rfl⟩⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨hlt, ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n ↦ i.1 + l < n)
  rw [hlt, Finset.card_univ, Fintype.card_fin] at hsum; omega

/-- Expected bit error rate in the isolated-window BSC model (where each position $i$ is evaluated
against a single-coordinate channel flip $e_i \sim \text{Bernoulli}(\pi)$ with intact neighbors, as
analyzed in the Proof of Theorem 3, lines 409–410). -/
noncomputable def bscIsolatedBER (l n : ℕ) (p π : ℝ) : ℝ :=
  ((l + 1 : ℝ) / (n : ℝ)) *
    ∑ i : Fin n,
      if i.1 + l < n then
        bscIsolatedWindowErrorProb (bscDelta p π l) l p π
      else
        π

/-- **Theorem 3 (Isolated-Window Form)** (Section 3.B, lines 401–410):
In the isolated-window model analyzed in the proof of Theorem 3 (with the complete upper summation
limit $l + 1$ in the second sum):
$$
BER_{\text{iso}}(Code_{BSC}) =
  \Bigg( \Big( (1 - \pi) \sum_{i=0}^{\Delta - 1} \binom{l+1}{i} p^i (1 - p)^{l+1-i}
    + \pi \sum_{i=\Delta}^{l+1} \binom{l+1}{i} (1 - p)^i p^{l+1-i} \Big) (1 - l/n)
    + \pi \frac{l}{n} \Bigg) (l + 1).
$$ -/
theorem thm3_bsc_ber_isolated_bound {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (p π : ℝ) :
    bscIsolatedBER l n p π =
      (((1 - π) * (∑ i ∈ Finset.range (bscDelta p π l),
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) +
        π * (∑ i ∈ Finset.Icc (bscDelta p π l) (l + 1),
          (Nat.choose (l + 1) i : ℝ) * (1 - p) ^ i * p ^ (l + 1 - i))) *
        (1 - (l : ℝ) / (n : ℝ)) + π * ((l : ℝ) / (n : ℝ))) * (l + 1 : ℝ) := by
  obtain ⟨hcard_lt, hcard_ge⟩ := card_filter_lt_and_ge hln
  unfold bscIsolatedBER
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge,
    nsmul_eq_mul, nsmul_eq_mul,
    bscIsolatedWindowErrorProb_eq_binomial (bscDelta p π l) l (bscDelta_le p π l) p π]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hln]; field_simp [hn_ne]

/-- Expected bit error rate $BER(Code_{BSC})$ under the full i.i.d. BSC channel across uniform
$l$-bit prefixes $w \in \{0, 1\}^l$, source words $x \sim B(p)^n$, and i.i.d. channel flip masks
$e \sim B(1 - \pi)^n$. -/
noncomputable def bscBERWithDelta (Δ l n : ℕ) (p π : ℝ) : ℝ :=
  (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)) *
    ∑ w : Fin l → Bool,
      ∑ x : Fin n → Bool, bernoulliWordProb p x *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ)

/-- Expected bit error rate $BER(Code_{BSC})$ with threshold
$\Delta = \text{bscDelta } p \, \pi \, l$ (Section 3, line 260 and Section 3.B, Theorem 3). -/
noncomputable def bscBER (l n : ℕ) (p π : ℝ) : ℝ :=
  bscBERWithDelta (bscDelta p π l) l n p π

/-- Per-coordinate pre-decoding error probability $\mathbb{P}(v'_i \ne v_i)$ in $Code_{BSC}$. -/
noncomputable def bscPositionErrorProb (Δ l n : ℕ) (p π : ℝ) (i : Fin n) : ℝ :=
  (2 : ℝ) ^ (-(l : ℤ)) *
    ∑ w : Fin l → Bool,
      ∑ x : Fin n → Bool, bernoulliWordProb p x *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          (if bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i
          then (1 : ℝ) else 0)

theorem bscBERWithDelta_le_sum_bscPositionErrorProb {Δ l n : ℕ} {p π : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    bscBERWithDelta Δ l n p π ≤
      ((l + 1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, bscPositionErrorProb Δ l n p π i := by
  have hprob_x : ∀ x : Fin n → Bool, 0 ≤ bernoulliWordProb p x := fun x ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hprob_e : ∀ e : Fin n → Bool, 0 ≤ bernoulliWordProb (1 - π) e := fun e ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hdist : ∀ (w : Fin l → Bool) (x e : Fin n → Bool),
      (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ) ≤
        ∑ i : Fin n, (l + 1 : ℝ) *
          (if bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i
          then (1 : ℝ) else 0) := fun w x e ↦ by
    rw [← Finset.mul_sum, ← hammingDist_eq_sum_ite]
    unfold bscDecodeWithDelta
    have hstep := hammingDist_psi_le w (bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e))
      (phi w x)
    rw [psi_phi] at hstep; exact_mod_cast hstep
  have he_step : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
      (∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
        (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ)) ≤
      ∑ i : Fin n, (l + 1 : ℝ) *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          (if bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i
          then (1 : ℝ) else 0) :=
    fun w x ↦ (Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (hdist w x e) (hprob_e e)).trans_eq (by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring)
  have hx_step : ∀ w : Fin l → Bool,
      (∑ x : Fin n → Bool, bernoulliWordProb p x *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ)) ≤
      ∑ i : Fin n, (l + 1 : ℝ) *
        ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (if bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i
            then (1 : ℝ) else 0) :=
    fun w ↦ (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (he_step w x) (hprob_x x)).trans_eq (by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun e _ ↦ by ring)
  unfold bscBERWithDelta bscPositionErrorProb
  have hw_step := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l → Bool)))
    fun w _ ↦ hx_step w).trans_eq Finset.sum_comm
  refine (mul_le_mul_of_nonneg_left hw_step
    (by positivity : 0 ≤ (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)))).trans_eq ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

/-- Upper bound on the per-coordinate error probability `bscPositionErrorProb` under the full i.i.d.
BSC channel: at trailing coordinates $i + l \ge n$ it equals $\pi$, and at interior coordinates
$i + l < n$ it is bounded by $(1 - \pi)^{2l} P_{\text{iso}} + (1 - (1 - \pi)^{2l}) \le
P_{\text{iso}} + (1 - (1 - \pi)^{2l})$. -/
theorem bscPositionErrorProb_le {Δ l n : ℕ} {p π : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (i : Fin n) :
    bscPositionErrorProb Δ l n p π i ≤
      if i.1 + l < n then
        bscIsolatedWindowErrorProb Δ l p π + (1 - (1 - π) ^ (2 * l))
      else
        π := by
  have hprob_x : ∀ x : Fin n → Bool, 0 ≤ bernoulliWordProb p x := fun x ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hprob_e : ∀ e : Fin n → Bool, 0 ≤ bernoulliWordProb (1 - π) e := fun e ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hpow_sum : (2 : ℝ) ^ (-(l : ℤ)) * (∑ _w : Fin l → Bool, (1 : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  have hcard_w :
      ((Finset.univ : Finset (Fin l → Bool)).card : ℝ) = ∑ _w : Fin l → Bool, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold bscPositionErrorProb
  by_cases hi : i.1 + l < n
  · simp only [hi, ↓reduceIte]
    have hpt_e : ∀ (w : Fin l → Bool) (x e : Fin n → Bool),
        (if bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i
        then (1 : ℝ) else 0) ≤
        (if (∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = false then
          if countBit false (subwordWindow x i.1 hi) < Δ then (1 : ℝ) else 0
        else 0) +
        (if (∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = true then
          if Δ ≤ (l + 1) - countBit false (subwordWindow x i.1 hi) then (1 : ℝ) else 0
        else 0) +
        (if ∀ m ∈ ecNeighborFinset l i, e m = false then 0 else 1) := by
      intro w x e
      by_cases hmask : ∀ m ∈ ecNeighborFinset l i, e m = false
      · have hiff := bscPreDecodeWithDelta_ne_iff_of_neighbors_intact Δ w x e i hi hmask
        cases hei : e i <;> simp [hei, hiff] <;> split_ifs <;> simp_all
      · simp [hmask]
        split_ifs <;> linarith
    have he_sum_le : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
        (∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          (if bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i
          then (1 : ℝ) else 0)) ≤
        (1 - π) * (if countBit false (subwordWindow x i.1 hi) < Δ then 1 else 0) +
        π * (if Δ ≤ (l + 1) - countBit false (subwordWindow x i.1 hi) then 1 else 0) +
        (1 - (1 - π) ^ (2 * l)) := by
      intro w x
      have h0 :
          (∑ e : Fin n → Bool,
            if (∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = false then
              bernoulliWordProb (1 - π) e
            else 0) ≤ 1 - π := by
        refine (Finset.sum_le_sum (g := fun e : Fin n → Bool ↦
          if (∀ m ∈ ({i} : Finset (Fin n)), e m = false) ∧
             (∀ m ∈ (∅ : Finset (Fin n)), e m = true) then
            bernoulliWordProb (1 - π) e
          else 0) fun e _ ↦ ?_).trans_eq ?_
        · have hpe := hprob_e e; split_ifs <;> simp_all
        · simpa using sum_bernoulliWordProb_cylinder (1 - π) {i} ∅ (Finset.disjoint_empty_right _)
      have h1 :
          (∑ e : Fin n → Bool,
            if (∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = true then
              bernoulliWordProb (1 - π) e
            else 0) ≤ π := by
        refine (Finset.sum_le_sum (g := fun e : Fin n → Bool ↦
          if (∀ m ∈ (∅ : Finset (Fin n)), e m = false) ∧
             (∀ m ∈ ({i} : Finset (Fin n)), e m = true) then
            bernoulliWordProb (1 - π) e
          else 0) fun e _ ↦ ?_).trans_eq ?_
        · have hpe := hprob_e e; split_ifs <;> simp_all
        · simpa using sum_bernoulliWordProb_cylinder (1 - π) ∅ {i} (Finset.disjoint_empty_left _)
      have h2 :
          (∑ e : Fin n → Bool,
            bernoulliWordProb (1 - π) e *
              (if ∀ m ∈ ecNeighborFinset l i, e m = false then (0 : ℝ) else 1)) ≤
          1 - (1 - π) ^ (2 * l) := by
        have hsum_eq :
            (∑ e : Fin n → Bool,
              bernoulliWordProb (1 - π) e *
                (if ∀ m ∈ ecNeighborFinset l i, e m = false then (0 : ℝ) else 1)) +
            (∑ e : Fin n → Bool,
              if (∀ m ∈ ecNeighborFinset l i, e m = false) ∧
                 (∀ m ∈ (∅ : Finset (Fin n)), e m = true) then
                bernoulliWordProb (1 - π) e
              else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans (sum_bernoulliWordProb n (1 - π))
          split_ifs <;> simp_all
        rw [sum_bernoulliWordProb_cylinder (1 - π) (ecNeighborFinset l i) ∅
          (Finset.disjoint_empty_right _)] at hsum_eq
        simp only [Finset.card_empty, pow_zero, mul_one] at hsum_eq
        have hpow_le : (1 - π) ^ (2 * l) ≤ (1 - π) ^ (ecNeighborFinset l i).card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (card_ecNeighborFinset_le l i hi)
        linarith
      refine (Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (hpt_e w x e) (hprob_e e)).trans ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ ?_) h2
      · refine (le_of_eq ?_).trans
          (mul_le_mul_of_nonneg_right h0 (by split_ifs <;> positivity))
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      · refine (le_of_eq ?_).trans
          (mul_le_mul_of_nonneg_right h1 (by split_ifs <;> positivity))
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (he_sum_le w x) (hprob_x x)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard_w, hpow_sum, one_mul]
    rw [sum_bernoulliWordProb_subwordWindow p i.1 hi
      (fun u ↦ (1 - π) * (if countBit false u < Δ then 1 else 0) +
        π * (if Δ ≤ (l + 1) - countBit false u then 1 else 0) +
        (1 - (1 - π) ^ (2 * l)))]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernoulliWordProb, one_mul]
    unfold bscIsolatedWindowErrorProb
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  · simp only [hi, ↓reduceIte]
    have htrail : ∀ (w : Fin l → Bool) (x e : Fin n → Bool),
        (if bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) i ≠ phi w x i
        then (1 : ℝ) else 0) =
        if e i = true then 1 else 0 := fun w x e ↦ by
      unfold bscPreDecodeWithDelta; simp only [hi, ↓reduceDIte]
      cases hei : e i <;> cases hbit : phi w x i <;> simp [bscTransmit, hei, hbit]
    simp_rw [htrail]
    have he_erased :
        (∑ e : Fin n → Bool,
          bernoulliWordProb (1 - π) e * (if e i = true then (1 : ℝ) else 0)) = π := by
      have h :
          (∑ e : Fin n → Bool,
            bernoulliWordProb (1 - π) e * (if e i = true then (1 : ℝ) else 0)) =
          ∑ e : Fin n → Bool,
            if (∀ m ∈ (∅ : Finset (Fin n)), e m = false) ∧
               (∀ m ∈ ({i} : Finset (Fin n)), e m = true) then
              bernoulliWordProb (1 - π) e
            else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by by_cases h : e i = true <;> simp [h]
      rw [h, sum_bernoulliWordProb_cylinder (1 - π) ∅ {i} (Finset.disjoint_empty_left _)]
      simp
    simp_rw [he_erased, ← Finset.sum_mul, sum_bernoulliWordProb]
    rw [← mul_assoc, hpow_sum, one_mul]

/-- **Theorem 3 (Full i.i.d. BSC Form)** (Section 3.B, lines 401–410):
For a Bernoulli source $B(p)$ with $p \in [0, 1]$ transmitted over a Binary Symmetric Channel with
error probability $\pi \in [0, 1]$ and decoded by $Code_{BSC}$ with memory $1 \le l \le n$:
$$
BER(Code_{BSC}) \le
  \Bigg( \Big( (1 - \pi) \sum_{i=0}^{\Delta - 1} \binom{l+1}{i} p^i (1 - p)^{l+1-i}
    + \pi \sum_{i=\Delta}^{l+1} \binom{l+1}{i} (1 - p)^i p^{l+1-i}
    + (1 - (1 - \pi)^{2l}) \Big) (1 - l/n)
    + \pi \frac{l}{n} \Bigg) (l + 1).
$$ -/
theorem thm3_bsc_ber_full_bound {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {p π : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    bscBER l n p π ≤
      (((1 - π) * (∑ i ∈ Finset.range (bscDelta p π l),
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) +
        π * (∑ i ∈ Finset.Icc (bscDelta p π l) (l + 1),
          (Nat.choose (l + 1) i : ℝ) * (1 - p) ^ i * p ^ (l + 1 - i)) +
        (1 - (1 - π) ^ (2 * l))) *
        (1 - (l : ℝ) / (n : ℝ)) + π * ((l : ℝ) / (n : ℝ))) * (l + 1 : ℝ) := by
  obtain ⟨hcard_lt, hcard_ge⟩ := card_filter_lt_and_ge hln
  unfold bscBER
  have hstep1 := bscBERWithDelta_le_sum_bscPositionErrorProb (Δ := bscDelta p π l) (l := l) (n := n)
    hp0 hp1 hπ0 hπ1
  have hstep2 :
      (∑ i : Fin n, bscPositionErrorProb (bscDelta p π l) l n p π i) ≤
        ((n - l : ℕ) : ℝ) *
          (bscIsolatedWindowErrorProb (bscDelta p π l) l p π + (1 - (1 - π) ^ (2 * l))) +
        (l : ℝ) * π := by
    refine (Finset.sum_le_sum fun i _ ↦ bscPositionErrorProb_le hp0 hp1 hπ0 hπ1 i).trans_eq ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge,
      nsmul_eq_mul, nsmul_eq_mul]
  refine (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))).trans_eq ?_
  rw [bscIsolatedWindowErrorProb_eq_binomial (bscDelta p π l) l (bscDelta_le p π l) p π,
    Nat.cast_sub hln]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-! ### Discrepancy Analysis and Counterexample to Unguarded Printed Eq. (14) -/

/-- Literal printed right-hand side of eq. (14) (Section 3.B, lines 404–407), where the second sum
stops at $i = l$ instead of $i = l + 1$ and the neighbor-corruption term is omitted. -/
noncomputable def bscPrintedEq14Bound (Δ l n : ℕ) (p π : ℝ) : ℝ :=
  (((1 - π) * (∑ i ∈ Finset.range Δ,
      (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) +
    π * (∑ i ∈ Finset.Icc Δ l,
      (Nat.choose (l + 1) i : ℝ) * (1 - p) ^ i * p ^ (l + 1 - i))) *
    (1 - (l : ℝ) / (n : ℝ)) + π * ((l : ℝ) / (n : ℝ))) * (l + 1 : ℝ)

/-- For every $1 \le \Delta \le l + 1$, the exact isolated-window error probability
`bscIsolatedWindowErrorProb Δ l p π` exceeds the printed inner bracket in eq. (14) by the missing
$i = l + 1$ term $\pi (1 - p)^{l+1} > 0$. -/
theorem thm3_isolated_exceeds_printed_eq14 {Δ l : ℕ} (hΔ : Δ ≤ l + 1) (p π : ℝ) :
    bscIsolatedWindowErrorProb Δ l p π -
      ((1 - π) * (∑ i ∈ Finset.range Δ,
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) +
        π * (∑ i ∈ Finset.Icc Δ l,
          (Nat.choose (l + 1) i : ℝ) * (1 - p) ^ i * p ^ (l + 1 - i))) =
      π * (1 - p) ^ (l + 1) := by
  rw [bscIsolatedWindowErrorProb_eq_binomial Δ l hΔ p π]
  have hsplit : Finset.Icc Δ (l + 1) = insert (l + 1) (Finset.Icc Δ l) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : l + 1 ∉ Finset.Icc Δ l := by rw [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot_mem]; simp; ring

/-- **Counterexample to the literal unguarded eq. (14)**:
On genuine carriers satisfying every standing assumption of Theorem 3 ($l = 2, n = 5$, so
$1 \le l < n$; Bernoulli source parameter $p = 99/100 \in (1/2, 1)$; BSC crossover probability
$\pi = 1/50 \in (0, 1/2)$; threshold $\Delta = \text{bscDelta } (99/100) \, (1/50) \, 2 = 2$), the
true bit error rate `bscBER 2 5 (99/100) (1/50)` is strictly greater than the literal printed
right-hand side of eq. (14). -/
theorem thm3_literal_eq14_counterexample :
    let l : ℕ := 2
    let n : ℕ := 5
    let p : ℝ := 99 / 100
    let π : ℝ := 1 / 50
    1 / 2 < p ∧ p < 1 ∧ 0 < π ∧ π < 1 / 2 ∧
    bscDelta p π l = 2 ∧
    bscPrintedEq14Bound (bscDelta p π l) l n p π < bscBER l n p π := by
  dsimp only
  have hΔ : bscDelta (99 / 100 : ℝ) (1 / 50 : ℝ) 2 = 2 := by
    have hnot1 : ¬bscThresholdCond (99 / 100 : ℝ) (1 / 50 : ℝ) 2 1 := by
      unfold bscThresholdCond; norm_num
    have hyes2 : bscThresholdCond (99 / 100 : ℝ) (1 / 50 : ℝ) 2 2 := by
      unfold bscThresholdCond; norm_num
    have hyes3 : bscThresholdCond (99 / 100 : ℝ) (1 / 50 : ℝ) 2 3 := by
      unfold bscThresholdCond; norm_num
    have hfilt :
        ((Finset.Icc 1 3).filter fun s ↦
          bscThresholdCond (99 / 100 : ℝ) (1 / 50 : ℝ) 2 s) = {2, 3} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, _⟩, hcond⟩ ↦ by
        interval_cases s
        · exact (hnot1 hcond).elim
        · left; rfl
        · right; rfl,
        by rintro (rfl | rfl); exacts [⟨⟨by decide, by decide⟩, hyes2⟩,
          ⟨⟨by decide, by decide⟩, hyes3⟩]⟩
    unfold bscDelta; split_ifs with hne
    · refine le_antisymm (Finset.min'_le _ 2 (by rw [hfilt]; simp)) ?_
      rw [Finset.le_min'_iff]; intro y hy; rw [hfilt] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> omega
    · exfalso; exact hne ⟨2, by rw [hfilt]; simp⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hΔ, ?_⟩
  unfold bscBER bscPrintedEq14Bound; rw [hΔ]
  have hr2 : Finset.range 2 = {0, 1} := by decide
  have hicc : Finset.Icc 2 2 = {2} := by decide
  rw [hr2, hicc, Finset.sum_pair (by decide), Finset.sum_singleton]
  let x₀ : Fin 5 → Bool := fun _ ↦ false
  have hprob_x0 : bernoulliWordProb (99 / 100 : ℝ) x₀ = (99 / 100 : ℝ) ^ 5 := by
    rw [bernoulliWordProb_eq_pow_countBit]
    have hc0 : countBit false x₀ = 5 := by decide
    have hc1 : countBit true x₀ = 0 := by decide
    rw [hc0, hc1]; ring
  have hprob_e_nn : ∀ e : Fin 5 → Bool, 0 ≤ bernoulliWordProb (1 - (1 / 50 : ℝ)) e := fun e ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]; positivity
  have hprob_x_nn : ∀ x : Fin 5 → Bool, 0 ≤ bernoulliWordProb (99 / 100 : ℝ) x := fun x ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]; positivity
  have hd_nat : ∀ w : Fin 2 → Bool,
      9 ≤ ∑ e : Fin 5 → Bool,
        if countBit true e = 1 then
          hammingDist (bscDecodeWithDelta 2 w (bscTransmit (phi w x₀) e)) x₀
        else 0 := by decide
  have he_sub : ∀ w : Fin 2 → Bool,
      (9 : ℝ) * ((49 / 50 : ℝ) ^ 4 * (1 / 50 : ℝ)) ≤
        ∑ e : Fin 5 → Bool,
          bernoulliWordProb (1 - (1 / 50 : ℝ)) e *
            (hammingDist (bscDecodeWithDelta 2 w (bscTransmit (phi w x₀) e)) x₀ : ℝ) := fun w ↦ by
    refine (?_ : _ ≤ ∑ e : Fin 5 → Bool, ((49 / 50 : ℝ) ^ 4 * (1 / 50 : ℝ)) *
      (if countBit true e = 1 then
        (hammingDist (bscDecodeWithDelta 2 w (bscTransmit (phi w x₀) e)) x₀ : ℝ)
      else 0)).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    · rw [← Finset.mul_sum, mul_comm (9 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcast : ((∑ e : Fin 5 → Bool, if countBit true e = 1 then
          hammingDist (bscDecodeWithDelta 2 w (bscTransmit (phi w x₀) e)) x₀ else 0 : ℕ) : ℝ) =
        ∑ e : Fin 5 → Bool, if countBit true e = 1 then
          (hammingDist (bscDecodeWithDelta 2 w (bscTransmit (phi w x₀) e)) x₀ : ℝ) else 0 := by
        push_cast; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      rw [← hcast]; exact_mod_cast hd_nat w
    · by_cases he1 : countBit true e = 1
      · simp only [he1, ↓reduceIte]
        have he0 : countBit false e = 4 := by
          have hsum := countBit_false_add_countBit_true e; omega
        rw [bernoulliWordProb_eq_pow_countBit, he0, he1]; ring_nf; rfl
      · simp only [he1, ↓reduceIte, mul_zero]
        exact mul_nonneg (hprob_e_nn e) (Nat.cast_nonneg _)
  have hx_sub : ∀ w : Fin 2 → Bool,
      (99 / 100 : ℝ) ^ 5 * ((9 : ℝ) * ((49 / 50 : ℝ) ^ 4 * (1 / 50 : ℝ))) ≤
        ∑ x : Fin 5 → Bool, bernoulliWordProb (99 / 100 : ℝ) x *
          ∑ e : Fin 5 → Bool, bernoulliWordProb (1 - (1 / 50 : ℝ)) e *
            (hammingDist (bscDecodeWithDelta 2 w (bscTransmit (phi w x) e)) x : ℝ) := fun w ↦ by
    let F (x : Fin 5 → Bool) : ℝ :=
      bernoulliWordProb (99 / 100 : ℝ) x * ∑ e : Fin 5 → Bool,
        bernoulliWordProb (1 - (1 / 50 : ℝ)) e *
          (hammingDist (bscDecodeWithDelta 2 w (bscTransmit (phi w x) e)) x : ℝ)
    have hsingle : F x₀ ≤ ∑ x : Fin 5 → Bool, F x :=
      Finset.single_le_sum (f := F)
        (fun x _ ↦ mul_nonneg (hprob_x_nn x)
          (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hprob_e_nn e) (Nat.cast_nonneg _)))
        (Finset.mem_univ x₀)
    dsimp only [F] at hsingle; rw [hprob_x0] at hsingle
    exact (mul_le_mul_of_nonneg_left (he_sub w) (by positivity)).trans hsingle
  unfold bscBERWithDelta
  have hw_sub := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2 → Bool)))
    fun w _ ↦ hx_sub w
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul] at hw_sub
  have hber_ge := mul_le_mul_of_nonneg_left hw_sub
    (by norm_num : (0 : ℝ) ≤ (1 / (5 : ℝ)) * (2 : ℝ) ^ (-(2 : ℤ)))
  exact lt_of_lt_of_le (by norm_num) hber_ge

/-! ### Hoeffding Exponential Decay Bounds for $Code_{BSC}$ (lines 412–414) -/

/-- **Hoeffding Exponential Bound for $Code_{BSC}$ (Isolated-Window Regime)** (Section 3.B,
lines 412–414):
For $1 \le \Delta \le l + 1$ with $(l + 1)(1 - p) \le \Delta$ and $\Delta - 1 \le (l + 1) p$,
applying Claim 1 (`claim1_hoeffding_lower_tail` and `claim1_hoeffding_upper_tail`) to both binomial
sums of Theorem 3 bounds the isolated-window error probability by:
$$
(1 - \pi) \exp\Big(-2(l + 1)\Big(p - \frac{\Delta - 1}{l + 1}\Big)^2\Big) +
  \pi \exp\Big(-2(l + 1)\Big(\frac{\Delta}{l + 1} - (1 - p)\Big)^2\Big).
$$ -/
theorem bsc_isolated_window_hoeffding_bound {Δ l : ℕ} (hΔ_pos : 1 ≤ Δ) (hΔ_le : Δ ≤ l + 1)
    {p π : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hΔ_low : ((Δ - 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * p)
    (hΔ_high : ((l + 1 : ℕ) : ℝ) * (1 - p) ≤ (Δ : ℝ)) :
    bscIsolatedWindowErrorProb Δ l p π ≤
      (1 - π) * Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
        (p - ((Δ - 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2) +
      π * Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
        ((Δ : ℝ) / ((l + 1 : ℕ) : ℝ) - (1 - p)) ^ 2) := by
  rw [bscIsolatedWindowErrorProb_eq_binomial Δ l hΔ_le p π]
  have hrange : Finset.range Δ = Finset.range ((Δ - 1) + 1) := by congr 1; omega
  have hlow := claim1_hoeffding_lower_tail (by omega : 0 < l + 1)
    (by omega : Δ - 1 ≤ l + 1) hp0 hp1 hΔ_low
  rw [← hrange] at hlow
  have hup := claim1_hoeffding_upper_tail (m := l + 1) (k := Δ) (p := 1 - p)
    (by omega : 0 < l + 1) (by linarith) (by linarith) hΔ_high
  have hfilt : (Finset.range (l + 2)).filter (fun i ↦ Δ ≤ i) = Finset.Icc Δ (l + 1) := by
    ext i; simp; omega
  rw [hfilt] at hup
  have hup' :
      (∑ i ∈ Finset.Icc Δ (l + 1),
        (Nat.choose (l + 1) i : ℝ) * (1 - p) ^ i * p ^ (l + 1 - i)) ≤
      Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
        ((Δ : ℝ) / ((l + 1 : ℕ) : ℝ) - (1 - p)) ^ 2) :=
    (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)).trans hup
  exact add_le_add
    (mul_le_mul_of_nonneg_left hlow (by linarith))
    (mul_le_mul_of_nonneg_left hup' hπ0)

end Papers.arxiv_2601_06447
