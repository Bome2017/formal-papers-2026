module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Cordeiro, Maria José Pacifico,
   Xuan Zhang, "Mean dimension of general iterated function systems", arXiv:2604.11980,
   https://arxiv.org/abs/2604.11980. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.11980/README.md.
-/

public import Papers.arxiv_2604_11980.GluingOrbit

/-!
# Positive Topological Entropy under the Gluing Orbit Property

This module formalizes Section 6 (`MeanIFS_Submeter.tex`, lines 631–699) and Theorem C
(`\label{T3}`, lines 115–118) of `arXiv:2604.11980` under standard Lean axioms.

Given a point `p ∈ admissibleDomain 𝔙 σ` along a path `σ : IFSPath 𝔙` whose forward iterates
exhibit uniform return separation `γ < dist (pathComp σ (τ r) p) (pathComp σ (τ r + r) p)` for
all `1 ≤ r ≤ 2 * M`, and given `0 < ε` with `3 * ε < γ`, we encode every infinite binary word
`a : ℕ → Bool` into an infinite orbit sequence `binaryOrbitSeq hp T M a` alternating between
segment durations `T + M + 1` (for `true`) and `T + 1` (for `false`), where
`T ≥ 2 * M + max_{1 ≤ r ≤ 2 * M} τ r`. Any `ε`-tracing representatives `(z_a, σ_a)` of these
binary orbit sequences are separated at scale `ε` before time `(N + 1) * (T + 2 * M)` whenever
`a` and `b` disagree on some index `n < N` (via the two-case gap-alignment analysis of Section 6).
Consequently `maxSepCard 𝔙 ((N + 1) * (T + 2 * M)) ε ≥ 2 ^ N`, yielding the quantitative lower
bound `ENNReal.ofReal (Real.log 2 / (T + 2 * M)) ≤ scaleEntropySep 𝔙 ε ≤ topEntropy 𝔙` and
positivity `0 < topEntropy 𝔙`.

Combining this separation bound with the sharp Lemma 5.11 from `GluingOrbit.lean` proves
Theorem C unconditionally for every constant path `σ = constPath hv` that is not uniformly rigid
and admits a transitive point (`topEntropy_pos_of_hasGluingOrbitProperty_constPath`), as well as for
arbitrary paths `σ` satisfying the uniform return separation condition
(`topEntropy_pos_of_hasGluingOrbitProperty_of_nonperiodic`). Finally, we construct a joint
non-vacuity witness on the two-sided full shift `(ℤ → Bool, Dynamics.twoSidedShift Bool)`
under the dyadically weighted shift metric.

## Main declarations

- `Papers.«arxiv-2604.11980».binaryOrbitSeq`: infinite binary-word orbit sequence `𝒞_a`
  alternating between block durations `T + M + 1` and `T + 1`.
- `Papers.«arxiv-2604.11980».binaryGlued_separated_of_ne_prefix`: prefix-disagreement separation
  claim at scale `ε` and horizon `(N + 1) * (T + 2 * M)`.
- `Papers.«arxiv-2604.11980».scaleEntropySep_ge_of_binaryGlued`: exponential lower bound
  `ENNReal.ofReal (Real.log 2 / (T + 2 * M)) ≤ scaleEntropySep 𝔙 ε`.
- `Papers.«arxiv-2604.11980».topEntropy_pos_of_hasGluingOrbitProperty_of_nonperiodic`: Theorem C
  under uniform return separation along a general path `σ`.
- `Papers.«arxiv-2604.11980».topEntropy_pos_of_hasGluingOrbitProperty_constPath`: unconditional
  Theorem C for non-uniformly-rigid constant paths `constPath hv`.
- `Papers.«arxiv-2604.11980».exists_nonvacuous_theoremC_witness`: joint non-vacuity realization on
  the two-sided Bernoulli full shift `Dynamics.twoSidedShift Bool`.

## Source correspondence

Corresponds to Section 6 (`MeanIFS_Submeter.tex`, lines 631–699) and Theorem C (`\label{T3}`,
lines 115–118) of `arXiv:2604.11980`: binary-word orbit sequences (`\mathcal{C}_a`, lines
644–646), the prefix-disagreement separation claim (lines 649–696), exponential growth of
`(n, ε)`-separated sets and positive topological entropy (lines 651–652), and Theorem C (lines
115–118 and 633–634).
-/

@[expose] public section

namespace Papers.arxiv_2604_11980

open Set Filter Topology
open scoped NNReal ENNReal

/-! ## Section 1: Binary-Word Orbit Sequences and Prefix Separation -/

section BinaryOrbitSeparation

variable {X : Type*} [PseudoMetricSpace X]

/-- Infinite binary-word orbit sequence `𝒞_a` (`MeanIFS_Submeter.tex`, lines 644–646), repeating
`(p, σ)` with block duration `(if a k then T + M else T) + 1` at 0-based index `k : ℕ`. -/
def binaryOrbitSeq {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) (T M : ℕ) (a : ℕ → Bool) : OrbitSequence 𝔙 where
  len := ⊤
  len_pos := by decide
  pt _ := p
  path _ := σ
  admissible _ _ := hp
  dur k := (((if a k then T + M else T) + 1 : ℕ) : ℕ∞)
  dur_pos _ _ := Nat.cast_pos.mpr (Nat.succ_pos _)
  dur_finite_of_lt_last _ _ := ENat.natCast_ne_top _

/-- Length of `binaryOrbitSeq` is `⊤`. -/
@[simp, grind =] theorem binaryOrbitSeq_len {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) (T M : ℕ) (a : ℕ → Bool) :
    (binaryOrbitSeq hp T M a).len = ⊤ := rfl

/-- Initial point of every segment of `binaryOrbitSeq` is `p`. -/
@[simp, grind =] theorem binaryOrbitSeq_pt {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) (T M : ℕ) (a : ℕ → Bool) (k : ℕ) :
    (binaryOrbitSeq hp T M a).pt k = p := rfl

/-- Path of every segment of `binaryOrbitSeq` is `σ`. -/
@[simp, grind =] theorem binaryOrbitSeq_path {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) (T M : ℕ) (a : ℕ → Bool) (k : ℕ) :
    (binaryOrbitSeq hp T M a).path k = σ := rfl

/-- Duration of segment `k` in `binaryOrbitSeq`. -/
@[simp, grind =] theorem binaryOrbitSeq_dur {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) (T M : ℕ) (a : ℕ → Bool) (k : ℕ) :
    (binaryOrbitSeq hp T M a).dur k = (((if a k then T + M else T) + 1 : ℕ) : ℕ∞) := rfl

/-- Natural-number duration `(dur k).toNat` of segment `k` in `binaryOrbitSeq`. -/
@[simp, grind =] theorem binaryOrbitSeq_dur_toNat {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) (T M : ℕ) (a : ℕ → Bool) (k : ℕ) :
    ((binaryOrbitSeq hp T M a).dur k).toNat = (if a k then T + M else T) + 1 := rfl

/-- Recursive block start step for `binaryOrbitSeq`:
`s_{k + 1} = s_k + (if a k then T + M else T) + G.gap k`. -/
theorem orbitSeqStart_binaryOrbitSeq_succ {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) {T M : ℕ} (a : ℕ → Bool) (G : GapSequence M ⊤) (k : ℕ) :
    orbitSeqStart (binaryOrbitSeq hp T M a) G (k + 1) =
      orbitSeqStart (binaryOrbitSeq hp T M a) G k + (if a k then T + M else T) + G.gap k := by
  rw [orbitSeqStart_succ (C := binaryOrbitSeq hp T M a) (G := G), binaryOrbitSeq_dur_toNat]
  omega

/-- Linear upper bound `s_k ≤ k * (T + 2 * M)` on block start times of `binaryOrbitSeq`. -/
theorem orbitSeqStart_binaryOrbitSeq_le {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    (hp : p ∈ admissibleDomain 𝔙 σ) {T M : ℕ} (a : ℕ → Bool) (G : GapSequence M ⊤) (k : ℕ) :
    orbitSeqStart (binaryOrbitSeq hp T M a) G k ≤ k * (T + 2 * M) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hgap : G.gap k ≤ M := (G.gap_mem k (ENat.natCast_lt_top (k + 1))).2
    have hblk : (if a k then T + M else T) ≤ T + M := by split_ifs <;> omega
    rw [orbitSeqStart_binaryOrbitSeq_succ, Nat.succ_mul]
    omega

private lemma orbitSeqStart_binaryOrbitSeq_eq_of_prefix_eq {𝔙 : FunctionSystem X} {p : X}
    {σ : IFSPath 𝔙} (hp : p ∈ admissibleDomain 𝔙 σ) {T M : ℕ} {a b : ℕ → Bool}
    {G_a G_b : GapSequence M ⊤} {m : ℕ} (ha : ∀ k < m, a k = b k)
    (hG : ∀ k < m, G_a.gap k = G_b.gap k) :
    orbitSeqStart (binaryOrbitSeq hp T M a) G_a m =
      orbitSeqStart (binaryOrbitSeq hp T M b) G_b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m < m + 1 := Nat.lt_succ_self m
    rw [orbitSeqStart_binaryOrbitSeq_succ, orbitSeqStart_binaryOrbitSeq_succ,
      ih (fun k hk ↦ ha k (lt_trans hk hm)) (fun k hk ↦ hG k (lt_trans hk hm)),
      ha m hm, hG m hm]

private lemma isEpsTraced_binaryOrbitSeq_apply {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    {hp : p ∈ admissibleDomain 𝔙 σ} {T M : ℕ} {a : ℕ → Bool} {G : GapSequence M ⊤}
    {ε : ℝ} {q : X × IFSPath 𝔙} (htrace : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M a) G q)
    (j l : ℕ) (hl : l ≤ T) :
    dist (pathComp q.2 (orbitSeqStart (binaryOrbitSeq hp T M a) G j + l) q.1)
      (pathComp σ l p) < ε := by
  have hdur : (l : ℕ∞) < (binaryOrbitSeq hp T M a).dur j := by
    rw [binaryOrbitSeq_dur]
    exact Nat.cast_lt.mpr (by split_ifs <;> omega)
  simpa using htrace.2 j (ENat.natCast_lt_top j) l hdur

private lemma binaryGlued_separated_case1 {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    {hp : p ∈ admissibleDomain 𝔙 σ} {γ ε : ℝ} (h3ε : 3 * ε < γ) {M T : ℕ} (hM : 1 ≤ M)
    {τ : ℕ → ℕ}
    (hτ_sep : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → γ < dist (pathComp σ (τ r) p) (pathComp σ (τ r + r) p))
    (hT : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → 2 * M + τ r ≤ T)
    {a b : ℕ → Bool} {G_a G_b : GapSequence M ⊤} {q_a q_b : X × IFSPath 𝔙}
    (htrace_a : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M a) G_a q_a)
    (htrace_b : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M b) G_b q_b)
    {N n : ℕ} (hnN : n < N) (han : a n = true) (hbn : b n = false)
    (ha_pre : ∀ k < n, a k = b k) (hG_pre : ∀ k < n, G_a.gap k = G_b.gap k) :
    ∃ t < (N + 1) * (T + 2 * M),
      ε ≤ dist (pathComp q_a.2 t q_a.1) (pathComp q_b.2 t q_b.1) := by
  have hga : 1 ≤ G_a.gap n ∧ G_a.gap n ≤ M := G_a.gap_mem n (ENat.natCast_lt_top (n + 1))
  have hgb : 1 ≤ G_b.gap n ∧ G_b.gap n ≤ M := G_b.gap_mem n (ENat.natCast_lt_top (n + 1))
  let r : ℕ := M + G_a.gap n - G_b.gap n
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hr2M : r ≤ 2 * M := by dsimp [r]; omega
  have hTr : 2 * M + τ r ≤ T := hT r hr1 hr2M
  let s_n : ℕ := orbitSeqStart (binaryOrbitSeq hp T M a) G_a n
  have hsn_eq : orbitSeqStart (binaryOrbitSeq hp T M b) G_b n = s_n :=
    (orbitSeqStart_binaryOrbitSeq_eq_of_prefix_eq hp ha_pre hG_pre).symm
  have hsn_le : s_n ≤ n * (T + 2 * M) := orbitSeqStart_binaryOrbitSeq_le hp a G_a n
  let t : ℕ := s_n + (T + M) + G_a.gap n + τ r
  have hta : t = orbitSeqStart (binaryOrbitSeq hp T M a) G_a (n + 1) + τ r := by
    rw [orbitSeqStart_binaryOrbitSeq_succ, han]; dsimp [t, s_n]
  have htb : t = orbitSeqStart (binaryOrbitSeq hp T M b) G_b (n + 1) + (r + τ r) := by
    rw [orbitSeqStart_binaryOrbitSeq_succ, hbn, hsn_eq]; dsimp [t, r]; omega
  have hda : dist (pathComp q_a.2 t q_a.1) (pathComp σ (τ r) p) < ε := by
    rw [hta]; exact isEpsTraced_binaryOrbitSeq_apply htrace_a (n + 1) (τ r) (by omega)
  have hdb : dist (pathComp q_b.2 t q_b.1) (pathComp σ (τ r + r) p) < ε := by
    rw [htb, add_comm r (τ r)]
    exact isEpsTraced_binaryOrbitSeq_apply htrace_b (n + 1) (τ r + r) (by omega)
  have hsep_r := hτ_sep r hr1 hr2M
  have htri1 := dist_triangle (pathComp σ (τ r) p) (pathComp q_a.2 t q_a.1) (pathComp σ (τ r + r) p)
  have htri2 :=
    dist_triangle (pathComp q_a.2 t q_a.1) (pathComp q_b.2 t q_b.1) (pathComp σ (τ r + r) p)
  rw [dist_comm (pathComp σ (τ r) p) (pathComp q_a.2 t q_a.1)] at htri1
  refine ⟨t, ?_, by linarith⟩
  have hmul : (n + 2) * (T + 2 * M) ≤ (N + 1) * (T + 2 * M) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp [t]
  nlinarith

private lemma binaryGlued_separated_case2_of_lt {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    {hp : p ∈ admissibleDomain 𝔙 σ} {γ ε : ℝ} (h3ε : 3 * ε < γ) {M T : ℕ} (hM : 1 ≤ M)
    {τ : ℕ → ℕ}
    (hτ_sep : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → γ < dist (pathComp σ (τ r) p) (pathComp σ (τ r + r) p))
    (hT : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → 2 * M + τ r ≤ T)
    {a b : ℕ → Bool} {G_a G_b : GapSequence M ⊤} {q_a q_b : X × IFSPath 𝔙}
    (htrace_a : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M a) G_a q_a)
    (htrace_b : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M b) G_b q_b)
    {N L : ℕ} (hLN : L < N) (haL : a L = b L) (ha_pre : ∀ k < L, a k = b k)
    (hG_pre : ∀ k < L, G_a.gap k = G_b.gap k) (hG_lt : G_b.gap L < G_a.gap L) :
    ∃ t < (N + 1) * (T + 2 * M),
      ε ≤ dist (pathComp q_a.2 t q_a.1) (pathComp q_b.2 t q_b.1) := by
  have hga : 1 ≤ G_a.gap L ∧ G_a.gap L ≤ M := G_a.gap_mem L (ENat.natCast_lt_top (L + 1))
  have hgb : 1 ≤ G_b.gap L ∧ G_b.gap L ≤ M := G_b.gap_mem L (ENat.natCast_lt_top (L + 1))
  let r : ℕ := G_a.gap L - G_b.gap L
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hr2M : r ≤ 2 * M := by dsimp [r]; omega
  have hTr : 2 * M + τ r ≤ T := hT r hr1 hr2M
  let s : ℕ := orbitSeqStart (binaryOrbitSeq hp T M a) G_a (L + 1)
  have hs_eq : s = orbitSeqStart (binaryOrbitSeq hp T M b) G_b (L + 1) + r := by
    dsimp [s, r]
    rw [orbitSeqStart_binaryOrbitSeq_succ, orbitSeqStart_binaryOrbitSeq_succ,
      orbitSeqStart_binaryOrbitSeq_eq_of_prefix_eq hp ha_pre hG_pre, haL]
    omega
  have hs_le : s ≤ (L + 1) * (T + 2 * M) := orbitSeqStart_binaryOrbitSeq_le hp a G_a (L + 1)
  let t : ℕ := s + τ r
  have hda : dist (pathComp q_a.2 t q_a.1) (pathComp σ (τ r) p) < ε :=
    isEpsTraced_binaryOrbitSeq_apply htrace_a (L + 1) (τ r) (by omega)
  have hdb : dist (pathComp q_b.2 t q_b.1) (pathComp σ (τ r + r) p) < ε := by
    have htb : t = orbitSeqStart (binaryOrbitSeq hp T M b) G_b (L + 1) + (r + τ r) := by
      dsimp [t]; omega
    rw [htb, add_comm r (τ r)]
    exact isEpsTraced_binaryOrbitSeq_apply htrace_b (L + 1) (τ r + r) (by omega)
  have hsep_r := hτ_sep r hr1 hr2M
  have htri1 := dist_triangle (pathComp σ (τ r) p) (pathComp q_a.2 t q_a.1) (pathComp σ (τ r + r) p)
  have htri2 :=
    dist_triangle (pathComp q_a.2 t q_a.1) (pathComp q_b.2 t q_b.1) (pathComp σ (τ r + r) p)
  rw [dist_comm (pathComp σ (τ r) p) (pathComp q_a.2 t q_a.1)] at htri1
  refine ⟨t, ?_, by linarith⟩
  have hmul : (L + 2) * (T + 2 * M) ≤ (N + 1) * (T + 2 * M) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp [t]
  nlinarith

private lemma binaryGlued_separated_of_first_diff {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    {hp : p ∈ admissibleDomain 𝔙 σ} {γ ε : ℝ} (h3ε : 3 * ε < γ) {M T : ℕ} (hM : 1 ≤ M)
    {τ : ℕ → ℕ}
    (hτ_sep : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → γ < dist (pathComp σ (τ r) p) (pathComp σ (τ r + r) p))
    (hT : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → 2 * M + τ r ≤ T)
    {a b : ℕ → Bool} {G_a G_b : GapSequence M ⊤} {q_a q_b : X × IFSPath 𝔙}
    (htrace_a : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M a) G_a q_a)
    (htrace_b : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M b) G_b q_b)
    {N n : ℕ} (hnN : n < N) (han : a n = true) (hbn : b n = false)
    (ha_pre : ∀ k < n, a k = b k) :
    ∃ t < (N + 1) * (T + 2 * M),
      ε ≤ dist (pathComp q_a.2 t q_a.1) (pathComp q_b.2 t q_b.1) := by
  classical
  by_cases hG : ∀ k < n, G_a.gap k = G_b.gap k
  · exact binaryGlued_separated_case1 h3ε hM hτ_sep hT htrace_a htrace_b hnN han hbn ha_pre hG
  · have hexG : ∃ k, k < n ∧ G_a.gap k ≠ G_b.gap k := by
      push Not at hG; exact hG
    let L : ℕ := Nat.find hexG
    have hL_spec : L < n ∧ G_a.gap L ≠ G_b.gap L := Nat.find_spec hexG
    have hL_min : ∀ k < L, G_a.gap k = G_b.gap k := fun k hk ↦ by
      by_contra hne
      exact Nat.find_min hexG hk ⟨lt_trans hk hL_spec.1, hne⟩
    rcases lt_or_gt_of_ne hL_spec.2 with hlt | hgt
    · obtain ⟨t, ht, hd⟩ := binaryGlued_separated_case2_of_lt h3ε hM hτ_sep hT
        htrace_b htrace_a (lt_trans hL_spec.1 hnN) (ha_pre L hL_spec.1).symm
        (fun k hk ↦ (ha_pre k (lt_trans hk hL_spec.1)).symm)
        (fun k hk ↦ (hL_min k hk).symm) hlt
      exact ⟨t, ht, by rwa [dist_comm]⟩
    · exact binaryGlued_separated_case2_of_lt h3ε hM hτ_sep hT
        htrace_a htrace_b (lt_trans hL_spec.1 hnN) (ha_pre L hL_spec.1)
        (fun k hk ↦ ha_pre k (lt_trans hk hL_spec.1)) hL_min hgt

/-- **Prefix-Disagreement Separation Claim (`MeanIFS_Submeter.tex`, lines 649–696)**:
If `a, b : ℕ → Bool` disagree on some index `n < N`, then any `ε`-tracing representatives
`q_a = (z_a, σ_a)` and `q_b = (z_b, σ_b)` of `binaryOrbitSeq hp T M a` and
`binaryOrbitSeq hp T M b` are separated by at least `ε` at some time `t < (N + 1) * (T + 2 * M)`.
-/
theorem binaryGlued_separated_of_ne_prefix {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    {hp : p ∈ admissibleDomain 𝔙 σ} {γ ε : ℝ} (h3ε : 3 * ε < γ) {M T : ℕ} (hM : 1 ≤ M)
    {τ : ℕ → ℕ}
    (hτ_sep : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → γ < dist (pathComp σ (τ r) p) (pathComp σ (τ r + r) p))
    (hT : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → 2 * M + τ r ≤ T)
    {a b : ℕ → Bool} {G_a G_b : GapSequence M ⊤} {q_a q_b : X × IFSPath 𝔙}
    (htrace_a : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M a) G_a q_a)
    (htrace_b : IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M b) G_b q_b)
    {N : ℕ} (hne : ∃ n < N, a n ≠ b n) :
    ∃ t < (N + 1) * (T + 2 * M),
      ε ≤ dist (pathComp q_a.2 t q_a.1) (pathComp q_b.2 t q_b.1) := by
  classical
  let n : ℕ := Nat.find hne
  have hn_spec : n < N ∧ a n ≠ b n := Nat.find_spec hne
  have hn_min : ∀ k < n, a k = b k := fun k hk ↦ by
    by_contra hkab
    exact Nat.find_min hne hk ⟨lt_trans hk hn_spec.1, hkab⟩
  cases ha : a n <;> cases hb : b n
  · exact absurd (ha.trans hb.symm) hn_spec.2
  · obtain ⟨t, ht, hd⟩ := binaryGlued_separated_of_first_diff h3ε hM hτ_sep hT
      htrace_b htrace_a hn_spec.1 hb ha (fun k hk ↦ (hn_min k hk).symm)
    exact ⟨t, ht, by rwa [dist_comm]⟩
  · exact binaryGlued_separated_of_first_diff h3ε hM hτ_sep hT
      htrace_a htrace_b hn_spec.1 ha hb hn_min
  · exact absurd (ha.trans hb.symm) hn_spec.2

/-- **Exponential Separation Lower Bound (`MeanIFS_Submeter.tex`, lines 651–652)**:
For every `N : ℕ`, the `2 ^ N` binary prefix representatives form an
`((N + 1) * (T + 2 * M), ε)`-separated set of cardinality `2 ^ N`, whence
`ENNReal.ofReal (Real.log 2 / (T + 2 * M)) ≤ scaleEntropySep 𝔙 ε`. -/
theorem scaleEntropySep_ge_of_binaryGlued {𝔙 : FunctionSystem X} {p : X} {σ : IFSPath 𝔙}
    {hp : p ∈ admissibleDomain 𝔙 σ} {γ ε : ℝ} (hε : 0 < ε) (h3ε : 3 * ε < γ)
    {M T : ℕ} (hM : 1 ≤ M) {τ : ℕ → ℕ}
    (hτ_sep : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → γ < dist (pathComp σ (τ r) p) (pathComp σ (τ r + r) p))
    (hT : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → 2 * M + τ r ≤ T)
    (G : (ℕ → Bool) → GapSequence M ⊤) (rep : (ℕ → Bool) → X × IFSPath 𝔙)
    (htrace : ∀ a : ℕ → Bool, IsEpsTraced 𝔙 ε (binaryOrbitSeq hp T M a) (G a) (rep a)) :
    ENNReal.ofReal (Real.log 2 / ((T + 2 * M : ℕ) : ℝ)) ≤ scaleEntropySep 𝔙 ε := by
  let D : ℕ := T + 2 * M
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hcard_bound : ∀ N : ℕ, ((2 : ℕ∞) ^ N) ≤ maxSepCard 𝔙 ((N + 1) * D) ε := by
    intro N
    let embed : (Fin N → Bool) → (ℕ → Bool) := fun w k ↦ if hk : k < N then w ⟨k, hk⟩ else false
    let fN : (Fin N → Bool) → X × IFSPath 𝔙 := fun w ↦ rep (embed w)
    have hsep_pair : ∀ w₁ w₂ : Fin N → Bool, w₁ ≠ w₂ →
        ∃ t < (N + 1) * D,
          ε ≤ dist (pathComp (fN w₁).2 t (fN w₁).1) (pathComp (fN w₂).2 t (fN w₂).1) := by
      intro w₁ w₂ hw
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      have hpre : ∃ k < N, embed w₁ k ≠ embed w₂ k := by
        refine ⟨i.1, i.2, ?_⟩
        simpa [embed, i.2] using hi
      exact binaryGlued_separated_of_ne_prefix h3ε hM hτ_sep hT
        (htrace (embed w₁)) (htrace (embed w₂)) hpre
    have hinj : Function.Injective fN := by
      intro w₁ w₂ hfeq
      by_contra hw
      obtain ⟨t, _, hd⟩ := hsep_pair w₁ w₂ hw
      rw [hfeq, dist_self] at hd
      exact hd.not_gt hε
    let S : Set (X × IFSPath 𝔙) := Set.range fN
    have hS_sep : IsSeparatedSet 𝔙 ((N + 1) * D) ε S := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨w, rfl⟩
        exact (htrace (embed w)).1
      · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
        exact hsep_pair w₁ w₂ fun hw ↦ hne (congrArg fN hw)
    have hS_encard : S.encard = (2 : ℕ∞) ^ N := by
      rw [hinj.encard_range, ENat.card_eq_coe_fintype_card]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_cast
    exact hS_encard ▸ hS_sep.le_maxSepCard
  let u : ℕ → ℝ≥0∞ := fun n ↦ enatLog (maxSepCard 𝔙 n ε) / (n : ℝ≥0∞)
  let φ : ℕ → ℕ := fun N ↦ (N + 1) * D
  have hφ_strictMono : StrictMono φ := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) hD_pos
  let f : ℕ → ℝ≥0∞ := fun N ↦
    ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + 1)) * (Real.log 2 / (D : ℝ)))
  have hle_subseq : ∀ N : ℕ, f N ≤ u (φ N) := by
    intro N
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hf_eq : f N = ((N : ℝ≥0∞) * ENNReal.ofReal (Real.log 2)) / ((φ N : ℕ) : ℝ≥0∞) := by
      have hreal_eq : ((N : ℝ) / ((N : ℝ) + 1)) * (Real.log 2 / (D : ℝ)) =
          ((N : ℝ) * Real.log 2) / ((φ N : ℕ) : ℝ) := by
        dsimp [φ]
        push_cast
        field_simp
      rw [show f N = ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + 1)) * (Real.log 2 / (D : ℝ))) from rfl,
        hreal_eq,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos N) hD_pos)),
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hf_eq]
    dsimp [u]
    rw [← enatLog_two_pow N]
    exact ENNReal.div_le_div_right (enatLog_mono (hcard_bound N)) _
  have hf_tendsto : Tendsto f atTop (𝓝 (ENNReal.ofReal (Real.log 2 / (D : ℝ)))) := by
    have hratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (1 : ℝ)
    have hmul : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) + 1)) * (Real.log 2 / (D : ℝ)))
        atTop (𝓝 (1 * (Real.log 2 / (D : ℝ)))) :=
      hratio.mul tendsto_const_nhds
    rw [one_mul] at hmul
    exact (ENNReal.continuous_ofReal.tendsto _).comp hmul
  rw [scaleEntropySep_def, limsup_eq_iInf_iSup_of_nat]
  refine le_iInf fun n ↦ ?_
  have hev : ∀ᶠ N in atTop, f N ≤ ⨆ k ≥ n, u k := by
    filter_upwards [hφ_strictMono.tendsto_atTop.eventually_ge_atTop n] with N hφN
    exact (hle_subseq N).trans (le_iSup₂ (f := fun (k : ℕ) (_ : n ≤ k) ↦ u k) (φ N) hφN)
  exact le_of_tendsto hf_tendsto hev

end BinaryOrbitSeparation

/-! ## Section 2: Theorem C (Positive Topological Entropy under Gluing Orbit Property) -/

section TheoremC

variable {X : Type*} [PseudoMetricSpace X]

/-- **Theorem C (`\label{T3}`, general path under return separation)**:
If `(X, 𝔙)` has the gluing orbit property and `p ∈ transPathPoints 𝔙 σ` satisfies uniform return
separation `∃ γ > 0, ∀ k ≥ 1, ∃ τ, γ < dist (pathComp σ τ p) (pathComp σ (τ + k) p)`, then
`0 < topEntropy 𝔙`. -/
theorem topEntropy_pos_of_hasGluingOrbitProperty_of_nonperiodic
    {𝔙 : FunctionSystem X} (hgop : HasGluingOrbitProperty 𝔙) {σ : IFSPath 𝔙} {p : X}
    (hp : p ∈ transPathPoints 𝔙 σ)
    (hsep : ∃ γ > 0, ∀ k : ℕ, 1 ≤ k →
      ∃ τ : ℕ, γ < dist (pathComp σ τ p) (pathComp σ (τ + k) p)) :
    0 < topEntropy 𝔙 := by
  classical
  obtain ⟨γ, hγ, hτ_ex⟩ := hsep
  let ε : ℝ := γ / 4
  have hε : 0 < ε := by positivity
  have h3ε : 3 * ε < γ := by dsimp [ε]; linarith
  obtain ⟨M, hM_pos, hglue⟩ := hgop ε hε
  have hM : 1 ≤ M := hM_pos
  let τ : ℕ → ℕ := fun r ↦ if hr : 1 ≤ r then (hτ_ex r hr).choose else 0
  have hτ_sep : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M →
      γ < dist (pathComp σ (τ r) p) (pathComp σ (τ r + r) p) := by
    intro r hr _
    dsimp [τ]
    rw [dite_eq_left hr]
    exact (hτ_ex r hr).choose_spec
  let I : Finset ℕ := Finset.Icc 1 (2 * M)
  have hI_ne : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let T : ℕ := 2 * M + I.sup' hI_ne τ
  have hT : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * M → 2 * M + τ r ≤ T := by
    intro r hr1 hr2M
    have hrI : r ∈ I := Finset.mem_Icc.mpr ⟨hr1, hr2M⟩
    exact Nat.add_le_add_left (Finset.le_sup' τ hrI) (2 * M)
  choose G rep htrace using fun a : ℕ → Bool ↦ hglue (binaryOrbitSeq hp.1 T M a)
  have hscale := scaleEntropySep_ge_of_binaryGlued hε h3ε hM hτ_sep hT G rep htrace
  have hpos_bound : 0 < ENNReal.ofReal (Real.log 2 / ((T + 2 * M : ℕ) : ℝ)) := by
    refine ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos one_lt_two) ?_)
    exact Nat.cast_pos.mpr (by omega)
  exact hpos_bound.trans_le (hscale.trans (scaleEntropySep_le_topEntropy 𝔙 hε))

/-- **Theorem C (`\label{T3}`, unconditional for constant paths)**:
If `(X, 𝔙)` has the gluing orbit property and `v ∈ 𝔙` generates a constant path `constPath hv`
that is not uniformly rigid and admits a path-transitive point
`(transPathPoints 𝔙 (constPath hv)).Nonempty`, then `0 < topEntropy 𝔙`. -/
theorem topEntropy_pos_of_hasGluingOrbitProperty_constPath
    {𝔙 : FunctionSystem X} (hgop : HasGluingOrbitProperty 𝔙)
    {v : PartialHomeomorph X X} (hv : v ∈ 𝔙)
    (htran : (transPathPoints 𝔙 (constPath hv)).Nonempty)
    (hnrig : ¬ IsUniformlyRigidPath 𝔙 (constPath hv)) :
    0 < topEntropy 𝔙 := by
  obtain ⟨p, hp⟩ := htran
  obtain ⟨γ, hγ, hdist⟩ :=
    exists_dist_pathComp_constPath_gt_of_not_isUniformlyRigidPath hv hnrig ⟨p, hp⟩
  exact topEntropy_pos_of_hasGluingOrbitProperty_of_nonperiodic hgop hp ⟨γ, hγ, hdist p hp⟩

end TheoremC

/-! ## Section 3: Joint Non-Vacuity Witness on the Two-Sided Full Shift -/

section NonVacuityWitness

attribute [local instance] Dynamics.boolDiscreteMetricSpace Dynamics.shiftWeightedMetricSpace

private lemma boolDiscrete_diam_le_one :
    Metric.diam (Set.univ : Set Bool) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_
  change (if a = b then (0 : ℝ) else 1) ≤ 1
  split_ifs <;> norm_num

private lemma exists_nat_two_div_two_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 / (2 : ℝ) ^ N < ε := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, ?_⟩
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [div_lt_iff₀ h2N]
  have hN' : 2 < ε * (2 : ℝ) ^ N := by
    have hmul := mul_lt_mul_of_pos_left hN hε
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  linarith

private lemma mem_pathComp_source_singleton (f : (ℤ → Bool) ≃ₜ (ℤ → Bool))
    (σ : IFSPath (FunctionSystem.singleton f)) (n : ℕ) (x : ℤ → Bool) :
    x ∈ (pathComp σ n).source := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih, ?_⟩
    obtain ⟨g, _, hgv⟩ := (σ n).2
    rw [← hgv]
    exact trivial

private lemma pathComp_singleton_twoSidedShift_bool (n : ℕ) (x : ℤ → Bool) :
    pathComp (singletonPath (Dynamics.twoSidedShift Bool)) n x =
      (⇑(Dynamics.twoSidedShift Bool))^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathComp_succ_apply, ih, Function.iterate_succ_apply']
    rfl

private lemma hasGluingOrbitProperty_twoSidedShift_bool :
    HasGluingOrbitProperty (FunctionSystem.singleton (Dynamics.twoSidedShift Bool)) := by
  classical
  let f : (ℤ → Bool) ≃ₜ (ℤ → Bool) := Dynamics.twoSidedShift Bool
  change HasGluingOrbitProperty (FunctionSystem.singleton f)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_two_div_two_pow_lt hε
  let M : ℕ := 2 * N + 1
  refine ⟨M, Nat.succ_pos (2 * N), fun C : OrbitSequence (FunctionSystem.singleton f) ↦ ?_⟩
  let G : GapSequence M C.len :=
    { gap := fun _ ↦ M
      gap_mem := fun _ _ ↦ ⟨by omega, le_rfl⟩ }
  let s : ℕ → ℕ := orbitSeqStart C G
  let d : ℕ → ℕ := fun j ↦ (C.dur j).toNat
  have hd_pos : ∀ j : ℕ, ((j + 1 : ℕ) : ℕ∞) < C.len → 1 ≤ d j := by
    intro j hj
    have hj_lt : (j : ℕ∞) < C.len := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj
    have hpos := C.dur_pos j hj_lt
    have hfin := C.dur_finite_of_lt_last j hj
    cases hdur : C.dur j with
    | top => exact absurd hdur hfin
    | coe m =>
      rw [hdur] at hpos
      have hm : 0 < m := Nat.cast_pos.mp hpos
      dsimp [d]
      rw [hdur]
      exact hm
  have hs_step : ∀ j : ℕ, ((j + 1 : ℕ) : ℕ∞) < C.len → s (j + 1) = s j + d j + 2 * N := by
    intro j hj
    dsimp [s, d, G, M]
  have hdisj : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → (j₂ : ℕ∞) < C.len →
      (s j₁ : ℤ) + (d j₁ : ℤ) + (N : ℤ) - 1 < (s j₂ : ℤ) - (N : ℤ) := by
    intro j₁ j₂ hlt hj₂
    induction hlt with
    | refl =>
      have hst := hs_step j₁ hj₂
      rw [hst]
      push_cast
      linarith [Nat.cast_nonneg (α := ℤ) N]
    | @step m hm ih =>
      have hm_lt : (m : ℕ∞) < C.len := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hj₂
      have hd_m := hd_pos m hj₂
      have h1 := ih hm_lt
      have hst := hs_step m hj₂
      rw [hst]
      push_cast
      linarith [Nat.cast_nonneg (α := ℤ) N, Nat.cast_nonneg (α := ℤ) (d m)]
  let inBlk (m : ℤ) : Prop :=
    ∃ j : ℕ, (j : ℕ∞) < C.len ∧ (s j : ℤ) - (N : ℤ) ≤ m ∧
      (C.dur j = ⊤ ∨ m ≤ (s j : ℤ) + (d j : ℤ) + (N : ℤ) - 1)
  let z : ℤ → Bool := fun m ↦
    if hm : inBlk m then C.pt hm.choose (m - (s hm.choose : ℤ)) else false
  have hz_eq : ∀ (j : ℕ), (j : ℕ∞) < C.len → ∀ (m : ℤ),
      (s j : ℤ) - (N : ℤ) ≤ m →
      (C.dur j = ⊤ ∨ m ≤ (s j : ℤ) + (d j : ℤ) + (N : ℤ) - 1) →
      z m = C.pt j (m - (s j : ℤ)) := by
    intro j hj m hm1 hm2
    have hm : inBlk m := ⟨j, hj, hm1, hm2⟩
    dsimp [z]
    rw [dite_eq_left hm]
    have hch : hm.choose = j := by
      rcases lt_trichotomy hm.choose j with hlt | heq | hgt
      · rcases hm.choose_spec.2.2 with htop | hle
        · have hsucc : ((hm.choose + 1 : ℕ) : ℕ∞) ≤ (j : ℕ∞) :=
            Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
          exact absurd htop (C.dur_finite_of_lt_last hm.choose (lt_of_le_of_lt hsucc hj))
        · linarith [hdisj hlt hj]
      · exact heq
      · rcases hm2 with htop | hle
        · have hsucc : ((j + 1 : ℕ) : ℕ∞) ≤ (hm.choose : ℕ∞) :=
            Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
          exact absurd htop (C.dur_finite_of_lt_last j (lt_of_le_of_lt hsucc hm.choose_spec.1))
        · linarith [hdisj hgt hm.choose_spec.1, hm.choose_spec.2.1]
    rw [hch]
  refine ⟨G, (z, singletonPath f), fun n ↦ mem_pathComp_source_singleton f (singletonPath f) n z,
    fun j hj l hl ↦ ?_⟩
  rw [pathComp_singleton_apply, pathComp_singleton_apply]
  have hdist_le :
      Dynamics.shiftWeightedDist ((⇑f)^[orbitSeqStart C G j + l] z) ((⇑f)^[l] (C.pt j)) ≤
        Metric.diam (Set.univ : Set Bool) * (2 / (2 : ℝ) ^ N) := by
    refine Dynamics.shiftWeightedDist_le_of_eq_on_Icc fun n hn ↦ ?_
    rw [Dynamics.twoSidedShift_iterate_apply, Dynamics.twoSidedShift_iterate_apply]
    have hn_bounds : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by omega
    have hupper : C.dur j = ⊤ ∨
        n + ((orbitSeqStart C G j + l : ℕ) : ℤ) ≤ (s j : ℤ) + (d j : ℤ) + (N : ℤ) - 1 := by
      cases hdur : C.dur j with
      | top => exact Or.inl rfl
      | coe m =>
        refine Or.inr ?_
        rw [hdur] at hl
        have hl_lt : l < m := Nat.cast_lt.mp hl
        have hd_eq : d j = m := by dsimp [d]; rw [hdur]; rfl
        have hs_eq : orbitSeqStart C G j = s j := rfl
        rw [hs_eq, hd_eq]
        push_cast
        omega
    have hcoord :
        z (n + ((orbitSeqStart C G j + l : ℕ) : ℤ)) =
          C.pt j (n + ((orbitSeqStart C G j + l : ℕ) : ℤ) - (s j : ℤ)) := by
      refine hz_eq j hj _ ?_ hupper
      have hs_eq : orbitSeqStart C G j = s j := rfl
      rw [hs_eq]
      push_cast
      linarith [hn_bounds.1]
    rw [hcoord]
    refine congrArg (C.pt j) ?_
    have hs_eq : orbitSeqStart C G j = s j := rfl
    rw [hs_eq]
    push_cast
    ring
  have hdiam_mul :
      Metric.diam (Set.univ : Set Bool) * (2 / (2 : ℝ) ^ N) ≤ 2 / (2 : ℝ) ^ N := by
    have h1 := mul_le_mul_of_nonneg_right boolDiscrete_diam_le_one
      (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ N)
    simpa using h1
  exact hdist_le.trans_lt (hdiam_mul.trans_lt hN)

private noncomputable def enumBoolBlock (n : ℕ) : Σ L : ℕ, (Fin L → Bool) :=
  (Encodable.decode₂ (Σ L : ℕ, (Fin L → Bool)) n).getD ⟨0, Fin.elim0⟩

private noncomputable def enumBlockStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => enumBlockStart k + (enumBoolBlock k).1 + 1

private lemma enumBlockStart_strictMono : StrictMono enumBlockStart :=
  strictMono_nat_of_lt_succ fun k ↦ by dsimp [enumBlockStart]; omega

private lemma self_le_enumBlockStart (k : ℕ) : k ≤ enumBlockStart k :=
  enumBlockStart_strictMono.id_le k

private noncomputable def transitiveShiftPoint : ℤ → Bool := fun i ↦
  if 0 ≤ i then
    let n : ℕ := i.toNat
    let k : ℕ := Nat.find (show ∃ k, n < enumBlockStart (k + 1) from
      ⟨n, lt_of_le_of_lt (self_le_enumBlockStart n)
        (enumBlockStart_strictMono (Nat.lt_succ_self n))⟩)
    if hidx : n - enumBlockStart k < (enumBoolBlock k).1 then
      (enumBoolBlock k).2 ⟨n - enumBlockStart k, hidx⟩
    else false
  else false

private lemma transitiveShiftPoint_block_apply (k : ℕ) (j : Fin (enumBoolBlock k).1) :
    transitiveShiftPoint ((enumBlockStart k + j.1 : ℕ) : ℤ) = (enumBoolBlock k).2 j := by
  classical
  dsimp [transitiveShiftPoint]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by positivity : (0 : ℤ) ≤ ↑(enumBlockStart k) + ↑↑j) h)]
  let n : ℕ := (↑(enumBlockStart k) + (↑j.1 : ℤ)).toNat
  have hn_eq : n = enumBlockStart k + j.1 := by
    dsimp [n]; rw [← Nat.cast_add, Int.toNat_natCast]
  have hex : ∃ m, n < enumBlockStart (m + 1) :=
    ⟨n, lt_of_le_of_lt (self_le_enumBlockStart n)
      (enumBlockStart_strictMono (Nat.lt_succ_self n))⟩
  have hk_eq : Nat.find hex = k := by
    apply le_antisymm
    · refine Nat.find_le ?_
      dsimp [enumBlockStart]
      omega
    · by_contra! hlt
      have hlt_spec : n < enumBlockStart (Nat.find hex + 1) := Nat.find_spec hex
      have hmono : enumBlockStart (Nat.find hex + 1) ≤ enumBlockStart k :=
        enumBlockStart_strictMono.monotone (Nat.succ_le_of_lt hlt)
      omega
  have hsub : n - enumBlockStart k = j.1 := by rw [hn_eq]; omega
  have hidx : n - enumBlockStart (Nat.find hex) < (enumBoolBlock (Nat.find hex)).1 := by
    rw [hk_eq, hsub]; exact j.2
  change (if hidx' : n - enumBlockStart (Nat.find hex) < (enumBoolBlock (Nat.find hex)).1 then
    (enumBoolBlock (Nat.find hex)).2 ⟨n - enumBlockStart (Nat.find hex), hidx'⟩ else false) =
    (enumBoolBlock k).2 j
  rw [dite_eq_left hidx]
  revert hidx
  rw [hk_eq, hsub]
  intro _
  rfl

private lemma transitiveShiftPoint_mem_transPathPoints :
    let f : (ℤ → Bool) ≃ₜ (ℤ → Bool) := Dynamics.twoSidedShift Bool
    have hv : f.toPartialHomeomorph ∈ FunctionSystem.singleton f :=
      FunctionSystem.mem_singleton_iff.mpr rfl
    transitiveShiftPoint ∈ transPathPoints (FunctionSystem.singleton f) (constPath hv) := by
  classical
  intro f hv
  refine ⟨fun n ↦ mem_pathComp_source_singleton f (constPath hv) n transitiveShiftPoint, ?_⟩
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨N, hN⟩ := exists_nat_two_div_two_pow_lt hε
  let w : Fin (2 * N + 1) → Bool := fun j ↦ y ((j.1 : ℤ) - (N : ℤ))
  let target : Σ L : ℕ, (Fin L → Bool) := ⟨2 * N + 1, w⟩
  let k : ℕ := Encodable.encode target
  have hk_dec : enumBoolBlock k = target := by
    dsimp [enumBoolBlock, k]
    rw [Encodable.decode₂_encode]
    rfl
  let t : ℕ := enumBlockStart k + N
  have hiter : pathComp (constPath hv) t transitiveShiftPoint = (⇑f)^[t] transitiveShiftPoint :=
    pathComp_singleton_twoSidedShift_bool t transitiveShiftPoint
  have hdist_le :
      Dynamics.shiftWeightedDist ((⇑f)^[t] transitiveShiftPoint) y ≤
        Metric.diam (Set.univ : Set Bool) * (2 / (2 : ℝ) ^ N) := by
    refine Dynamics.shiftWeightedDist_le_of_eq_on_Icc fun m hm ↦ ?_
    rw [Dynamics.twoSidedShift_iterate_apply]
    have hm_bounds : -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ) := by omega
    let idx : ℕ := (m + (N : ℤ)).toNat
    have hidx_lt : idx < (enumBoolBlock k).1 := by
      rw [hk_dec]; dsimp [target, idx]; omega
    have hm_add : m + (t : ℤ) = ((enumBlockStart k + idx : ℕ) : ℤ) := by
      dsimp [t, idx]; omega
    rw [hm_add, transitiveShiftPoint_block_apply k ⟨idx, hidx_lt⟩]
    have hcast_eq :
        ∀ (B : Σ L : ℕ, (Fin L → Bool)) (hB : B = target) (hlt : idx < B.1),
          B.2 ⟨idx, hlt⟩ = target.2 ⟨idx, hB ▸ hlt⟩ := by
      rintro B rfl _; rfl
    rw [hcast_eq (enumBoolBlock k) hk_dec hidx_lt]
    dsimp [target, w, idx]
    congr 1
    omega
  have hdiam_mul :
      Metric.diam (Set.univ : Set Bool) * (2 / (2 : ℝ) ^ N) ≤ 2 / (2 : ℝ) ^ N := by
    have h1 := mul_le_mul_of_nonneg_right boolDiscrete_diam_le_one
      (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ N)
    simpa using h1
  refine ⟨pathComp (constPath hv) t transitiveShiftPoint, ?_, ⟨t, rfl⟩⟩
  change Dynamics.shiftWeightedDist (pathComp (constPath hv) t transitiveShiftPoint) y < ε
  rw [hiter]
  exact hdist_le.trans_lt (hdiam_mul.trans_lt hN)

private lemma not_isUniformlyRigidPath_twoSidedShift_bool :
    let f : (ℤ → Bool) ≃ₜ (ℤ → Bool) := Dynamics.twoSidedShift Bool
    have hv : f.toPartialHomeomorph ∈ FunctionSystem.singleton f :=
      FunctionSystem.mem_singleton_iff.mpr rfl
    ¬ IsUniformlyRigidPath (FunctionSystem.singleton f) (constPath hv) := by
  intro f hv
  rintro ⟨m, hm_pos, _, hlim⟩
  obtain ⟨K, hK⟩ := hlim 1 zero_lt_one
  let n : ℕ := m K
  have hn_pos : 0 < n := hm_pos K
  let x : ℤ → Bool := fun i ↦ if i = (n : ℤ) then true else false
  have hdom : x ∈ admissibleDomain (FunctionSystem.singleton f) (constPath hv) :=
    fun k ↦ mem_pathComp_source_singleton f (constPath hv) k x
  have hlt := hK K le_rfl x hdom
  have hiter : pathComp (constPath hv) n x = (⇑f)^[n] x :=
    pathComp_singleton_twoSidedShift_bool n x
  rw [hiter] at hlt
  have h0 : dist (((⇑f)^[n] x) 0) (x 0) = 1 := by
    rw [Dynamics.twoSidedShift_iterate_apply]
    have hxn : x ((0 : ℤ) + (n : ℤ)) = true := by simp [x]
    have hx0 : x 0 = false := ite_eq_right_iff.mpr (by omega)
    rw [hxn, hx0]
    rfl
  have hle : (1 : ℝ) ≤ Dynamics.shiftWeightedDist ((⇑f)^[n] x) x := by
    have hcoord := Dynamics.div_two_pow_le_shiftWeightedDist ((⇑f)^[n] x) x 0
    rw [h0, Int.natAbs_zero, pow_zero, div_one] at hcoord
    exact hcoord
  change Dynamics.shiftWeightedDist ((⇑f)^[n] x) x < 1 at hlt
  linarith

/-- **Non-vacuity witness for Theorem C**: on `ℤ → Bool` equipped with the compact dyadically
weighted shift metric `Dynamics.shiftWeightedMetricSpace Bool` (where `Bool` has the discrete
`0-1` metric `Dynamics.boolDiscreteMetricSpace`), the singleton generalized IFS
`𝔙 = FunctionSystem.singleton (Dynamics.twoSidedShift Bool)` satisfies
`𝔙.IsIteratedFunctionSystem`, `HasGluingOrbitProperty 𝔙`, has a nonempty set of path-transitive
points `(transPathPoints 𝔙 (constPath hv)).Nonempty`, is not uniformly rigid along `constPath hv`,
and consequently has strictly positive topological entropy `0 < topEntropy 𝔙`. -/
theorem exists_nonvacuous_theoremC_witness :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := Dynamics.shiftWeightedMetricSpace Bool
    let f : (ℤ → Bool) ≃ₜ (ℤ → Bool) := Dynamics.twoSidedShift Bool
    let 𝔙 : FunctionSystem (ℤ → Bool) := FunctionSystem.singleton f
    have hv : f.toPartialHomeomorph ∈ 𝔙 := FunctionSystem.mem_singleton_iff.mpr rfl
    CompactSpace (ℤ → Bool) ∧
      𝔙.IsIteratedFunctionSystem ∧
      HasGluingOrbitProperty 𝔙 ∧
      (transPathPoints 𝔙 (constPath hv)).Nonempty ∧
      ¬ IsUniformlyRigidPath 𝔙 (constPath hv) ∧
      0 < topEntropy 𝔙 := by
  let f : (ℤ → Bool) ≃ₜ (ℤ → Bool) := Dynamics.twoSidedShift Bool
  let 𝔙 : FunctionSystem (ℤ → Bool) := FunctionSystem.singleton f
  have hv : f.toPartialHomeomorph ∈ 𝔙 := FunctionSystem.mem_singleton_iff.mpr rfl
  have hcomp : CompactSpace (ℤ → Bool) := Pi.compactSpace
  have hifs : 𝔙.IsIteratedFunctionSystem := by
    refine ⟨Set.univ, ?_, ?_⟩
    · refine ⟨f (fun _ ↦ false), mem_iUnion₂.mpr ⟨f.toPartialHomeomorph, hv, ?_⟩⟩
      exact ⟨fun _ ↦ false, ⟨mem_univ _, mem_univ _⟩, rfl⟩
    · intro x hx
      obtain ⟨v, hv_mem, y, _, rfl⟩ := mem_iUnion₂.mp hx
      have hveq : v = f.toPartialHomeomorph := FunctionSystem.mem_singleton_iff.mp hv_mem
      subst hveq
      exact mem_iUnion₂.mpr ⟨f.toPartialHomeomorph, hv, mem_univ _, mem_univ _⟩
  have hgop : HasGluingOrbitProperty 𝔙 := hasGluingOrbitProperty_twoSidedShift_bool
  have htran : (transPathPoints 𝔙 (constPath hv)).Nonempty :=
    ⟨transitiveShiftPoint, transitiveShiftPoint_mem_transPathPoints⟩
  have hnrig : ¬ IsUniformlyRigidPath 𝔙 (constPath hv) :=
    not_isUniformlyRigidPath_twoSidedShift_bool
  exact ⟨hcomp, hifs, hgop, htran, hnrig,
    topEntropy_pos_of_hasGluingOrbitProperty_constPath hgop hv htran hnrig⟩

end NonVacuityWitness

end Papers.arxiv_2604_11980
