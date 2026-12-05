module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ol'ga Sipacheva,
"Closed discrete bases in countable-dimensional topological vector spaces",
arXiv:2604.07948v3, https://arxiv.org/abs/2604.07948.
Original paper copyright (c) 2026 Ol'ga Sipacheva, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.07948/README.md.
-/

public import PaperLib.Topology.Algebra.Group.ArhangelskiiCondensation
public import Papers.arxiv_2604_07948.CompletionClosure

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Group.Compact

/-!
# Closed Discrete Bases in Countable Boolean Topological Groups

This module formalizes Sipacheva's shifted basis construction $\mathscr{E}''$ and main theorem from
Ol'ga Sipacheva, *Closed discrete bases in countable-dimensional topological vector spaces*
(`arXiv:2604.07948v3`, https://arxiv.org/abs/2604.07948, `base.tex` lines 99--109 and 248--369),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.07948».exists_closed_discrete_isBooleanBasis_of_normed`: every countable
  normed Boolean group admits a closed discrete Boolean basis.
- `Papers.«arxiv-2604.07948».exists_closed_discrete_isBooleanBasis`,
  `Papers.«arxiv-2604.07948».exists_closed_discrete_isBooleanBasisMul`: Sipacheva's main theorem
  (`base.tex` lines 99--101) — every countable $T_0$ Boolean topological group (in additive or
  multiplicative form) admits a closed discrete Boolean basis.

## Source correspondence

- Main Theorem (`base.tex` lines 99--101, proof lines 103--369):
  `Papers.«arxiv-2604.07948».exists_closed_discrete_isBooleanBasis_of_normed`,
  `Papers.«arxiv-2604.07948».exists_closed_discrete_isBooleanBasis`,
  `Papers.«arxiv-2604.07948».exists_closed_discrete_isBooleanBasisMul`.
-/

@[expose] public section

namespace Papers.arxiv_2604_07948

open AddGroup Filter Function Metric Set Topology
open scoped Pointwise

/-! ### 1. Sipacheva's Shifted Basis $\mathscr{E}''$ -/

section ShiftedBasis

private structure ShiftedBasisData {G : Type*} [NormedAddCommGroup G] [Module (ZMod 2) G]
    (b : Module.Basis ℕ (ZMod 2) G) where
  aLimit : UniformSpace.Completion G
  aLimit_notMem : aLimit ∉ Set.range ((↑) : G → UniformSpace.Completion G)
  aSeq : ℕ → G
  idxSeq : ℕ → ℕ
  idxSeq_zero_pos : 1 ≤ idxSeq 0
  idxSeq_strictMono : StrictMono idxSeq
  aSeq_zero : aSeq 0 = minNormBasis b (idxSeq 0)
  maxBasisIndex_aSeq : ∀ i : ℕ, maxBasisIndex (minNormBasis b) (aSeq i) = idxSeq i + 1
  odd_reducedLength_aSeq : ∀ i : ℕ, Odd (reducedLength (minNormBasis b) (aSeq i))
  tendsto_aSeq : Tendsto (fun i : ℕ ↦ (aSeq i : UniformSpace.Completion G)) atTop (𝓝 aLimit)

private lemma exists_shiftedBasisData {G : Type*} [NormedAddCommGroup G] [Module (ZMod 2) G]
    [Countable G] (b : Module.Basis ℕ (ZMod 2) G)
    (hnc : ¬ IsClosed (Set.range (minNormBasis b))) :
    Nonempty (ShiftedBasisData b) := by
  let b' := minNormBasis b
  let ι : G → UniformSpace.Completion G := (↑)
  obtain ⟨a, ha_notMem⟩ := exists_mem_completion_notMem_range_coe b hnc
  have h0_cl : (0 : G) ∈ closure (Set.range b') :=
    zero_mem_closure_range_minNormBasis_of_not_isClosed b hnc
  obtain ⟨cHat, hcHat_mem, hcHat_lim⟩ := mem_closure_iff_seq_limit.mp
    ((UniformSpace.Completion.denseRange_coe (α := G)).closure_eq ▸ Set.mem_univ a)
  choose c hc_eq using hcHat_mem
  have hc_lim : Tendsto (fun k ↦ ι (c k)) atTop (𝓝 a) :=
    hcHat_lim.congr fun k ↦ (hc_eq k).symm
  have hex_small : ∀ k : ℕ, ∃ m : ℕ, ‖b' m‖ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨y, ⟨m, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp h0_cl ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨m, by simpa [dist_zero_left] using hy⟩
  choose smallIdx hsmallIdx using hex_small
  let raw : ℕ → G := fun k ↦
    if Odd (reducedLength b' (c k)) then c k else c k + b' (smallIdx k)
  have hraw_odd : ∀ k : ℕ, Odd (reducedLength b' (raw k)) := fun k ↦ by
    dsimp [raw]
    split_ifs with hodd
    · exact hodd
    · exact (odd_reducedLength_add_basis_iff b' (c k) (smallIdx k)).mpr
        (Nat.not_odd_iff_even.mp hodd)
  have hraw_lim : Tendsto (fun k ↦ ι (raw k)) atTop (𝓝 a) := by
    have hdiff : Tendsto (fun k ↦ dist (ι (raw k)) (ι (c k))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
      dsimp [raw]
      split_ifs
      · simp
      · rw [UniformSpace.Completion.dist_eq, add_comm (c k), dist_add_self_left]
        exact (hsmallIdx k).le
    exact tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ dist_triangle (ι (raw k)) (ι (c k)) a)
        (by simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.mp hc_lim))
  have hraw_max : Tendsto (fun k ↦ maxBasisIndex b' (raw k)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    let S : Set G := {g : G | maxBasisIndex b' g ≤ M}
    have hS_fin : S.Finite := finite_setOf_maxBasisIndex_le b' M
    have hS_cl : IsClosed (ι '' S) := (hS_fin.image ι).isClosed
    have ha_notS : a ∉ ι '' S := fun ⟨g, _, hga⟩ ↦ ha_notMem ⟨g, hga⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hraw_lim.eventually (hS_cl.isOpen_compl.mem_nhds ha_notS))
    exact ⟨N, fun k hk ↦ le_of_lt (Nat.lt_of_not_ge fun hle ↦ hN k hk ⟨raw k, hle, rfl⟩)⟩
  have hstep : ∀ (i prev : ℕ), ∃ p : G × ℕ,
      prev < p.2 ∧ maxBasisIndex b' p.1 = p.2 + 1 ∧ Odd (reducedLength b' p.1) ∧
        dist (ι p.1) a < (1 / 2 : ℝ) ^ (i + 1) := fun i prev ↦ by
    have hev1 : ∀ᶠ k in atTop, prev + 2 ≤ maxBasisIndex b' (raw k) :=
      Filter.eventually_atTop.mpr ((tendsto_atTop_atTop.mp hraw_max) (prev + 2))
    have hev2 : ∀ᶠ k in atTop, dist (ι (raw k)) a < (1 / 2 : ℝ) ^ (i + 1) :=
      (tendsto_iff_dist_tendsto_zero.mp hraw_lim).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1)))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hpos : maxBasisIndex b' (raw k) ≠ 0 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    exact ⟨(raw k, m), by omega, hm, hraw_odd k, hk2⟩
  let pairSeq : ℕ → G × ℕ :=
    Nat.rec (motive := fun _ ↦ G × ℕ) (b' 1, 1) fun i prev ↦ Classical.choose (hstep i prev.2)
  have hpair_spec : ∀ i : ℕ,
      maxBasisIndex b' (pairSeq i).1 = (pairSeq i).2 + 1 ∧
        Odd (reducedLength b' (pairSeq i).1) := fun i ↦ by
    cases i with
    | zero =>
      dsimp [pairSeq]
      rw [maxBasisIndex_basis_apply, reducedLength_basis_apply]
      exact ⟨rfl, odd_one⟩
    | succ i =>
      obtain ⟨_, hmax, hodd, _⟩ := Classical.choose_spec (hstep i (pairSeq i).2)
      exact ⟨hmax, hodd⟩
  have hidx_mono : StrictMono (fun i ↦ (pairSeq i).2) :=
    strictMono_nat_of_lt_succ fun i ↦ (Classical.choose_spec (hstep i (pairSeq i).2)).1
  have htend : Tendsto (fun i ↦ ι (pairSeq i).1) atTop (𝓝 a) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)) ε hε
    refine ⟨N + 1, fun i hi ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hdist_lt : dist (ι (pairSeq (j + 1)).1) a < (1 / 2 : ℝ) ^ (j + 1) :=
      (Classical.choose_spec (hstep j (pairSeq j).2)).2.2.2
    have hpow_lt : (1 / 2 : ℝ) ^ (j + 1) < ε := by
      simpa using hN (j + 1) (by omega)
    exact hdist_lt.trans hpow_lt
  exact ⟨{
    aLimit := a
    aLimit_notMem := ha_notMem
    aSeq := fun i ↦ (pairSeq i).1
    idxSeq := fun i ↦ (pairSeq i).2
    idxSeq_zero_pos := le_rfl
    idxSeq_strictMono := hidx_mono
    aSeq_zero := rfl
    maxBasisIndex_aSeq := fun i ↦ (hpair_spec i).1
    odd_reducedLength_aSeq := fun i ↦ (hpair_spec i).2
    tendsto_aSeq := htend
  }⟩

namespace ShiftedBasisData

section Operations

variable {G : Type*} [NormedAddCommGroup G] [Module (ZMod 2) G]
  {b : Module.Basis ℕ (ZMod 2) G}

local notation "b'" => minNormBasis b

/-- Block boundary sequence $p_k = f^k(1) - 1$ (`p 0 = 0`, `p (k + 1) = d.idxSeq (p k)`). -/
private def blockStart (d : ShiftedBasisData b) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d.idxSeq (blockStart d k)

@[simp]
private theorem blockStart_zero (d : ShiftedBasisData b) : d.blockStart 0 = 0 := rfl

@[simp]
private theorem blockStart_succ (d : ShiftedBasisData b) (k : ℕ) :
    d.blockStart (k + 1) = d.idxSeq (d.blockStart k) := rfl

private theorem blockStart_strictMono (d : ShiftedBasisData b) : StrictMono d.blockStart := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  induction k with
  | zero =>
    rw [blockStart_zero, blockStart_succ, blockStart_zero]
    exact lt_of_lt_of_le Nat.zero_lt_one d.idxSeq_zero_pos
  | succ k ih =>
    rw [blockStart_succ, blockStart_succ]
    exact d.idxSeq_strictMono ih

private theorem blockStart_pos_of_pos (d : ShiftedBasisData b) {k : ℕ} (hk : 0 < k) :
    0 < d.blockStart k := by
  simpa using d.blockStart_strictMono hk

private theorem exists_block (d : ShiftedBasisData b) (m : ℕ) :
    ∃ k : ℕ, d.blockStart k ≤ m ∧ m < d.blockStart (k + 1) := by
  have hex : ∃ k : ℕ, m < d.blockStart (k + 1) := by
    obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp d.blockStart_strictMono.tendsto_atTop) (m + 1)
    have hlt : m < d.blockStart k := Nat.lt_of_succ_le (hk k le_rfl)
    exact ⟨k, hlt.trans (d.blockStart_strictMono (Nat.lt_succ_self k))⟩
  classical
  let k := Nat.find hex
  have hk_lt : m < d.blockStart (k + 1) := Nat.find_spec hex
  cases hk_eq : k with
  | zero =>
    rw [hk_eq] at hk_lt
    exact ⟨0, Nat.zero_le m, hk_lt⟩
  | succ k' =>
    rw [hk_eq] at hk_lt
    have hnot : ¬ m < d.blockStart (k' + 1) :=
      Nat.find_min hex (show k' < k by omega)
    exact ⟨k' + 1, not_lt.mp hnot, hk_lt⟩

/-- The unique block index $k$ such that `d.blockStart k ≤ m < d.blockStart (k + 1)`. -/
private noncomputable def blockOf (d : ShiftedBasisData b) (m : ℕ) : ℕ :=
  Nat.find (d.exists_block m)

private theorem blockStart_blockOf_le (d : ShiftedBasisData b) (m : ℕ) :
    d.blockStart (d.blockOf m) ≤ m :=
  (Nat.find_spec (d.exists_block m)).1

private theorem lt_blockStart_succ_blockOf (d : ShiftedBasisData b) (m : ℕ) :
    m < d.blockStart (d.blockOf m + 1) :=
  (Nat.find_spec (d.exists_block m)).2

private theorem blockOf_eq_iff (d : ShiftedBasisData b) {m k : ℕ} :
    d.blockOf m = k ↔ d.blockStart k ≤ m ∧ m < d.blockStart (k + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨d.blockStart_blockOf_le m, d.lt_blockStart_succ_blockOf m⟩,
    fun ⟨hlo, hhi⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : d.blockOf m + 1 ≤ k := hlt
    have h1 : m < d.blockStart k :=
      lt_of_lt_of_le (d.lt_blockStart_succ_blockOf m) (d.blockStart_strictMono.monotone hle)
    exact not_lt_of_ge hlo h1
  · have hle : k + 1 ≤ d.blockOf m := hgt
    have h1 : m < d.blockStart (d.blockOf m) :=
      lt_of_lt_of_le hhi (d.blockStart_strictMono.monotone hle)
    exact not_lt_of_ge (d.blockStart_blockOf_le m) h1

/-- Sipacheva's shifted sequence $(e''_n)_{n \in \mathbb{N}}$: $e''_0 = e'_1$, and for
$m \in [p_k, p_{k+1})$, $e''_{m+1} = e'_{m+1} + a_{f^k(1)}$. -/
private noncomputable def basisVec (d : ShiftedBasisData b) : ℕ → G
  | 0 => b' 0
  | m + 1 => b' m + d.aSeq (d.blockStart (d.blockOf m))

@[simp]
private theorem basisVec_zero (d : ShiftedBasisData b) : d.basisVec 0 = b' 0 := rfl

@[simp]
private theorem basisVec_succ (d : ShiftedBasisData b) (m : ℕ) :
    d.basisVec (m + 1) = b' m + d.aSeq (d.blockStart (d.blockOf m)) := rfl

private theorem maxBasisIndex_basisVec_succ (d : ShiftedBasisData b) (m : ℕ) :
    maxBasisIndex b' (d.basisVec (m + 1)) = d.blockStart (d.blockOf m + 1) + 1 := by
  rw [basisVec_succ]
  have hlt : maxBasisIndex b' (b' m) < maxBasisIndex b' (d.aSeq (d.blockStart (d.blockOf m))) := by
    rw [maxBasisIndex_basis_apply, d.maxBasisIndex_aSeq, ← blockStart_succ]
    exact Nat.add_lt_add_right (d.lt_blockStart_succ_blockOf m) 1
  rw [maxBasisIndex_add_eq_right_of_lt b' hlt, d.maxBasisIndex_aSeq, ← blockStart_succ]

private theorem basisVec_mem_span_lt_blockStart_succ (d : ShiftedBasisData b) {r n : ℕ}
    (hn : n < d.blockStart (r + 1) + 1) :
    d.basisVec n ∈ Submodule.span (ZMod 2) (b' '' {m | m < d.blockStart (r + 1) + 1}) := by
  rw [← maxBasisIndex_le_iff_mem_span_lt]
  cases n with
  | zero =>
    rw [basisVec_zero, maxBasisIndex_basis_apply]
    omega
  | succ m =>
    rw [d.maxBasisIndex_basisVec_succ]
    have hkr : d.blockOf m ≤ r := by
      by_contra hnot
      have hgt : r + 1 ≤ d.blockOf m := not_le.mp hnot
      have hle : d.blockStart (r + 1) ≤ m :=
        (d.blockStart_strictMono.monotone hgt).trans (d.blockStart_blockOf_le m)
      omega
    exact Nat.add_le_add_right (d.blockStart_strictMono.monotone (Nat.add_le_add_right hkr 1)) 1

/-- Linear independence of Sipacheva's shifted sequence $(e''_n)_{n \in \mathbb{N}}$ (`base.tex`
lines 288--330). -/
private theorem linearIndependent_basisVec (d : ShiftedBasisData b) :
    LinearIndependent (ZMod 2) d.basisVec := by
  rw [linearIndependent_iff']; intro s c hc i hi; by_contra hci
  let t0 := s.filter (fun n ↦ c n ≠ 0)
  have ht0_ne : t0.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  have hsum_t0 : (∑ n ∈ t0, d.basisVec n) = 0 := by
    have h1 : (∑ n ∈ t0, c n • d.basisVec n) = 0 := by
      rw [← hc]
      exact Finset.sum_subset (Finset.filter_subset _ s) fun n hn hnt ↦ by
        have hcn : c n = 0 := by simpa [t0, hn] using hnt
        simp [hcn]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).symm.trans h1
    have hcn : c n = 1 := by
      have hne : c n ≠ 0 := (Finset.mem_filter.mp hn).2
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact (h01 (c n)).resolve_left hne
    rw [hcn, one_smul]
  let M := t0.max' ht0_ne
  have hM_mem : M ∈ t0 := Finset.max'_mem t0 ht0_ne
  cases hM : M with
  | zero =>
    have ht0_eq : t0 = {0} := by
      ext n; refine ⟨fun hn ↦ Finset.mem_singleton.mpr ?_,
        fun hn ↦ Finset.mem_singleton.mp hn ▸ hM ▸ hM_mem⟩
      have hle : n ≤ M := Finset.le_max' t0 n hn
      omega
    rw [ht0_eq, Finset.sum_singleton, basisVec_zero] at hsum_t0
    exact (minNormBasis b).ne_zero 0 hsum_t0
  | succ mmax =>
    let k := d.blockOf mmax
    let stop := t0.filter (fun n ↦ d.blockStart k + 1 ≤ n)
    let slow := t0.filter (fun n ↦ n ≤ d.blockStart k)
    have hdisj : Disjoint stop slow :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt (Nat.lt_of_succ_le h1) h2
    have hunion : stop ∪ slow = t0 := by
      ext n; simp only [stop, slow, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hn ↦ (le_or_gt (d.blockStart k + 1) n).imp
        (⟨hn, ·⟩) (fun hlt ↦ ⟨hn, Nat.lt_succ_iff.mp hlt⟩)⟩
    have hsplit : (∑ n ∈ stop, d.basisVec n) + ∑ n ∈ slow, d.basisVec n = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hsum_t0]
    have hlow_bound : maxBasisIndex b' (∑ n ∈ slow, d.basisVec n) ≤ d.blockStart k + 1 := by
      refine (maxBasisIndex_finset_sum_le b' slow d.basisVec).trans (Finset.sup_le fun n hn ↦ ?_)
      have hn_le : n ≤ d.blockStart k := (Finset.mem_filter.mp hn).2
      cases n with
      | zero =>
        rw [basisVec_zero, maxBasisIndex_basis_apply]
        omega
      | succ m =>
        rw [d.maxBasisIndex_basisVec_succ]
        have hlt_k : d.blockOf m < k := by
          by_contra hnot
          have hge : k ≤ d.blockOf m := not_lt.mp hnot
          have hle : d.blockStart k ≤ m :=
            (d.blockStart_strictMono.monotone hge).trans (d.blockStart_blockOf_le m)
          omega
        exact Nat.add_le_add_right (d.blockStart_strictMono.monotone (Nat.succ_le_of_lt hlt_k)) 1
    let t : Finset ℕ := stop.biUnion (fun n ↦ {n - 1})
    have ht_bij : ∀ n ∈ stop,
        ∃ m, n = m + 1 ∧ d.blockStart k ≤ m ∧ m < d.blockStart (k + 1) := by
      intro n hn
      obtain ⟨hn_t0, hn_ge⟩ := Finset.mem_filter.mp hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm_le_mmax : m ≤ mmax := by
        have hle : m + 1 ≤ M := Finset.le_max' t0 (m + 1) hn_t0
        omega
      refine ⟨m, rfl, by omega, lt_of_le_of_lt hm_le_mmax (d.lt_blockStart_succ_blockOf mmax)⟩
    have hstop_eq_image : stop = t.image (· + 1) := by
      ext n; simp only [t, Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton]
      refine ⟨fun hn ↦ ?_, ?_⟩
      · obtain ⟨m, rfl, _, _⟩ := ht_bij n hn
        exact ⟨m, ⟨m + 1, hn, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨n', hn', rfl⟩, rfl⟩
        obtain ⟨m', hm'_eq, _, _⟩ := ht_bij n' hn'
        subst hm'_eq; exact hn'
    have htop_sum : (∑ n ∈ stop, d.basisVec n) =
        (∑ m ∈ t, b' m) + t.card • d.aSeq (d.blockStart k) := by
      rw [hstop_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      have hterm : ∀ m ∈ t, d.basisVec (m + 1) = b' m + d.aSeq (d.blockStart k) := by
        intro m hm
        have hm_stop : m + 1 ∈ stop := by
          rw [hstop_eq_image]; exact Finset.mem_image_of_mem _ hm
        obtain ⟨m', hm'_eq, hlo, hhi⟩ := ht_bij (m + 1) hm_stop
        have hmm : m = m' := by omega
        subst hmm
        rw [basisVec_succ, d.blockOf_eq_iff.mpr ⟨hlo, hhi⟩]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const]
    have hmmax_mem_t : mmax ∈ t := by
      simp only [t, Finset.mem_biUnion, Finset.mem_singleton]
      refine ⟨mmax + 1, Finset.mem_filter.mpr ⟨hM ▸ hM_mem, ?_⟩, rfl⟩
      have hlo := d.blockStart_blockOf_le mmax
      change d.blockStart k ≤ mmax at hlo
      omega
    have ht_ne : t.Nonempty := ⟨mmax, hmmax_mem_t⟩
    have htop_gt : d.blockStart k + 1 < maxBasisIndex b' (∑ n ∈ stop, d.basisVec n) := by
      rw [htop_sum]
      rcases Nat.even_or_odd t.card with heven | hodd
      · obtain ⟨r, hr⟩ := heven
        have hzero : t.card • d.aSeq (d.blockStart k) = 0 := by
          rw [hr, ← two_mul, mul_nsmul, ZModModule.char_nsmul_eq_zero 2, nsmul_zero]
        rw [hzero, add_zero]
        have hcard_ge : 2 ≤ t.card := by
          have hpos : 0 < t.card := Finset.card_pos.mpr ht_ne
          omega
        have hmmax_gt : d.blockStart k < mmax := by
          obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
          have h1_le : m₁ ≤ mmax := by
            have h1s : m₁ + 1 ∈ t0 :=
              (Finset.mem_filter.mp (hstop_eq_image ▸ Finset.mem_image_of_mem (· + 1) hm₁)).1
            have hle := Finset.le_max' t0 (m₁ + 1) h1s; omega
          have h2_le : m₂ ≤ mmax := by
            have h2s : m₂ + 1 ∈ t0 :=
              (Finset.mem_filter.mp (hstop_eq_image ▸ Finset.mem_image_of_mem (· + 1) hm₂)).1
            have hle := Finset.le_max' t0 (m₂ + 1) h2s; omega
          have h1_ge : d.blockStart k ≤ m₁ := by
            obtain ⟨_, _, hlo, _⟩ :=
              ht_bij (m₁ + 1) (hstop_eq_image ▸ Finset.mem_image_of_mem (· + 1) hm₁)
            omega
          have h2_ge : d.blockStart k ≤ m₂ := by
            obtain ⟨_, _, hlo, _⟩ :=
              ht_bij (m₂ + 1) (hstop_eq_image ▸ Finset.mem_image_of_mem (· + 1) hm₂)
            omega
          omega
        have hmax_sum : maxBasisIndex b' (∑ m ∈ t, b' m) = mmax + 1 := by
          rw [maxBasisIndex_def, support_repr_sum_finset]
          refine le_antisymm (Finset.sup_le fun m hm ↦ ?_)
            (Finset.le_sup (f := (· + 1)) hmmax_mem_t)
          have hms : m + 1 ∈ t0 :=
            (Finset.mem_filter.mp (hstop_eq_image ▸ Finset.mem_image_of_mem (· + 1) hm)).1
          have hle := Finset.le_max' t0 (m + 1) hms
          omega
        rw [hmax_sum]; omega
      · obtain ⟨r, hr⟩ := hodd
        have hsingle : t.card • d.aSeq (d.blockStart k) = d.aSeq (d.blockStart k) := by
          rw [hr, add_nsmul, mul_comm 2 r, mul_nsmul, ZModModule.char_nsmul_eq_zero 2,
            zero_add, one_nsmul]
        rw [hsingle]
        have hlt_a :
            maxBasisIndex b' (∑ m ∈ t, b' m) < maxBasisIndex b' (d.aSeq (d.blockStart k)) := by
          rw [d.maxBasisIndex_aSeq, ← blockStart_succ]
          refine (maxBasisIndex_finset_sum_le b' t b').trans_lt ?_
          rw [Finset.sup_lt_iff (Nat.succ_pos _)]
          intro m hm
          obtain ⟨_, _, _, hhi⟩ :=
            ht_bij (m + 1) (hstop_eq_image ▸ Finset.mem_image_of_mem (· + 1) hm)
          rw [maxBasisIndex_basis_apply]
          omega
        rw [maxBasisIndex_add_eq_right_of_lt b' hlt_a, d.maxBasisIndex_aSeq, ← blockStart_succ]
        exact Nat.add_lt_add_right (d.blockStart_strictMono (Nat.lt_succ_self k)) 1
    have htotal_gt : d.blockStart k + 1 <
        maxBasisIndex b' ((∑ n ∈ stop, d.basisVec n) + ∑ n ∈ slow, d.basisVec n) := by
      rw [maxBasisIndex_add_eq_left_of_lt b' (lt_of_le_of_lt hlow_bound htop_gt)]
      exact htop_gt
    rw [hsplit, maxBasisIndex_zero] at htotal_gt
    omega

/-- Sipacheva's shifted sequence $(e''_n)_{n \in \mathbb{N}}$ spans $G$ over `ZMod 2` (`base.tex`
lines 286--287). -/
private theorem span_range_basisVec (d : ShiftedBasisData b) :
    Submodule.span (ZMod 2) (Set.range d.basisVec) = ⊤ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [eq_top_iff, ← (minNormBasis b).span_eq, Submodule.span_le]; rintro _ ⟨m, rfl⟩
  obtain ⟨r, _, hhi⟩ := d.exists_block m
  let N := d.blockStart (r + 1) + 1
  let V : Submodule (ZMod 2) G := Submodule.span (ZMod 2) (b' '' {j | j < N})
  let W : Submodule (ZMod 2) G := Submodule.span (ZMod 2) (d.basisVec '' {n | n < N})
  have hWV : W ≤ V := Submodule.span_le.mpr fun _ ⟨n, hn, hEq⟩ ↦
    hEq ▸ d.basisVec_mem_span_lt_blockStart_succ hn
  have hbij_N : Set.BijOn (fun i : Fin N ↦ (i : ℕ)) Set.univ {j | j < N} :=
    ⟨fun i _ ↦ i.isLt, fun _ _ _ _ h ↦ Fin.ext h, fun j hj ↦ ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩⟩
  have hV_eq : V = Submodule.span (ZMod 2) (Set.range fun i : Fin N ↦ b' i) := by
    dsimp [V]; rw [← hbij_N.image_eq, Set.image_image, Set.image_univ]
  have hW_eq : W = Submodule.span (ZMod 2) (Set.range fun i : Fin N ↦ d.basisVec i) := by
    dsimp [W]; rw [← hbij_N.image_eq, Set.image_image, Set.image_univ]
  have hli_V : LinearIndependent (ZMod 2) (fun i : Fin N ↦ b' i) :=
    (minNormBasis b).linearIndependent.comp Fin.val Fin.val_injective
  have hli_W : LinearIndependent (ZMod 2) (fun i : Fin N ↦ d.basisVec i) :=
    d.linearIndependent_basisVec.comp Fin.val Fin.val_injective
  have hfin_V : Module.finrank (ZMod 2) V = N := by
    rw [hV_eq, finrank_span_eq_card hli_V, Fintype.card_fin]
  have hfin_W : Module.finrank (ZMod 2) W = N := by
    rw [hW_eq, finrank_span_eq_card hli_W, Fintype.card_fin]
  have _ : FiniteDimensional (ZMod 2) V := by
    rw [hV_eq]; exact FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range _)
  have heq_WV : W = V := Submodule.eq_of_le_of_finrank_eq hWV (hfin_W.trans hfin_V.symm)
  have hbm_V : b' m ∈ V := Submodule.subset_span ⟨m, Nat.lt_succ_of_lt hhi, rfl⟩
  have hbm_W : b' m ∈ W := heq_WV ▸ hbm_V
  exact Submodule.span_mono (Set.image_subset_range _ _) hbm_W

/-- Bundled `ZMod 2`-basis $\mathscr{E}'' = \{e''_0, e''_1, \dots\}$ constructed from `d`. -/
private noncomputable def shiftedBasis (d : ShiftedBasisData b) : Module.Basis ℕ (ZMod 2) G :=
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Module.Basis.mk d.linearIndependent_basisVec d.span_range_basisVec.ge

@[simp]
private theorem shiftedBasis_apply (d : ShiftedBasisData b) (n : ℕ) :
    d.shiftedBasis n = d.basisVec n := by simp [shiftedBasis]

private theorem isBooleanBasis_range (d : ShiftedBasisData b) :
    IsBooleanBasis (Set.range d.basisVec) := by
  have hr : Set.range d.shiftedBasis = Set.range d.basisVec := by
    ext x; simp
  rw [← hr]
  exact Papers.arxiv_2604_07948.isBooleanBasis_range d.shiftedBasis

private theorem bddAbove_blockOf_of_tendsto (d : ShiftedBasisData b) {g : G} {r : ℕ → ℕ}
    (hlim : Tendsto (fun j : ℕ ↦ ((d.basisVec (r j + 1) : G) : UniformSpace.Completion G))
      atTop (𝓝 (g : UniformSpace.Completion G))) :
    BddAbove (Set.range fun j : ℕ ↦ d.blockOf (r j)) := by
  by_contra hunbdd
  rw [not_bddAbove_iff] at hunbdd
  let k : ℕ → ℕ := fun j ↦ d.blockOf (r j)
  have hunbdd_pair : ∀ m : ℕ, ∃ j : ℕ, m < j ∧ k m < k j := fun m ↦ by
    let B := max ((Finset.Iic m).sup k) (k m)
    obtain ⟨_, ⟨j, rfl⟩, hlt⟩ := hunbdd B
    refine ⟨j, ?_, lt_of_le_of_lt (le_max_right _ _) hlt⟩
    by_contra hle
    have hle_sup : k j ≤ (Finset.Iic m).sup k :=
      Finset.le_sup (f := k) (Finset.mem_Iic.mpr (not_lt.mp hle))
    exact not_lt_of_ge (le_trans hle_sup (le_max_left _ _)) hlt
  let subIdx : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 fun _ prev ↦
    Classical.choose (hunbdd_pair prev)
  have hsub_mono : StrictMono subIdx := strictMono_nat_of_lt_succ fun t ↦
    (Classical.choose_spec (hunbdd_pair (subIdx t))).1
  have hk_sub_mono : StrictMono (k ∘ subIdx) := strictMono_nat_of_lt_succ fun t ↦
    (Classical.choose_spec (hunbdd_pair (subIdx t))).2
  have ha_sub_lim : Tendsto
      (fun t : ℕ ↦ (d.aSeq (d.blockStart (k (subIdx t))) : UniformSpace.Completion G))
      atTop (𝓝 d.aLimit) :=
    (d.tendsto_aSeq.comp d.blockStart_strictMono.tendsto_atTop).comp hk_sub_mono.tendsto_atTop
  have hb_sub_lim : Tendsto (fun t : ℕ ↦ (b' (r (subIdx t)) : UniformSpace.Completion G))
      atTop (𝓝 ((g : UniformSpace.Completion G) + d.aLimit)) := by
    have h1 : ∀ t : ℕ, (b' (r (subIdx t)) : UniformSpace.Completion G) =
        (d.basisVec (r (subIdx t) + 1) : UniformSpace.Completion G) +
          (d.aSeq (d.blockStart (k (subIdx t))) : UniformSpace.Completion G) := fun t ↦ by
      rw [basisVec_succ, UniformSpace.Completion.coe_add, add_assoc,
        (isBooleanAddGroup_completion (G := G)).add_self, add_zero]
    exact ((hlim.comp hsub_mono.tendsto_atTop).add ha_sub_lim).congr fun t ↦ (h1 t).symm
  have hb_cauchy : CauchySeq (fun t ↦ b' (r (subIdx t))) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hb_sub_lim.cauchySeq ε hε
    exact ⟨M, fun m hm n hn ↦ by
      simpa [UniformSpace.Completion.dist_eq] using hM m hm n hn⟩
  have hb_len : ∀ t, b' (r (subIdx t)) ∈ reducedLengthEqSet b' 1 := fun t ↦ by
    rw [reducedLengthEqSet_one]; exact ⟨r (subIdx t), rfl⟩
  rcases eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis b hb_len hb_cauchy with
    ⟨x, _, hev⟩ | hzero
  · have hlim_x : (g : UniformSpace.Completion G) + d.aLimit = (x : UniformSpace.Completion G) :=
      tendsto_nhds_unique_of_frequently_eq hb_sub_lim tendsto_const_nhds
        (hev.mono fun t ht ↦ congrArg ((↑) : G → UniformSpace.Completion G) ht).frequently
    have ha_eq : d.aLimit = ((g + x : G) : UniformSpace.Completion G) := by
      calc d.aLimit = ((g : UniformSpace.Completion G) + d.aLimit) +
            (g : UniformSpace.Completion G) := by
              rw [add_comm (g : UniformSpace.Completion G), add_assoc,
                (isBooleanAddGroup_completion (G := G)).add_self, add_zero]
        _ = (x : UniformSpace.Completion G) + (g : UniformSpace.Completion G) := by rw [hlim_x]
        _ = ((g + x : G) : UniformSpace.Completion G) := by
              rw [add_comm, UniformSpace.Completion.coe_add]
    exact d.aLimit_notMem ⟨g + x, ha_eq.symm⟩
  · have hzero_ι : Tendsto (fun t ↦ (b' (r (subIdx t)) : UniformSpace.Completion G)) atTop (𝓝 0) :=
      ((UniformSpace.Completion.continuous_coe G).continuousAt.tendsto.comp hzero : _)
    have hlim0 : (g : UniformSpace.Completion G) + d.aLimit = 0 :=
      tendsto_nhds_unique hb_sub_lim hzero_ι
    have ha_eq : d.aLimit = (g : UniformSpace.Completion G) := by
      calc d.aLimit = ((g : UniformSpace.Completion G) + d.aLimit) +
            (g : UniformSpace.Completion G) := by
              rw [add_comm (g : UniformSpace.Completion G), add_assoc,
                (isBooleanAddGroup_completion (G := G)).add_self, add_zero]
        _ = 0 + (g : UniformSpace.Completion G) := by rw [hlim0]
        _ = (g : UniformSpace.Completion G) := zero_add _
    exact d.aLimit_notMem ⟨g, ha_eq.symm⟩

private theorem false_of_aSeq_blockStart_mem_add (d : ShiftedBasisData b) {g : G} {k₁ k₀ : ℕ}
    (hg_eq : g = d.aSeq (d.blockStart k₁))
    {α : UniformSpace.Completion G}
    (hα : α ∈ ((↑) : G → UniformSpace.Completion G) '' Set.range b' ∪ {0})
    (hακ : α + (d.aSeq (d.blockStart k₀) : UniformSpace.Completion G) =
      (g : UniformSpace.Completion G))
    {φ : ℕ → ℕ} {r : ℕ → ℕ}
    (hφ_eq : ∀ t : ℕ, d.blockOf (r (φ t)) = k₁)
    (hb_zero : Tendsto (fun t ↦ b' (r (φ t))) atTop (𝓝 0)) : False := by
  rcases hα with ⟨b₀, ⟨r₀, rfl⟩, rfl⟩ | rfl
  · have hg_eq' : g = b' r₀ + d.aSeq (d.blockStart k₀) :=
      UniformSpace.Completion.coe_injective (α := G)
        (by rw [UniformSpace.Completion.coe_add, hακ])
    have hodd_sum : Odd (reducedLength b' (d.aSeq (d.blockStart k₁) +
        (b' r₀ + d.aSeq (d.blockStart k₀)))) := by
      rw [odd_reducedLength_add_iff, odd_reducedLength_add_iff]
      have h1 := d.odd_reducedLength_aSeq (d.blockStart k₁)
      have h2 : Odd (reducedLength b' (b' r₀)) := by
        rw [reducedLength_basis_apply]
        exact odd_one
      have h3 := d.odd_reducedLength_aSeq (d.blockStart k₀)
      tauto
    have hzero_sum : d.aSeq (d.blockStart k₁) + (b' r₀ + d.aSeq (d.blockStart k₀)) = 0 := by
      rw [← hg_eq, ← hg_eq', ZModModule.add_self]
    rw [hzero_sum, reducedLength_zero] at hodd_sum
    exact Nat.not_odd_zero hodd_sum
  · have hfin_set : (b' '' {m : ℕ | m < d.blockStart (k₁ + 1)}).Finite :=
      (Set.finite_lt_nat _).image b'
    have h0_notMem : (0 : G) ∉ b' '' {m : ℕ | m < d.blockStart (k₁ + 1)} := fun ⟨m, _, hm⟩ ↦
      (minNormBasis b).ne_zero m hm
    have hev_notMem : ∀ᶠ t in atTop, b' (r (φ t)) ∉ b' '' {m : ℕ | m < d.blockStart (k₁ + 1)} :=
      hb_zero.eventually (hfin_set.isClosed.isOpen_compl.mem_nhds h0_notMem)
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev_notMem
    have hr_lt : r (φ T) < d.blockStart (k₁ + 1) := (d.blockOf_eq_iff.mp (hφ_eq T)).2
    exact hT T le_rfl ⟨r (φ T), hr_lt, rfl⟩

private theorem false_of_mem_add_range_blockStart (d : ShiftedBasisData b) {g : G}
    {y : ℕ → UniformSpace.Completion G} {J : ℕ} {r : ℕ → ℕ}
    (hr_eq : ∀ j : ℕ, y (j + J) = (d.basisVec (r j + 1) : UniformSpace.Completion G))
    (hy_ne : ∀ n : ℕ, y n ≠ (g : UniformSpace.Completion G))
    (hyt_lim : Tendsto (fun j : ℕ ↦ (d.basisVec (r j + 1) : UniformSpace.Completion G))
      atTop (𝓝 (g : UniformSpace.Completion G)))
    {α : UniformSpace.Completion G}
    (hα : α ∈ ((↑) : G → UniformSpace.Completion G) '' Set.range b' ∪ {0})
    {k₀ : ℕ}
    (hακ : α + (d.aSeq (d.blockStart k₀) : UniformSpace.Completion G) =
      (g : UniformSpace.Completion G)) : False := by
  obtain ⟨Kmax, hKmax⟩ := d.bddAbove_blockOf_of_tendsto hyt_lim
  let k : ℕ → ℕ := fun j ↦ d.blockOf (r j)
  have hrange_fin : (Set.range k).Finite :=
    (Set.finite_Iic Kmax).subset fun _ ⟨j, hj⟩ ↦ hj ▸ hKmax ⟨j, rfl⟩
  obtain ⟨k₁, hinf_fiber⟩ : ∃ k₁ : ℕ, ({j : ℕ | k j = k₁}).Infinite := by
    have _ : Finite (Set.range k) := hrange_fin.to_subtype
    let k' : ℕ → Set.range k := fun j ↦ ⟨k j, ⟨j, rfl⟩⟩
    obtain ⟨⟨k₁, _⟩, hinf⟩ := Finite.exists_infinite_fiber k'
    rw [Set.infinite_coe_iff] at hinf
    exact ⟨k₁, hinf.mono fun j hj ↦ congrArg Subtype.val hj⟩
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (Classical.choose (hinf_fiber.exists_gt 0))
    fun _ prev ↦ Classical.choose (hinf_fiber.exists_gt prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun t ↦
    (Classical.choose_spec (hinf_fiber.exists_gt (φ t))).2
  have hφ_eq : ∀ t : ℕ, d.blockOf (r (φ t)) = k₁ := fun t ↦ by
    cases t with
    | zero => exact (Classical.choose_spec (hinf_fiber.exists_gt 0)).1
    | succ t => exact (Classical.choose_spec (hinf_fiber.exists_gt (φ t))).1
  have hb_lim_G : Tendsto (fun t ↦ b' (r (φ t))) atTop (𝓝 (g + d.aSeq (d.blockStart k₁))) := by
    have h1 : ∀ t : ℕ, (b' (r (φ t)) : UniformSpace.Completion G) =
        (d.basisVec (r (φ t) + 1) : UniformSpace.Completion G) +
          (d.aSeq (d.blockStart k₁) : UniformSpace.Completion G) := fun t ↦ by
      rw [basisVec_succ, UniformSpace.Completion.coe_add, hφ_eq t, add_assoc,
        (isBooleanAddGroup_completion (G := G)).add_self, add_zero]
    have hlim_ι : Tendsto (fun t ↦ (b' (r (φ t)) : UniformSpace.Completion G)) atTop
        (𝓝 ((g + d.aSeq (d.blockStart k₁) : G) : UniformSpace.Completion G)) := by
      rw [UniformSpace.Completion.coe_add]
      exact ((hyt_lim.comp hφ_mono.tendsto_atTop).add tendsto_const_nhds).congr fun t ↦ (h1 t).symm
    rw [Metric.tendsto_nhds] at hlim_ι ⊢
    simpa [UniformSpace.Completion.dist_eq] using hlim_ι
  have hb_not_const : ¬ ∃ x, ∀ᶠ t in atTop, b' (r (φ t)) = x := fun ⟨x, hx⟩ ↦ by
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hx
    have hlim_x : g + d.aSeq (d.blockStart k₁) = x :=
      tendsto_nhds_unique hb_lim_G (tendsto_const_nhds.congr' (hx.mono fun _ ht ↦ ht.symm))
    have hy_eq_g : y (φ T + J) = (g : UniformSpace.Completion G) := by
      rw [hr_eq (φ T), basisVec_succ, hφ_eq T, hT T le_rfl, ← hlim_x, add_assoc,
        ZModModule.add_self, add_zero]
    exact hy_ne (φ T + J) hy_eq_g
  have hb_len : ∀ t, b' (r (φ t)) ∈ reducedLengthEqSet b' 1 := fun t ↦ by
    rw [reducedLengthEqSet_one]; exact ⟨r (φ t), rfl⟩
  have hb_zero : Tendsto (fun t ↦ b' (r (φ t))) atTop (𝓝 0) :=
    tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const b hb_len hb_lim_G.cauchySeq
      hb_not_const
  have hg_eq : g = d.aSeq (d.blockStart k₁) := by
    have hsum0 : g + d.aSeq (d.blockStart k₁) = 0 := tendsto_nhds_unique hb_lim_G hb_zero
    calc g = (g + d.aSeq (d.blockStart k₁)) + d.aSeq (d.blockStart k₁) := by
          rw [add_assoc, ZModModule.add_self, add_zero]
      _ = 0 + d.aSeq (d.blockStart k₁) := by rw [hsum0]
      _ = d.aSeq (d.blockStart k₁) := zero_add _
  exact d.false_of_aSeq_blockStart_mem_add hg_eq hα hακ hφ_eq hb_zero

private theorem not_mem_closure_completion_image_diff_singleton (d : ShiftedBasisData b) (g : G) :
    (g : UniformSpace.Completion G) ∉
      closure (((↑) : G → UniformSpace.Completion G) '' Set.range d.basisVec \
        {(g : UniformSpace.Completion G)}) := by
  intro hcl
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hnot_ev0 : ¬ ∃ᶠ j in atTop, y j = (d.basisVec 0 : UniformSpace.Completion G) :=
    fun hfreq ↦ by
    have hgeq : (g : UniformSpace.Completion G) = (d.basisVec 0 : UniformSpace.Completion G) :=
      tendsto_nhds_unique_of_frequently_eq hy_lim tendsto_const_nhds hfreq
    obtain ⟨j, hj⟩ := hfreq.exists
    exact (hy_mem j).2 (hj.trans hgeq.symm)
  rw [Filter.not_frequently] at hnot_ev0
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hnot_ev0
  have hy_tail : ∀ j : ℕ, ∃ m : ℕ, y (j + J) = (d.basisVec (m + 1) : UniformSpace.Completion G) :=
    fun j ↦ by
      obtain ⟨_, ⟨n, rfl⟩, hyn⟩ := (hy_mem (j + J)).1
      cases n with
      | zero => exact absurd hyn.symm (hJ (j + J) (Nat.le_add_left J j))
      | succ m => exact ⟨m, hyn.symm⟩
  choose r hr_eq using hy_tail
  have hyt_lim : Tendsto (fun j : ℕ ↦ (d.basisVec (r j + 1) : UniformSpace.Completion G))
      atTop (𝓝 (g : UniformSpace.Completion G)) :=
    (hy_lim.comp (tendsto_add_atTop_nat J)).congr hr_eq
  let A : Set (UniformSpace.Completion G) :=
    ((↑) : G → UniformSpace.Completion G) '' Set.range b' ∪ {0}
  let K : Set (UniformSpace.Completion G) :=
    insert d.aLimit (Set.range fun k : ℕ ↦ (d.aSeq (d.blockStart k) : UniformSpace.Completion G))
  have hA_cl : IsClosed A := isClosed_image_range_minNormBasis_union_zero b
  have hK_cpt : IsCompact K :=
    (d.tendsto_aSeq.comp d.blockStart_strictMono.tendsto_atTop).isCompact_insert_range
  have hF_cl : IsClosed (A + K) := by
    refine isSeqClosed_iff_isClosed.mp fun w z hw_mem hw_lim ↦ ?_
    choose a ha_mem k hk_mem hw_eq using fun n ↦ Set.mem_add.mp (hw_mem n)
    obtain ⟨κ, hκ_mem, φ, hφ_mono, hk_lim⟩ := hK_cpt.tendsto_subseq hk_mem
    have ha_lim : Tendsto (fun m ↦ a (φ m)) atTop (𝓝 (z - κ)) := by
      have h1 : ∀ m, a (φ m) = w (φ m) - k (φ m) := fun m ↦ by
        rw [← hw_eq (φ m), add_sub_cancel_right]
      exact ((hw_lim.comp hφ_mono.tendsto_atTop).sub hk_lim).congr fun m ↦ (h1 m).symm
    have hzk_mem : z - κ ∈ A :=
      hA_cl.mem_of_tendsto ha_lim (Filter.Eventually.of_forall fun m ↦ ha_mem (φ m))
    exact ⟨z - κ, hzk_mem, κ, hκ_mem, sub_add_cancel z κ⟩
  have hsub_F : ∀ m : ℕ, (d.basisVec (m + 1) : UniformSpace.Completion G) ∈ A + K := fun m ↦ by
    rw [basisVec_succ, UniformSpace.Completion.coe_add]
    exact Set.add_mem_add (Or.inl ⟨b' m, ⟨m, rfl⟩, rfl⟩) (Or.inr ⟨d.blockOf m, rfl⟩)
  have hig_F : (g : UniformSpace.Completion G) ∈ A + K :=
    hF_cl.mem_of_tendsto hyt_lim (Filter.Eventually.of_forall fun j ↦ hsub_F (r j))
  rcases Set.mem_add.mp hig_F with ⟨α, hα, κ, hκ, hακ⟩
  rcases hκ with hka | ⟨k₀, rfl⟩
  · subst hka
    obtain ⟨x, rfl⟩ : ∃ x : G, α = (x : UniformSpace.Completion G) := by
      rcases hα with ⟨x, _, rfl⟩ | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨0, rfl⟩
    have ha_eq : d.aLimit = ((g + x : G) : UniformSpace.Completion G) := by
      calc d.aLimit = ((x : UniformSpace.Completion G) + d.aLimit) +
            (x : UniformSpace.Completion G) := by
              rw [add_comm (x : UniformSpace.Completion G), add_assoc,
                (isBooleanAddGroup_completion (G := G)).add_self, add_zero]
        _ = (g : UniformSpace.Completion G) + (x : UniformSpace.Completion G) := by rw [hακ]
        _ = ((g + x : G) : UniformSpace.Completion G) := (UniformSpace.Completion.coe_add g x).symm
    exact d.aLimit_notMem ⟨g + x, ha_eq.symm⟩
  · exact d.false_of_mem_add_range_blockStart hr_eq (fun n ↦ (hy_mem n).2) hyt_lim hα hακ

/-- Sipacheva's shifted basis $\mathscr{E}''$ is closed and discrete in $G$ (`base.tex` lines
331--368). -/
private theorem isClosed_and_isDiscrete_range (d : ShiftedBasisData b) :
    IsClosed (Set.range d.basisVec) ∧ IsDiscrete (Set.range d.basisVec) := by
  let ι : G → UniformSpace.Completion G := (↑)
  refine ⟨closure_subset_iff_isClosed.mp fun g hg_cl ↦ ?_,
    isDiscrete_iff_forall_mem_exists_isOpen.mpr fun g hg ↦ ?_⟩
  · by_contra hg_notMem
    have hdiff_eq : ι '' Set.range d.basisVec \ {ι g} = ι '' Set.range d.basisVec := by
      ext z; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
      refine ⟨And.left, fun hz ↦ ⟨hz, ?_⟩⟩
      rintro rfl; rcases hz with ⟨x, hx_range, hix⟩
      exact hg_notMem ((UniformSpace.Completion.coe_injective (α := G) hix) ▸ hx_range)
    have hcl : ι g ∈ closure (ι '' Set.range d.basisVec \ {ι g}) := by
      rw [hdiff_eq]
      exact image_closure_subset_closure_image (UniformSpace.Completion.continuous_coe G)
        ⟨g, hg_cl, rfl⟩
    exact d.not_mem_closure_completion_image_diff_singleton g hcl
  · have hnot_mem : ι g ∉ closure (ι '' Set.range d.basisVec \ {ι g}) :=
      d.not_mem_closure_completion_image_diff_singleton g
    obtain ⟨V, hVdisj, hVo, hVg⟩ :=
      _root_.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hnot_mem)
    let U : Set G := ι ⁻¹' V
    have hUo : IsOpen U := hVo.preimage (UniformSpace.Completion.continuous_coe G)
    refine ⟨U, hUo, ?_⟩
    ext x; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxV, hx_range⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hVg, hg⟩⟩
    by_contra hne
    have hix_mem : ι x ∈ ι '' Set.range d.basisVec \ {ι g} :=
      ⟨⟨x, hx_range, rfl⟩, fun hix ↦ hne (UniformSpace.Completion.coe_injective (α := G) hix)⟩
    exact hVdisj hxV (subset_closure hix_mem)

end Operations

end ShiftedBasisData

end ShiftedBasis

/-! ### 2. Main Theorem: Closed Discrete Basis in Countable Boolean Topological Groups -/

/-- Every countable normed Boolean group admits a closed discrete Boolean basis. -/
theorem exists_closed_discrete_isBooleanBasis_of_normed (G : Type*) [NormedAddCommGroup G]
    [Countable G] (hG : IsBooleanAddGroup G) :
    ∃ E : Set G, IsBooleanBasis E ∧ IsClosed E ∧ IsDiscrete E := by
  let instMod : Module (ZMod 2) G := booleanToZModTwoModule hG
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have instFree : @Module.Free (ZMod 2) G _ _ instMod :=
    @Module.Free.of_divisionRing (ZMod 2) G _ _ instMod
  by_cases hfin : Finite G
  · let b := @Module.Free.chooseBasis (ZMod 2) G _ _ instMod instFree
    refine ⟨Set.range b, @isBooleanBasis_range _ G _ instMod b, (Set.toFinite _).isClosed,
      (Set.toFinite _).isDiscrete⟩
  · have _ : Infinite G := not_finite_iff_infinite.mp hfin
    let b₀ := @Module.Free.chooseBasis (ZMod 2) G _ _ instMod instFree
    have _ : Countable (@Module.Free.ChooseBasisIndex (ZMod 2) G _ _ instMod instFree) :=
      b₀.injective.countable
    have _ : Infinite (@Module.Free.ChooseBasisIndex (ZMod 2) G _ _ instMod instFree) := by
      refine not_finite_iff_infinite.mp fun hfin_idx ↦ ?_
      have _ : Finite (@Module.Free.ChooseBasisIndex (ZMod 2) G _ _ instMod instFree →₀ ZMod 2) :=
        Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
      exact hfin (Finite.of_equiv _ b₀.repr.toEquiv.symm)
    obtain ⟨instDen⟩ :=
      nonempty_denumerable (@Module.Free.ChooseBasisIndex (ZMod 2) G _ _ instMod instFree)
    let b : @Module.Basis ℕ (ZMod 2) G _ _ instMod :=
      b₀.reindex (@Denumerable.eqv _ instDen)
    by_cases hcl : IsClosed (Set.range (@minNormBasis G _ instMod b))
    · exact ⟨Set.range (@minNormBasis G _ instMod b),
        @isBooleanBasis_range_minNormBasis G _ instMod b, hcl,
        @isDiscrete_range_minNormBasis G _ instMod b⟩
    · obtain ⟨d⟩ := @exists_shiftedBasisData G _ instMod _ b hcl
      exact ⟨Set.range (ShiftedBasisData.basisVec d),
        ShiftedBasisData.isBooleanBasis_range d,
        (ShiftedBasisData.isClosed_and_isDiscrete_range d).1,
        (ShiftedBasisData.isClosed_and_isDiscrete_range d).2⟩

/-- **Sipacheva's Main Theorem (`arXiv:2604.07948`, `base.tex` lines 99--101)**: every countable
$T_0$ (equivalently Hausdorff) Boolean topological additive group admits a closed discrete Boolean
basis. -/
theorem exists_closed_discrete_isBooleanBasis (G : Type*) [instGrp : AddGroup G]
    [τ : TopologicalSpace G] [instTopGrp : IsTopologicalAddGroup G] [T0Space G] [Countable G]
    (hG : IsBooleanAddGroup G) :
    ∃ E : Set G, @IsBooleanBasis G (booleanToAddCommGroup hG) E ∧
      @IsClosed G τ E ∧ @IsDiscrete G τ E := by
  let instAddComm : AddCommGroup G := booleanToAddCommGroup hG
  obtain ⟨nG, hnG_grp, hle, _, _⟩ :=
    @TopologicalAddGroup.exists_coarser_normedAddCommGroup_of_countable
      G instAddComm τ instTopGrp _ _
  have hnG_add : nG.toAddGroup = instGrp := by rw [hnG_grp]; rfl
  have hG_nG : @IsBooleanAddGroup G nG.toAddGroup := hnG_add.symm ▸ hG
  obtain ⟨E, hE_basis, hE_cl, hE_disc⟩ :=
    @exists_closed_discrete_isBooleanBasis_of_normed G nG ‹Countable G› hG_nG
  have hE_basis' : @IsBooleanBasis G instAddComm E := hnG_grp ▸ hE_basis
  exact ⟨E, hE_basis',
    @IsClosed.mono_topologicalSpace G τ nG.toUniformSpace.toTopologicalSpace hle E hE_cl,
    @IsDiscrete.mono_topologicalSpace G τ nG.toUniformSpace.toTopologicalSpace hle E hE_disc⟩

/-- **Sipacheva's Main Theorem (multiplicative form, `arXiv:2604.07948`,
`base.tex` lines 99--101)**: every countable $T_0$ Boolean topological group admits a closed
discrete multiplicative Boolean basis. -/
theorem exists_closed_discrete_isBooleanBasisMul (G : Type*) [instGrp : Group G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] [T0Space G] [Countable G]
    (hG : Group.IsBooleanGroup G) :
    ∃ E : Set G, @IsBooleanBasisMul G { instGrp with mul_comm := hG.mul_comm } E ∧
      @IsClosed G τ E ∧ @IsDiscrete G τ E := by
  let instComm : CommGroup G := { instGrp with mul_comm := hG.mul_comm }
  let instAddGrp : AddGroup (Additive G) := Additive.addGroup
  let instTopAdd : TopologicalSpace (Additive G) := τ
  have instTopAddGrp : @IsTopologicalAddGroup (Additive G) instTopAdd instAddGrp :=
    { continuous_add := @continuous_mul G τ _ _
      continuous_neg := @continuous_inv G τ _ _ }
  have instT0Add : @T0Space (Additive G) instTopAdd := ‹T0Space G›
  have instCntAdd : Countable (Additive G) := ‹Countable G›
  have hG_add : @IsBooleanAddGroup (Additive G) instAddGrp :=
    (@isBooleanAddGroup_iff (Additive G) instAddGrp).mpr fun x ↦ hG (Additive.toMul x)
  obtain ⟨E', hE'_basis, hE'_cl, hE'_disc⟩ :=
    @exists_closed_discrete_isBooleanBasis (Additive G) instAddGrp instTopAdd instTopAddGrp
      instT0Add instCntAdd hG_add
  refine ⟨Additive.toMul '' E', ?_, ?_, ?_⟩
  · rw [@isBooleanBasisMul_iff G instComm]
    have himg : Additive.ofMul '' (Additive.toMul '' E') = E' := by
      ext x; simp
    have hcomm_eq : @booleanToAddCommGroup (Additive G) instAddGrp hG_add =
        @Additive.addCommGroup G instComm := rfl
    rw [himg, ← hcomm_eq]
    exact hE'_basis
  · have himg : (Additive.toMul '' E' : Set G) = E' := Set.image_id' _
    rw [himg]; exact hE'_cl
  · have himg : (Additive.toMul '' E' : Set G) = E' := Set.image_id' _
    rw [himg]; exact hE'_disc

end Papers.arxiv_2604_07948
