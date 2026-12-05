module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.MaximalAzuma
public import Papers.arxiv_2604_13588.Scaling

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bit-Separation Relay Policy and Coupled Wave-Front Martingale Infrastructure

This module formalizes the local-information forward-the-last-received buffer and pipelined
bit-separation relay policy (Section IV-A, `\label{subsec: scheme}`), the physical `k`-hop
wave-front process and deterministic buffer wave-interval invariant, and the coupled unbounded
wave-front Markov chain and compensated martingale concentration bridge shared by the homogeneous
(Section IV-A, Appendix A) and heterogeneous (Appendix C) local-information achievability proofs.

## Main declarations

- `Papers.«arxiv-2604.13588».lastSomeFin`, `Papers.«arxiv-2604.13588».lastSomeUpTo`,
  `Papers.«arxiv-2604.13588».bitSepPolicy`: forward-the-last-received relay buffer extraction and
  pipelined bit-separation `LocalRelayPolicy`.
- `Papers.«arxiv-2604.13588».physWaveFront`,
  `Papers.«arxiv-2604.13588».gsiDecode_bitSepPolicy_eq_of_physWaveFront`: physical `k`-hop
  wave-front process and deterministic buffer wave-interval invariant implying zero-error block
  decoding.
- `Papers.«arxiv-2604.13588».CoupledLinkSpace`, `Papers.«arxiv-2604.13588».coupledLinkMeasure`,
  `Papers.«arxiv-2604.13588».coupledWaveFront`, `Papers.«arxiv-2604.13588».repairedEventA`,
  `Papers.«arxiv-2604.13588».literalEventA`,
  `Papers.«arxiv-2604.13588».localErrorProb_bitSepPolicy_le_compl_repairedEventA`: coupled
  unbounded wave-front Markov chain, repaired and literal non-collision events, and block error
  upper bound.
- `Papers.«arxiv-2604.13588».coupledFiltration`, `Papers.«arxiv-2604.13588».coupledShiftFiltration`,
  `Papers.«arxiv-2604.13588».waveFrontStepProb`, `Papers.«arxiv-2604.13588».waveFrontMartingale`,
  `Papers.«arxiv-2604.13588».waveFrontMartingale_succ_of_lt`,
  `Papers.«arxiv-2604.13588».martingale_waveFrontMartingale`,
  `Papers.«arxiv-2604.13588».waveFrontMartingale_eq_of_const_drift`,
  `Papers.«arxiv-2604.13588».integral_coupledWaveFront_of_const_drift`,
  `Papers.«arxiv-2604.13588».waveFrontMartingale_max_abs_ge_le`: time-slice filtrations,
  compensated wave-front martingale, expectation identity, and maximal Azuma–Hoeffding bound.

## Source correspondence

Corresponds to the bit-separation scheme construction and wave-front Markov formulation in
`arXiv_v1/sec_achievability.tex` (`\label{subsec: scheme}`),
`arXiv_v1/app_omitted_proofs.tex` (`\label{app:omitted_proofs}`),
and `arXiv_v1/app_achieve_het_wo_GSI.tex`
(`\label{app:het_achieve_woGSI}`) in `arXiv:2604.13588v1`.

## Formalization notes

In `arXiv:2604.13588v1` eq. `\eqref{eq:success_suff_cond_1}`, the non-collision index range is
written `j l_sep^{(k)} < n < τ_j` (`literalEventA`) instead of `(j + 1) l_sep^{(k)} < n < τ_j`
(`repairedEventA`, starting once bit `j + 1` enters the network). Deterministic zero-error decoding
holds under `repairedEventA` (`localErrorProb_bitSepPolicy_le_compl_repairedEventA`), whereas the
literal range is refuted in `HomogeneousLocal.lean`.
-/

public section

namespace Papers.arxiv_2604_13588

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Forward-the-Last-Received Buffer and Bit-Separation Policy -/

/-- Returns the last non-erased (`some b`) symbol in a length-`n` BEC output history, or `none` if
all `n` outputs are erasures. -/
def lastSomeFin : {n : ℕ} → (Fin n → BECOutput) → Option Bool
  | 0, _ => none
  | n + 1, rx =>
      match rx ⟨n, Nat.lt_succ_self n⟩ with
      | some b => some b
      | none => lastSomeFin (fun u : Fin n ↦ rx ⟨u.1, Nat.lt_succ_of_lt u.2⟩)

@[simp]
theorem lastSomeFin_zero (rx : Fin 0 → BECOutput) : lastSomeFin rx = none := by rfl

theorem lastSomeFin_succ {n : ℕ} (rx : Fin (n + 1) → BECOutput) :
    lastSomeFin rx =
      match rx ⟨n, Nat.lt_succ_self n⟩ with
      | some b => some b
      | none => lastSomeFin (fun u : Fin n ↦ rx ⟨u.1, Nat.lt_succ_of_lt u.2⟩) := by rfl

/-- Returns the last non-erased symbol among the first `n` channel uses (`0 .. n - 1`) of a
horizon-`t` BEC output trace `rx`. -/
def lastSomeUpTo {t : ℕ} (rx : Fin t → BECOutput) (n : ℕ) (hn : n ≤ t) : Option Bool :=
  lastSomeFin (fun u : Fin n ↦ rx ⟨u.1, Nat.lt_of_lt_of_le u.2 hn⟩)

@[simp]
theorem lastSomeUpTo_zero {t : ℕ} (rx : Fin t → BECOutput) (hn : 0 ≤ t) :
    lastSomeUpTo rx 0 hn = none := by rfl

theorem lastSomeUpTo_succ {t : ℕ} (rx : Fin t → BECOutput) (n : ℕ) (hn : n + 1 ≤ t) :
    lastSomeUpTo rx (n + 1) hn =
      match rx ⟨n, hn⟩ with
      | some b => some b
      | none => lastSomeUpTo rx n (Nat.le_of_succ_le hn) := by rfl

theorem lastSomeUpTo_congr {t : ℕ} {rx₁ rx₂ : Fin t → BECOutput} (hrx : rx₁ = rx₂)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h₁ : n₁ ≤ t) (h₂ : n₂ ≤ t) :
    lastSomeUpTo rx₁ n₁ h₁ = lastSomeUpTo rx₂ n₂ h₂ := by
  subst hrx; subst hn; rfl

/-- Pipelined bit-separation local relay policy (`\label{subsec: scheme}`): the source sends each
message bit `b_j` (`0 ≤ j < m - 1`) for `L` channel uses and maintains `b_{m-1}` from
`(m - 1) * L` onward, every intermediate relay forwards the last non-erased bit it received
(defaulting to `false`), and the destination reads the last non-erased bit up to time `τ j` for
each bit `j`. -/
def bitSepPolicy (m k t L : ℕ) (τ : Fin m → ℕ) : LocalRelayPolicy m k t where
  srcTx r msg :=
    if hm : 0 < m then
      let jIdx := min (r.1 / L) (m - 1)
      have hj : jIdx < m :=
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm Nat.zero_lt_one)
      bitOfMsg msg ⟨jIdx, hj⟩
    else false
  relayTx _ _ rx := (lastSomeFin rx).getD false
  decode rx :=
    msgOfBits fun j : Fin m ↦
      (lastSomeUpTo rx (min t (τ j)) (min_le_left t (τ j))).getD false

/-- Unfolding equation for `bitSepPolicy`. -/
theorem bitSepPolicy_def (m k t L : ℕ) (τ : Fin m → ℕ) :
    bitSepPolicy m k t L τ =
      { srcTx := fun r msg ↦
          if hm : 0 < m then
            bitOfMsg msg ⟨min (r.1 / L) (m - 1),
              Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm Nat.zero_lt_one)⟩
          else false
        relayTx := fun _ _ rx ↦ (lastSomeFin rx).getD false
        decode := fun rx ↦
          msgOfBits fun j : Fin m ↦
            (lastSomeUpTo rx (min t (τ j)) (min_le_left t (τ j))).getD false } := by rfl

@[simp]
theorem bitSepPolicy_srcTx (m k t L : ℕ) (τ : Fin m → ℕ) (r : Fin t) (msg : Fin (2 ^ m)) :
    (bitSepPolicy m k t L τ).srcTx r msg =
      if hm : 0 < m then
        bitOfMsg msg ⟨min (r.1 / L) (m - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm Nat.zero_lt_one)⟩
      else false := by rfl

@[simp]
theorem bitSepPolicy_relayTx (m k t L : ℕ) (τ : Fin m → ℕ) (i : Fin k) (n : Fin t)
    (rx : Fin n → BECOutput) :
    (bitSepPolicy m k t L τ).relayTx i n rx = (lastSomeFin rx).getD false := by rfl

@[simp]
theorem bitSepPolicy_decode (m k t L : ℕ) (τ : Fin m → ℕ) (rx : Fin t → BECOutput) :
    (bitSepPolicy m k t L τ).decode rx =
      msgOfBits fun j : Fin m ↦
        (lastSomeUpTo rx (min t (τ j)) (min_le_left t (τ j))).getD false := by rfl

private theorem bitSepPolicy_srcTx_of_window {m k t L : ℕ} (τ : Fin m → ℕ) (hL : 0 < L)
    (msg : Fin (2 ^ m)) (j : Fin m) (r : Fin t) (hlo : j.1 * L ≤ r.1)
    (hhi : j.1 + 1 < m → r.1 < (j.1 + 1) * L) :
    (bitSepPolicy m k t L τ).srcTx r msg = bitOfMsg msg j := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  simp only [bitSepPolicy_srcTx, hm, ↓reduceDIte]
  congr 1; apply Fin.ext; simp only
  by_cases hnext : j.1 + 1 < m
  · have hdiv : r.1 / L = j.1 :=
      Nat.div_eq_of_lt_le hlo (by simpa [Nat.succ_mul] using hhi hnext)
    rw [hdiv]; exact min_eq_left (by omega)
  · have hjeq : j.1 = m - 1 := by omega
    have hdiv_ge : m - 1 ≤ r.1 / L := hjeq ▸ (Nat.le_div_iff_mul_le hL).mpr hlo
    rw [min_eq_right hdiv_ge, hjeq]

/-! ### Physical `k`-Hop Wave-Front Process and Deterministic Buffer Invariant -/

/-- Physical wave-front `I^{\mathrm{phys}}_{j, n} ∈ {0, ..., k}` of bit `j` on `s` after `n`
channel uses, clamped at destination node `k`. -/
def physWaveFront (k t L : ℕ) (s : Fin k × Fin t → Bool) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if j * L ≤ n then
        if hn : n < t then
          let i := physWaveFront k t L s j n
          if hi : i < k then i + (if s (⟨i, hi⟩, ⟨n, hn⟩) then 1 else 0) else i
        else physWaveFront k t L s j n
      else 0

@[simp]
theorem physWaveFront_zero (k t L : ℕ) (s : Fin k × Fin t → Bool) (j : ℕ) :
    physWaveFront k t L s j 0 = 0 := by rfl

theorem physWaveFront_eq_zero_of_le (k t L : ℕ) (s : Fin k × Fin t → Bool) (j n : ℕ)
    (hn : n ≤ j * L) : physWaveFront k t L s j n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      have hnot : ¬ (j * L ≤ n) := by omega
      simp [physWaveFront, hnot]

theorem physWaveFront_le_succ (k t L : ℕ) (s : Fin k × Fin t → Bool) (j n : ℕ) :
    physWaveFront k t L s j n ≤ physWaveFront k t L s j (n + 1) := by
  by_cases hlo : j * L ≤ n
  · simp only [physWaveFront, hlo, ↓reduceIte]; split_ifs <;> omega
  · rw [physWaveFront_eq_zero_of_le k t L s j n (by omega)]; exact Nat.zero_le _

theorem physWaveFront_succ_le (k t L : ℕ) (s : Fin k × Fin t → Bool) (j n : ℕ) :
    physWaveFront k t L s j (n + 1) ≤ physWaveFront k t L s j n + 1 := by
  simp only [physWaveFront]; split_ifs <;> omega

theorem physWaveFront_mono (k t L : ℕ) (s : Fin k × Fin t → Bool) (j : ℕ) :
    Monotone (physWaveFront k t L s j) :=
  monotone_nat_of_le_succ (physWaveFront_le_succ k t L s j)

theorem physWaveFront_le_hop (k t L : ℕ) (s : Fin k × Fin t → Bool) (j n : ℕ) :
    physWaveFront k t L s j n ≤ k := by
  induction n with
  | zero => exact Nat.zero_le k
  | succ n ih => simp only [physWaveFront]; split_ifs with h1 h2 h3 <;> omega

private theorem localRx_lastSomeUpTo_eq_some_of_waveInterval {m k t L : ℕ} (τ : Fin m → ℕ)
    (hL : 0 < L) (msg : Fin (2 ^ m)) (s : Fin k × Fin t → Bool) (j : Fin m) :
    ∀ (n : ℕ) (hn : n ≤ t) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k),
      (if j.1 + 1 < m then physWaveFront k t L s (j.1 + 1) n else 0) < i →
      i ≤ physWaveFront k t L s j.1 n →
      lastSomeUpTo
        (localRx (bitSepPolicy m k t L τ) (msg, s) ⟨i - 1, by omega⟩)
        n hn = some (bitOfMsg msg j) := by
  intro n
  induction n with
  | zero =>
      intro _ i hi1 _ _ hi_hi; rw [physWaveFront_zero] at hi_hi; omega
  | succ n ih =>
      intro hn i hi1 hik hback hfront
      by_cases hjl : j.1 * L ≤ n
      · have hnt : n < t := hn
        have hi_sub : i - 1 < k := by omega
        rw [lastSomeUpTo_succ, localRx_def]
        by_cases hs : s (⟨i - 1, hi_sub⟩, ⟨n, hnt⟩) = true
        · simp only [hs, ↓reduceIte]
          congr 1
          by_cases hi_eq1 : i = 1
          · subst hi_eq1
            have hk : 0 < k := hik
            have hs0 : s (⟨0, hk⟩, ⟨n, hnt⟩) = true := hs
            rw [show (⟨1 - 1, hi_sub⟩ : Fin k) = ⟨0, hk⟩ from rfl, localTx_zero]
            refine bitSepPolicy_srcTx_of_window τ hL msg j ⟨n, hnt⟩ hjl ?_
            intro hnext
            by_contra hge
            change ¬ n < (j.1 + 1) * L at hge
            have hge' : (j.1 + 1) * L ≤ n := by omega
            have hstep : 1 ≤ physWaveFront k t L s (j.1 + 1) (n + 1) := by
              simp only [physWaveFront, hge', ↓reduceIte, hnt, ↓reduceDIte]
              by_cases hlt_k : physWaveFront k t L s (j.1 + 1) n < k
              · simp only [hlt_k, ↓reduceDIte]
                by_cases hz : physWaveFront k t L s (j.1 + 1) n = 0
                · have hfin : (⟨physWaveFront k t L s (j.1 + 1) n, hlt_k⟩ : Fin k) = ⟨0, hk⟩ := by
                    ext; exact hz
                  rw [hfin]; simp [hz, hs0]
                · omega
              · simp only [hlt_k, ↓reduceDIte]
                exact le_trans hik (Nat.le_of_not_lt hlt_k)
            simp only [hnext, ↓reduceIte] at hback; omega
          · have hprev1 : 1 ≤ i - 1 := by omega
            have hprevk : i - 1 ≤ k := by omega
            have htx_succ :
                localTx (bitSepPolicy m k t L τ) (msg, s) ⟨i - 1, hi_sub⟩ ⟨n, hnt⟩ =
                  (lastSomeUpTo
                    (localRx (bitSepPolicy m k t L τ) (msg, s) ⟨(i - 1) - 1, by omega⟩)
                    n (Nat.le_of_succ_le hn)).getD false := by
              have hidx : (⟨i - 1, hi_sub⟩ : Fin k) = ⟨(i - 2) + 1, by omega⟩ := by
                ext; simp; omega
              rw [hidx, localTx_succ]; rfl
            rw [htx_succ]
            have hfront_prev : i - 1 ≤ physWaveFront k t L s j.1 n := by
              have := physWaveFront_succ_le k t L s j.1 n; omega
            have hback_prev :
                (if j.1 + 1 < m then physWaveFront k t L s (j.1 + 1) n else 0) < i - 1 := by
              split_ifs with hnext
              · simp only [hnext, ↓reduceIte] at hback
                by_contra hge
                have heq_n : physWaveFront k t L s (j.1 + 1) n = i - 1 := by
                  have := physWaveFront_le_succ k t L s (j.1 + 1) n; omega
                have hpos : 0 < physWaveFront k t L s (j.1 + 1) n := by omega
                have hge_jl : (j.1 + 1) * L ≤ n := by
                  by_contra hlt_jl
                  rw [physWaveFront_eq_zero_of_le k t L s (j.1 + 1) n (by omega)] at hpos; omega
                have hsucc_val : physWaveFront k t L s (j.1 + 1) (n + 1) = i := by
                  simp only [physWaveFront, hge_jl, ↓reduceIte, hnt, ↓reduceDIte, heq_n,
                    hi_sub, hs]
                  omega
                omega
              · omega
            rw [ih (Nat.le_of_succ_le hn) (i - 1) hprev1 hprevk hback_prev hfront_prev]; rfl
        · have hs_false : s (⟨i - 1, hi_sub⟩, ⟨n, hnt⟩) = false := Bool.eq_false_iff.mpr hs
          simp only [hs_false, Bool.false_eq_true, ↓reduceIte]
          have hback_prev :
              (if j.1 + 1 < m then physWaveFront k t L s (j.1 + 1) n else 0) < i := by
            split_ifs with hnext
            · simp only [hnext, ↓reduceIte] at hback
              exact lt_of_le_of_lt (physWaveFront_le_succ k t L s (j.1 + 1) n) hback
            · omega
          have hfront_prev : i ≤ physWaveFront k t L s j.1 n := by
            by_contra hgt
            have heq_n : physWaveFront k t L s j.1 n = i - 1 := by
              have := physWaveFront_succ_le k t L s j.1 n; omega
            have hsucc_eq : physWaveFront k t L s j.1 (n + 1) = i - 1 := by
              simp [physWaveFront, hjl, hnt, heq_n, hi_sub, hs_false]
            omega
          exact ih (Nat.le_of_succ_le hn) i hi1 hik hback_prev hfront_prev
      · have hzero : physWaveFront k t L s j.1 (n + 1) = 0 := by simp [physWaveFront, hjl]
        omega

/-- Deterministic sufficiency of physical wave-front separation at the decoding times `τ j`: if
for each bit `j`, `physWaveFront` has reached destination `k` at time `τ j` while bit `j + 1` (for
`j + 1 < m`) has not yet reached `k`, then `bitSepPolicy` decodes `msg` with zero error. -/
theorem gsiDecode_bitSepPolicy_eq_of_physWaveFront {m k t L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (τ : Fin m → ℕ) (hτ : ∀ j : Fin m, τ j ≤ t) (msg : Fin (2 ^ m))
    (s : Fin k × Fin t → Bool)
    (harr : ∀ j : Fin m,
      (j.1 + 1 < m → physWaveFront k t L s (j.1 + 1) (τ j) < k) ∧
        k ≤ physWaveFront k t L s j.1 (τ j)) :
    gsiDecode (bitSepPolicy m k t L τ).toGSIRelayPolicy hk (msg, s) = msg := by
  rw [gsiDecode_toGSIRelayPolicy, bitSepPolicy_decode]
  have hbits :
      (fun j : Fin m ↦
        (lastSomeUpTo
          (fun n ↦ localRx (bitSepPolicy m k t L τ) (msg, s)
            ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n)
          (min t (τ j)) (min_le_left t (τ j))).getD false) = bitOfMsg msg := by
    ext j
    have hback : (if j.1 + 1 < m then physWaveFront k t L s (j.1 + 1) (τ j) else 0) < k := by
      split_ifs with hnext <;> [exact (harr j).1 hnext; exact hk]
    have hbuf := localRx_lastSomeUpTo_eq_some_of_waveInterval τ hL msg s j (τ j) (hτ j)
      k hk le_rfl hback (harr j).2
    have heq := lastSomeUpTo_congr (rx₁ := fun n ↦ localRx (bitSepPolicy m k t L τ) (msg, s)
        ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n) rfl (min_eq_right (hτ j))
        (min_le_left t (τ j)) (hτ j)
    rw [heq, hbuf]; rfl
  rw [hbits, msgOfBits_bitOfMsg]

/-! ### Coupled Unbounded Wave-Front Process and Martingale Concentration -/

/-- Coupled sample space `(Fin k × Fin t → Bool) × (Fin t → Bool)` pairing physical `k`-hop link
states `ω.1` with virtual post-destination (`i ≥ k`) Bernoulli indicators `ω.2`. -/
abbrev CoupledLinkSpace (k t : ℕ) :=
  (Fin k × Fin t → Bool) × (Fin t → Bool)

/-- Product probability measure on `CoupledLinkSpace k t` with physical link law
`linkStateMeasure k t ε` and i.i.d. Bernoulli(`pVirt`) virtual steps. -/
noncomputable def coupledLinkMeasure (k t : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) :
    Measure (CoupledLinkSpace k t) :=
  (linkStateMeasure k t ε).prod
    (Measure.pi fun _ : Fin t ↦
      ProbabilityTheory.bernoulliMeasure true false (clampUnitProb pVirt))

/-- Unfolding equation for `coupledLinkMeasure`. -/
theorem coupledLinkMeasure_def (k t : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) :
    coupledLinkMeasure k t ε pVirt =
      (linkStateMeasure k t ε).prod
        (Measure.pi fun _ : Fin t ↦
          ProbabilityTheory.bernoulliMeasure true false (clampUnitProb pVirt)) := by rfl

instance isProbabilityMeasure_coupledLinkMeasure (k t : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) :
    IsProbabilityMeasure (coupledLinkMeasure k t ε pVirt) := by
  rw [coupledLinkMeasure_def]; infer_instance

/-- First-marginal identity relating `coupledLinkMeasure` cylinder events to `linkStateMeasure`. -/
theorem coupledLinkMeasure_fst_event (k t : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ)
    (E : Set (Fin k × Fin t → Bool)) :
    (coupledLinkMeasure k t ε pVirt).real {ω | ω.1 ∈ E} =
      (linkStateMeasure k t ε).real E := by
  have hset : {ω : CoupledLinkSpace k t | ω.1 ∈ E} = E ×ˢ Set.univ := by ext ω; simp
  rw [coupledLinkMeasure_def, hset, measureReal_prod_prod]
  have hu : (Measure.pi fun _ : Fin t ↦
      ProbabilityTheory.bernoulliMeasure true false (clampUnitProb pVirt)).real Set.univ = 1 := by
    simp [measureReal_def]
  rw [hu, mul_one]

/-- Singleton probability formula for `coupledLinkMeasure` as a product over physical and virtual
coordinates. -/
theorem coupledLinkMeasure_singleton (k t : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ)
    (ω : CoupledLinkSpace k t) :
    (coupledLinkMeasure k t ε pVirt).real {ω} =
      (∏ p : Fin k × Fin t,
        (ProbabilityTheory.bernoulliMeasure true false
          (clampUnitProb (1 - ε p.1.1))).real {ω.1 p}) *
      (∏ r : Fin t,
        (ProbabilityTheory.bernoulliMeasure true false
          (clampUnitProb pVirt)).real {ω.2 r}) := by
  have hprod_set : ({ω} : Set (CoupledLinkSpace k t)) = {ω.1} ×ˢ {ω.2} := by
    ext z; simp [Prod.ext_iff]
  have hpi1 : ({ω.1} : Set (Fin k × Fin t → Bool)) = Set.pi Set.univ fun p ↦ {ω.1 p} := by
    ext x; simp [funext_iff]
  have hpi2 : ({ω.2} : Set (Fin t → Bool)) = Set.pi Set.univ fun r ↦ {ω.2 r} := by
    ext y; simp [funext_iff]
  rw [coupledLinkMeasure_def, hprod_set, measureReal_prod_prod]
  congr 1
  · rw [linkStateMeasure_def, measureReal_def, hpi1, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  · rw [measureReal_def, hpi2, Measure.pi_pi, ENNReal.toReal_prod]; rfl

/-- Unbounded coupled wave-front Markov process `I_{j, n} ∈ ℕ` stepping on `ω.1 (i, n)` for
`i < k` and on the virtual indicator `ω.2 n` for `i ≥ k`. -/
def coupledWaveFront (k t L : ℕ) (ω : CoupledLinkSpace k t) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if j * L ≤ n then
        if hn : n < t then
          let i := coupledWaveFront k t L ω j n
          let b := if hi : i < k then ω.1 (⟨i, hi⟩, ⟨n, hn⟩) else ω.2 ⟨n, hn⟩
          i + (if b then 1 else 0)
        else coupledWaveFront k t L ω j n
      else 0

@[simp]
theorem coupledWaveFront_zero (k t L : ℕ) (ω : CoupledLinkSpace k t) (j : ℕ) :
    coupledWaveFront k t L ω j 0 = 0 := by rfl

theorem coupledWaveFront_eq_zero_of_le (k t L : ℕ) (ω : CoupledLinkSpace k t) (j n : ℕ)
    (hn : n ≤ j * L) : coupledWaveFront k t L ω j n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      have hnot : ¬ (j * L ≤ n) := by omega
      simp [coupledWaveFront, hnot]

/-- One-step transition formula for `coupledWaveFront` once bit `j` has entered the network
(`j * L ≤ n < t`). -/
theorem coupledWaveFront_succ_of_ge (k t L : ℕ) (ω : CoupledLinkSpace k t) (j n : ℕ)
    (hjl : j * L ≤ n) (hn : n < t) :
    coupledWaveFront k t L ω j (n + 1) =
      coupledWaveFront k t L ω j n +
        (if (if hi : coupledWaveFront k t L ω j n < k then ω.1 (⟨_, hi⟩, ⟨n, hn⟩)
             else ω.2 ⟨n, hn⟩) then 1 else 0) := by
  simp [coupledWaveFront, hjl, hn]

theorem coupledWaveFront_le_succ (k t L : ℕ) (ω : CoupledLinkSpace k t) (j n : ℕ) :
    coupledWaveFront k t L ω j n ≤ coupledWaveFront k t L ω j (n + 1) := by
  by_cases hlo : j * L ≤ n
  · simp only [coupledWaveFront, hlo, ↓reduceIte]; split_ifs <;> omega
  · rw [coupledWaveFront_eq_zero_of_le k t L ω j n (by omega)]; exact Nat.zero_le _

theorem coupledWaveFront_succ_le (k t L : ℕ) (ω : CoupledLinkSpace k t) (j n : ℕ) :
    coupledWaveFront k t L ω j (n + 1) ≤ coupledWaveFront k t L ω j n + 1 := by
  simp only [coupledWaveFront]; split_ifs <;> omega

theorem coupledWaveFront_mono (k t L : ℕ) (ω : CoupledLinkSpace k t) (j : ℕ) :
    Monotone (coupledWaveFront k t L ω j) :=
  monotone_nat_of_le_succ (coupledWaveFront_le_succ k t L ω j)

/-- Exact clamping identity `min k (coupledWaveFront ...) = physWaveFront ...` on `ω.1`. -/
theorem min_coupledWaveFront_eq_physWaveFront (k t L : ℕ) (ω : CoupledLinkSpace k t)
    (j n : ℕ) :
    min k (coupledWaveFront k t L ω j n) = physWaveFront k t L ω.1 j n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [coupledWaveFront, physWaveFront]
      by_cases hjl : j * L ≤ n
      · simp only [hjl, ↓reduceIte]
        by_cases hnt : n < t
        · simp only [hnt, ↓reduceDIte]
          by_cases hik : coupledWaveFront k t L ω j n < k
          · have hphys : physWaveFront k t L ω.1 j n = coupledWaveFront k t L ω j n := by
              rw [← ih, min_eq_right (Nat.le_of_lt hik)]
            simp only [hik, ↓reduceDIte, hphys]
            cases ω.1 (⟨coupledWaveFront k t L ω j n, hik⟩, ⟨n, hnt⟩) <;> simp <;> omega
          · have hphys : physWaveFront k t L ω.1 j n = k := by
              rw [← ih, min_eq_left (by omega)]
            simp only [hik, ↓reduceDIte, hphys, lt_irrefl k]
            cases ω.2 ⟨n, hnt⟩ <;> simp <;> omega
        · simp [hnt, ih]
      · simp [hjl]

/-- Repaired non-collision and timely-arrival event `\mcal{A}_j` for bit `j`, enforcing
`I_{j+1, n} < I_{j, n}` across `(j + 1) * L < n < τ j` (after bit `j + 1` enters the network) and
`I_{j+1, τ j} < k ≤ I_{j, τ j}` (omitting `j + 1` conditions when `j = m - 1`). -/
def repairedEventA (m k t L : ℕ) (τ : Fin m → ℕ) (j : Fin m) : Set (CoupledLinkSpace k t) :=
  {ω | (∀ (_ : j.1 + 1 < m),
          (∀ n, (j.1 + 1) * L < n → n < τ j →
            coupledWaveFront k t L ω (j.1 + 1) n < coupledWaveFront k t L ω j.1 n) ∧
          coupledWaveFront k t L ω (j.1 + 1) (τ j) < k) ∧
        k ≤ coupledWaveFront k t L ω j.1 (τ j)}

/-- Unfolding equation for `repairedEventA`. -/
theorem repairedEventA_def (m k t L : ℕ) (τ : Fin m → ℕ) (j : Fin m) :
    repairedEventA m k t L τ j =
      {ω | (∀ (_ : j.1 + 1 < m),
              (∀ n, (j.1 + 1) * L < n → n < τ j →
                coupledWaveFront k t L ω (j.1 + 1) n < coupledWaveFront k t L ω j.1 n) ∧
              coupledWaveFront k t L ω (j.1 + 1) (τ j) < k) ∧
            k ≤ coupledWaveFront k t L ω j.1 (τ j)} := by rfl

@[simp]
theorem mem_repairedEventA_iff {m k t L : ℕ} {τ : Fin m → ℕ} {j : Fin m}
    {ω : CoupledLinkSpace k t} :
    ω ∈ repairedEventA m k t L τ j ↔
      (∀ (_ : j.1 + 1 < m),
        (∀ n, (j.1 + 1) * L < n → n < τ j →
          coupledWaveFront k t L ω (j.1 + 1) n < coupledWaveFront k t L ω j.1 n) ∧
        coupledWaveFront k t L ω (j.1 + 1) (τ j) < k) ∧
      k ≤ coupledWaveFront k t L ω j.1 (τ j) := by rfl

/-- Literal non-collision event from `arXiv:2604.13588v1` eq. `\eqref{eq:success_suff_cond_1}` with
time range `j * L < n < τ j`. -/
def literalEventA (m k t L : ℕ) (τ : Fin m → ℕ) (j : Fin m) : Set (CoupledLinkSpace k t) :=
  {ω | (∀ (_ : j.1 + 1 < m),
          (∀ n, j.1 * L < n → n < τ j →
            coupledWaveFront k t L ω (j.1 + 1) n < coupledWaveFront k t L ω j.1 n) ∧
          coupledWaveFront k t L ω (j.1 + 1) (τ j) < k) ∧
        k ≤ coupledWaveFront k t L ω j.1 (τ j)}

/-- Unfolding equation for `literalEventA`. -/
theorem literalEventA_def (m k t L : ℕ) (τ : Fin m → ℕ) (j : Fin m) :
    literalEventA m k t L τ j =
      {ω | (∀ (_ : j.1 + 1 < m),
              (∀ n, j.1 * L < n → n < τ j →
                coupledWaveFront k t L ω (j.1 + 1) n < coupledWaveFront k t L ω j.1 n) ∧
              coupledWaveFront k t L ω (j.1 + 1) (τ j) < k) ∧
            k ≤ coupledWaveFront k t L ω j.1 (τ j)} := by rfl

@[simp]
theorem mem_literalEventA_iff {m k t L : ℕ} {τ : Fin m → ℕ} {j : Fin m}
    {ω : CoupledLinkSpace k t} :
    ω ∈ literalEventA m k t L τ j ↔
      (∀ (_ : j.1 + 1 < m),
        (∀ n, j.1 * L < n → n < τ j →
          coupledWaveFront k t L ω (j.1 + 1) n < coupledWaveFront k t L ω j.1 n) ∧
        coupledWaveFront k t L ω (j.1 + 1) (τ j) < k) ∧
      k ≤ coupledWaveFront k t L ω j.1 (τ j) := by rfl

/-- Upper bound on `localErrorProb` of `bitSepPolicy` by `1 - P(⋂ j, repairedEventA j)`. -/
theorem localErrorProb_bitSepPolicy_le_compl_repairedEventA {m k t L : ℕ} (hk : 0 < k)
    (hL : 0 < L) (τ : Fin m → ℕ) (hτ : ∀ j : Fin m, τ j ≤ t) (ε : ℕ → ℝ) (pVirt : ℝ) :
    localErrorProb m k t hk ε (bitSepPolicy m k t L τ) ≤
      1 - (coupledLinkMeasure k t ε pVirt).real
        (⋂ j : Fin m, repairedEventA m k t L τ j) := by
  let P := coupledLinkMeasure k t ε pVirt
  let A := ⋂ j : Fin m, repairedEventA m k t L τ j
  have hprob_compl : P.real Aᶜ = 1 - P.real A := by
    have hu : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [measureReal_compl (MeasurableSet.of_discrete), hu]
  rw [← hprob_compl, localErrorProb_def, gsiErrorProb_eq_avg]
  have hmsg : ∀ msg : Fin (2 ^ m),
      (linkStateMeasure k t ε).real
        {s | gsiDecode (bitSepPolicy m k t L τ).toGSIRelayPolicy hk (msg, s) ≠ msg} ≤
      P.real Aᶜ := fun msg ↦ by
    rw [← coupledLinkMeasure_fst_event k t ε pVirt]
    refine measureReal_mono fun ω hω hA ↦ hω ?_
    refine gsiDecode_bitSepPolicy_eq_of_physWaveFront hk hL τ hτ msg ω.1 fun j ↦ ?_
    have hj : ω ∈ repairedEventA m k t L τ j := Set.mem_iInter.mp hA j
    refine ⟨fun hnext ↦ ?_, ?_⟩
    · have hlt := (hj.1 hnext).2
      rwa [← min_coupledWaveFront_eq_physWaveFront, min_eq_right (Nat.le_of_lt hlt)]
    · rw [← min_coupledWaveFront_eq_physWaveFront, min_eq_left hj.2]
  calc (2 ^ m : ℝ)⁻¹ *
        ∑ msg : Fin (2 ^ m),
          (linkStateMeasure k t ε).real
            {s | gsiDecode (bitSepPolicy m k t L τ).toGSIRelayPolicy hk (msg, s) ≠ msg}
      ≤ (2 ^ m : ℝ)⁻¹ * ∑ _msg : Fin (2 ^ m), P.real Aᶜ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun msg _ ↦ hmsg msg) (by positivity)
    _ = P.real Aᶜ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos]

/-! ### Discrete Time-Slice Filtration and General Wave-Front Martingale -/

private def truncCoupled (k t u : ℕ) (ω : CoupledLinkSpace k t) : CoupledLinkSpace k t :=
  (fun p ↦ if p.2.1 < u then ω.1 p else false,
   fun r ↦ if r.1 < u then ω.2 r else false)

private theorem truncCoupled_idem_le (k t : ℕ) {u v : ℕ} (huv : u ≤ v)
    (ω : CoupledLinkSpace k t) :
    truncCoupled k t u (truncCoupled k t v ω) = truncCoupled k t u ω := by
  ext p
  · simp only [truncCoupled]; split_ifs with h1 h2 <;> [rfl; omega; rfl]
  · simp only [truncCoupled]; split_ifs with h1 h2 <;> [rfl; omega; rfl]

private theorem coupledWaveFront_truncCoupled (k t L : ℕ) (ω : CoupledLinkSpace k t)
    (j : ℕ) {n u : ℕ} (hnu : n ≤ u) :
    coupledWaveFront k t L (truncCoupled k t u ω) j n = coupledWaveFront k t L ω j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt_u : n < u := hnu
      have hih := ih (Nat.le_of_succ_le hnu)
      by_cases hjl : j * L ≤ n
      · by_cases hnt : n < t
        · rw [coupledWaveFront_succ_of_ge _ _ _ _ _ _ hjl hnt,
            coupledWaveFront_succ_of_ge _ _ _ _ _ _ hjl hnt]
          simp only [hih]
          by_cases hik : coupledWaveFront k t L ω j n < k <;> simp [hik, truncCoupled, hlt_u]
        · simp [coupledWaveFront, hjl, hnt, hih]
      · simp [coupledWaveFront, hjl]

/-- Time-slice filtration on `CoupledLinkSpace k t` generated by channel states at times `< u`. -/
def coupledFiltration (k t : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (CoupledLinkSpace k t)) where
  seq u := MeasurableSpace.comap (truncCoupled k t u) inferInstance
  mono' u v huv := by
    dsimp only
    have hcomp : truncCoupled k t u = truncCoupled k t u ∘ truncCoupled k t v :=
      funext fun ω ↦ (truncCoupled_idem_le k t huv ω).symm
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_discrete).comap_le
  le' u := (Measurable.of_discrete).comap_le

/-- Shifted time-slice filtration `m ↦ coupledFiltration k t (s + m)`. -/
def coupledShiftFiltration (k t s : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (CoupledLinkSpace k t)) where
  seq m := coupledFiltration k t (s + m)
  mono' m₁ m₂ hm := (coupledFiltration k t).mono (by omega)
  le' m := (coupledFiltration k t).le (s + m)

private theorem stronglyMeasurable_of_truncCoupled {k t u : ℕ} {f : CoupledLinkSpace k t → ℝ}
    (hf : ∀ ω, f (truncCoupled k t u ω) = f ω) :
    StronglyMeasurable[coupledFiltration k t u] f := by
  have heq : f = f ∘ truncCoupled k t u := funext fun ω ↦ (hf ω).symm
  rw [heq]
  exact (Measurable.of_discrete (f := f)).stronglyMeasurable.comp_measurable
    (comap_measurable (truncCoupled k t u))

/-- Success probability `1 - ε i` (for `i < k`) or `pVirt` (for `i ≥ k`) of step `i → i + 1` in
`coupledWaveFront`. -/
def waveFrontStepProb (ε : ℕ → ℝ) (k : ℕ) (pVirt : ℝ) (i : ℕ) : ℝ :=
  if i < k then 1 - ε i else pVirt

/-- Unfolding equation for `waveFrontStepProb`. -/
theorem waveFrontStepProb_def (ε : ℕ → ℝ) (k : ℕ) (pVirt : ℝ) (i : ℕ) :
    waveFrontStepProb ε k pVirt i = if i < k then 1 - ε i else pVirt := by rfl

/-- Compensated wave-front martingale `Z_m` starting at time `j * L` for any hop valuation
`g : ℕ → ℝ`. -/
noncomputable def waveFrontMartingale (k t L j : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) (g : ℕ → ℝ) :
    ℕ → CoupledLinkSpace k t → ℝ
  | 0, ω => g (coupledWaveFront k t L ω j (j * L))
  | m + 1, ω =>
      let prev := waveFrontMartingale k t L j ε pVirt g m ω
      if j * L + m < t then
        let i := coupledWaveFront k t L ω j (j * L + m)
        let i' := coupledWaveFront k t L ω j (j * L + m + 1)
        prev + (g i' - g i) - waveFrontStepProb ε k pVirt i * (g (i + 1) - g i)
      else prev

@[simp]
theorem waveFrontMartingale_zero (k t L j : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) (g : ℕ → ℝ)
    (ω : CoupledLinkSpace k t) :
    waveFrontMartingale k t L j ε pVirt g 0 ω = g (coupledWaveFront k t L ω j (j * L)) := by rfl

/-- Step recurrence for `waveFrontMartingale` when `j * L + m < t`. -/
theorem waveFrontMartingale_succ_of_lt (k t L j : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) (g : ℕ → ℝ)
    {m : ℕ} (hlt : j * L + m < t) (ω : CoupledLinkSpace k t) :
    waveFrontMartingale k t L j ε pVirt g (m + 1) ω =
      waveFrontMartingale k t L j ε pVirt g m ω +
        (g (coupledWaveFront k t L ω j (j * L + m + 1)) -
          g (coupledWaveFront k t L ω j (j * L + m))) -
        waveFrontStepProb ε k pVirt (coupledWaveFront k t L ω j (j * L + m)) *
          (g (coupledWaveFront k t L ω j (j * L + m) + 1) -
            g (coupledWaveFront k t L ω j (j * L + m))) := by
  simp [waveFrontMartingale, hlt]

private theorem waveFrontMartingale_trunc (k t L j : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) (g : ℕ → ℝ) :
    ∀ (m u : ℕ), j * L + m ≤ u → ∀ ω : CoupledLinkSpace k t,
      waveFrontMartingale k t L j ε pVirt g m (truncCoupled k t u ω) =
        waveFrontMartingale k t L j ε pVirt g m ω := by
  intro m
  induction m with
  | zero =>
      intro u hu ω; simp only [waveFrontMartingale]
      rw [coupledWaveFront_truncCoupled k t L ω j (by omega)]
  | succ m ih =>
      intro u hu ω; simp only [waveFrontMartingale, ih u (by omega) ω]
      split_ifs with hlt
      · rw [coupledWaveFront_truncCoupled k t L ω j (by omega),
          coupledWaveFront_truncCoupled k t L ω j (by omega)]
      · rfl

private def setCoupledBit (k t : ℕ) (iOpt : Option (Fin k)) (n : Fin t) (b : Bool)
    (ω : CoupledLinkSpace k t) : CoupledLinkSpace k t :=
  match iOpt with
  | some i => (Function.update ω.1 (i, n) b, ω.2)
  | none => (ω.1, Function.update ω.2 n b)

private def getCoupledBit (k t : ℕ) (iOpt : Option (Fin k)) (n : Fin t)
    (ω : CoupledLinkSpace k t) : Bool :=
  match iOpt with
  | some i => ω.1 (i, n)
  | none => ω.2 n

private theorem truncCoupled_setCoupledBit (k t : ℕ) (iOpt : Option (Fin k)) (n : Fin t)
    (b : Bool) (ω : CoupledLinkSpace k t) :
    truncCoupled k t n.1 (setCoupledBit k t iOpt n b ω) = truncCoupled k t n.1 ω := by
  cases iOpt with
  | some i =>
      ext p
      · simp only [truncCoupled, setCoupledBit]
        split_ifs with hlt
        · have hne : p ≠ (i, n) := fun hp ↦ by subst hp; exact lt_irrefl _ hlt
          simp [Function.update_of_ne hne]
        · rfl
      · rfl
  | none =>
      ext p
      · rfl
      · simp only [truncCoupled, setCoupledBit]
        split_ifs with hlt
        · have hne : p ≠ n := fun hp ↦ by subst hp; exact lt_irrefl _ hlt
          simp [Function.update_of_ne hne]
        · rfl

private theorem setCoupledBit_getCoupledBit (k t : ℕ) (iOpt : Option (Fin k)) (n : Fin t)
    (ω : CoupledLinkSpace k t) :
    setCoupledBit k t iOpt n (getCoupledBit k t iOpt n ω) ω = ω := by
  cases iOpt <;> ext p <;> simp [setCoupledBit, getCoupledBit]

private theorem getCoupledBit_setCoupledBit (k t : ℕ) (iOpt : Option (Fin k)) (n : Fin t)
    (b : Bool) (ω : CoupledLinkSpace k t) :
    getCoupledBit k t iOpt n (setCoupledBit k t iOpt n b ω) = b := by
  cases iOpt <;> simp [setCoupledBit, getCoupledBit]

private theorem setCoupledBit_idem (k t : ℕ) (iOpt : Option (Fin k)) (n : Fin t)
    (b₁ b₂ : Bool) (ω : CoupledLinkSpace k t) :
    setCoupledBit k t iOpt n b₁ (setCoupledBit k t iOpt n b₂ ω) =
      setCoupledBit k t iOpt n b₁ ω := by
  cases iOpt <;> simp [setCoupledBit]

private theorem coupledLinkMeasure_singleton_setCoupledBit (k t : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ)
    (hε : ∀ i < k, 0 ≤ ε i ∧ ε i ≤ 1) (hp : 0 ≤ pVirt ∧ pVirt ≤ 1)
    (iOpt : Option (Fin k)) (n : Fin t) (ω : CoupledLinkSpace k t) :
    let q := match iOpt with | some i => 1 - ε i.1 | none => pVirt
    (1 - q) * (coupledLinkMeasure k t ε pVirt).real {setCoupledBit k t iOpt n true ω} =
      q * (coupledLinkMeasure k t ε pVirt).real {setCoupledBit k t iOpt n false ω} := by
  classical
  rw [coupledLinkMeasure_singleton, coupledLinkMeasure_singleton]
  cases iOpt with
  | some i =>
      dsimp only [setCoupledBit]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, n))]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, n))]
      have hrest : (∏ x ∈ Finset.univ.erase (i, n),
          (bernoulliMeasure true false (clampUnitProb (1 - ε x.1.1))).real
            {(Function.update ω.1 (i, n) true) x}) =
          ∏ x ∈ Finset.univ.erase (i, n),
            (bernoulliMeasure true false (clampUnitProb (1 - ε x.1.1))).real
              {(Function.update ω.1 (i, n) false) x} :=
        Finset.prod_congr rfl fun x hx ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      have hbt : (bernoulliMeasure true false (clampUnitProb (1 - ε i.1))).real
          {(Function.update ω.1 (i, n) true) (i, n)} = 1 - ε i.1 := by
        simp only [Function.update_self]
        rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
          (MeasurableSet.singleton true) (Set.mem_singleton true) (by simp)]
        exact clampUnitProb_coe_of_mem_Icc
          ⟨sub_nonneg.mpr (hε i.1 i.2).2, sub_le_self 1 (hε i.1 i.2).1⟩
      have hbf : (bernoulliMeasure true false (clampUnitProb (1 - ε i.1))).real
          {(Function.update ω.1 (i, n) false) (i, n)} = ε i.1 := by
        simp only [Function.update_self]
        rw [bernoulliMeasure_real_apply_of_notMem_of_mem _
          (MeasurableSet.singleton false) (by simp) (Set.mem_singleton false)]
        exact one_sub_clampUnitProb_of_mem_Icc (hε i.1 i.2)
      rw [hrest, hbt, hbf]; ring
  | none =>
      dsimp only [setCoupledBit]
      conv_lhs => arg 2; arg 2; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
      conv_rhs => arg 2; arg 2; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
      have hrest : (∏ x ∈ Finset.univ.erase n,
          (bernoulliMeasure true false (clampUnitProb pVirt)).real
            {(Function.update ω.2 n true) x}) =
          ∏ x ∈ Finset.univ.erase n,
            (bernoulliMeasure true false (clampUnitProb pVirt)).real
              {(Function.update ω.2 n false) x} :=
        Finset.prod_congr rfl fun x hx ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      have hbt : (bernoulliMeasure true false (clampUnitProb pVirt)).real
          {(Function.update ω.2 n true) n} = pVirt := by
        simp only [Function.update_self]
        rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
          (MeasurableSet.singleton true) (Set.mem_singleton true) (by simp)]
        exact clampUnitProb_coe_of_mem_Icc hp
      have hbf : (bernoulliMeasure true false (clampUnitProb pVirt)).real
          {(Function.update ω.2 n false) n} = 1 - pVirt := by
        simp only [Function.update_self]
        rw [bernoulliMeasure_real_apply_of_notMem_of_mem _
          (MeasurableSet.singleton false) (by simp) (Set.mem_singleton false),
          clampUnitProb_coe_of_mem_Icc hp]
      rw [hrest, hbt, hbf]; ring

/-- For valid probabilities `ε i ∈ [0, 1]` and `pVirt ∈ [0, 1]`, `waveFrontMartingale` is a
martingale with respect to `coupledShiftFiltration k t (j * L)`. -/
theorem martingale_waveFrontMartingale (k t L j : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ) (g : ℕ → ℝ)
    (hε : ∀ i < k, 0 ≤ ε i ∧ ε i ≤ 1) (hp : 0 ≤ pVirt ∧ pVirt ≤ 1) :
    Martingale (waveFrontMartingale k t L j ε pVirt g) (coupledShiftFiltration k t (j * L))
      (coupledLinkMeasure k t ε pVirt) := by
  classical
  let P := coupledLinkMeasure k t ε pVirt
  let Z := waveFrontMartingale k t L j ε pVirt g
  let ℱ := coupledShiftFiltration k t (j * L)
  refine martingale_of_condExp_sub_eq_zero_nat
    (fun m ↦ stronglyMeasurable_of_truncCoupled
      (waveFrontMartingale_trunc k t L j ε pVirt g m (j * L + m) le_rfl))
    (fun _ ↦ Integrable.of_finite) fun m ↦ ?_
  by_cases hlt : j * L + m < t
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le m) Integrable.of_finite
      (fun _ _ _ ↦ Integrable.integrableOn Integrable.of_finite)
      (fun s hs _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero]
    obtain ⟨B, _, rfl⟩ := hs
    let n : Fin t := ⟨j * L + m, hlt⟩
    let D : CoupledLinkSpace k t → ℝ := fun ω ↦ Z (m + 1) ω - Z m ω
    have hint_eq :
        ∫ ω in truncCoupled k t n.1 ⁻¹' B, D ω ∂P =
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ truncCoupled k t n.1 ω ∈ B),
            P.real {ω} * D ω := by
      rw [← integral_indicator (MeasurableSet.of_discrete),
        integral_fintype Integrable.of_finite, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : truncCoupled k t n.1 ω ∈ B <;> simp [hω, smul_eq_mul]
    change 0 = ∫ ω in truncCoupled k t n.1 ⁻¹' B, D ω ∂P
    rw [hint_eq]; symm
    let idxOf : CoupledLinkSpace k t → Option (Fin k) := fun ω ↦
      if hi : coupledWaveFront k t L ω j n.1 < k then some ⟨_, hi⟩ else none
    have hidx_inv : ∀ iOpt b ω, idxOf (setCoupledBit k t iOpt n b ω) = idxOf ω := fun iOpt b ω ↦ by
      have hc := coupledWaveFront_truncCoupled k t L (setCoupledBit k t iOpt n b ω) j
        (le_rfl : n.1 ≤ n.1)
      rw [truncCoupled_setCoupledBit, coupledWaveFront_truncCoupled k t L ω j le_rfl] at hc
      simp only [idxOf, hc]
    let Strue := Finset.univ.filter fun ω ↦
      truncCoupled k t n.1 ω ∈ B ∧ getCoupledBit k t (idxOf ω) n ω = true
    let Sfalse := Finset.univ.filter fun ω ↦
      truncCoupled k t n.1 ω ∈ B ∧ getCoupledBit k t (idxOf ω) n ω = false
    have hpart : Finset.univ.filter (fun ω ↦ truncCoupled k t n.1 ω ∈ B) = Strue ∪ Sfalse := by
      ext ω
      simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases getCoupledBit k t (idxOf ω) n ω <;> simp
    have hdisj : Disjoint Strue Sfalse := by
      rw [Finset.disjoint_filter]; intro ω _ h1 h2; rw [h1.2] at h2; exact Bool.noConfusion h2.2
    rw [hpart, Finset.sum_union hdisj]
    let φ : CoupledLinkSpace k t → CoupledLinkSpace k t :=
      fun ω ↦ setCoupledBit k t (idxOf ω) n true ω
    have hbij : Finset.sum Strue (fun ω ↦ P.real {ω} * D ω) =
        Finset.sum Sfalse (fun ω ↦ P.real {φ ω} * D (φ ω)) := by
      symm
      refine Finset.sum_bij (fun ω _ ↦ φ ω) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ω hω
        simp only [Sfalse, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        simp only [Strue, Finset.mem_filter, Finset.mem_univ, true_and, φ]
        rw [truncCoupled_setCoupledBit, hidx_inv, getCoupledBit_setCoupledBit]
        exact ⟨hω.1, rfl⟩
      · intro ω₁ hω₁ ω₂ hω₂ heq
        simp only [Sfalse, Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
        have hidx_eq : idxOf ω₁ = idxOf ω₂ := by
          have := congrArg idxOf heq; simpa [φ, hidx_inv] using this
        have hback := congrArg (setCoupledBit k t (idxOf ω₁) n false) heq
        dsimp only [φ] at hback
        rw [setCoupledBit_idem, hidx_eq, setCoupledBit_idem] at hback
        have hl1 : setCoupledBit k t (idxOf ω₂) n false ω₁ = ω₁ := by
          rw [← hidx_eq, ← hω₁.2, setCoupledBit_getCoupledBit]
        have hl2 : setCoupledBit k t (idxOf ω₂) n false ω₂ = ω₂ := by
          rw [← hω₂.2, setCoupledBit_getCoupledBit]
        rwa [hl1, hl2] at hback
      · intro ω hω
        simp only [Strue, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        refine ⟨setCoupledBit k t (idxOf ω) n false ω, ?_, ?_⟩
        · simp only [Sfalse, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [truncCoupled_setCoupledBit, hidx_inv, getCoupledBit_setCoupledBit]
          exact ⟨hω.1, rfl⟩
        · simp only [φ, hidx_inv, setCoupledBit_idem]
          rw [← hω.2, setCoupledBit_getCoupledBit]
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    simp only [Sfalse, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hω_eq : ω = setCoupledBit k t (idxOf ω) n false ω := by
      rw [← hω.2, setCoupledBit_getCoupledBit]
    have hD_step : ∀ b : Bool,
        D (setCoupledBit k t (idxOf ω) n b ω) =
          (if b then g (coupledWaveFront k t L ω j n.1 + 1) - g (coupledWaveFront k t L ω j n.1)
           else 0) -
          waveFrontStepProb ε k pVirt (coupledWaveFront k t L ω j n.1) *
            (g (coupledWaveFront k t L ω j n.1 + 1) - g (coupledWaveFront k t L ω j n.1)) := by
      intro b
      let ωb := setCoupledBit k t (idxOf ω) n b ω
      have hc_n : coupledWaveFront k t L ωb j n.1 = coupledWaveFront k t L ω j n.1 := by
        rw [← coupledWaveFront_truncCoupled k t L ωb j le_rfl, truncCoupled_setCoupledBit,
          coupledWaveFront_truncCoupled k t L ω j le_rfl]
      have hjl : j * L ≤ n.1 := Nat.le_add_right _ _
      have hc_succ : coupledWaveFront k t L ωb j (n.1 + 1) =
          coupledWaveFront k t L ω j n.1 + (if b then 1 else 0) := by
        simp only [coupledWaveFront, hjl, ↓reduceIte, n.2, ↓reduceDIte, hc_n]
        by_cases hik : coupledWaveFront k t L ω j n.1 < k
        · have hidx_some : idxOf ω = some ⟨coupledWaveFront k t L ω j n.1, hik⟩ := by
            simp [idxOf, hik]
          simp [hik, ωb, hidx_some, setCoupledBit]
        · have hidx_none : idxOf ω = none := by simp [idxOf, hik]
          simp [hik, ωb, hidx_none, setCoupledBit]
      dsimp only [D, Z]; simp only [waveFrontMartingale, hlt, ↓reduceIte]
      change (_ + (g (coupledWaveFront k t L ωb j (n.1 + 1)) -
          g (coupledWaveFront k t L ωb j n.1)) - _ - _) = _
      rw [hc_n, hc_succ]; cases b <;> [simp; (simp; ring)]
    have hprob := coupledLinkMeasure_singleton_setCoupledBit k t ε pVirt hε hp (idxOf ω) n ω
    have hq_eq : (match idxOf ω with | some i => 1 - ε i.1 | none => pVirt) =
        waveFrontStepProb ε k pVirt (coupledWaveFront k t L ω j n.1) := by
      dsimp only [idxOf, waveFrontStepProb]; split_ifs <;> rfl
    rw [hq_eq] at hprob
    conv_lhs => arg 2; rw [hω_eq]
    dsimp only [φ]; rw [hD_step true, hD_step false]; simp only [↓reduceIte, Bool.false_eq_true]
    set q := waveFrontStepProb ε k pVirt (coupledWaveFront k t L ω j n.1)
    set δg := g (coupledWaveFront k t L ω j n.1 + 1) - g (coupledWaveFront k t L ω j n.1)
    set pt := P.real {setCoupledBit k t (idxOf ω) n true ω}
    set pf := P.real {setCoupledBit k t (idxOf ω) n false ω}
    calc pt * (δg - q * δg) + pf * (0 - q * δg)
        = ((1 - q) * pt - q * pf) * δg := by ring
      _ = 0 := by rw [sub_eq_zero.mpr hprob, zero_mul]
  · have hzero : Z (m + 1) - Z m = 0 := by ext ω; simp [Z, waveFrontMartingale, hlt]
    rw [hzero, condExp_zero]

/-- Telescoping identity for `waveFrontMartingale` under constant expected drift `d`. -/
theorem waveFrontMartingale_eq_of_const_drift (k t L j : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ)
    (g : ℕ → ℝ) (d : ℝ)
    (hd : ∀ i, waveFrontStepProb ε k pVirt i * (g (i + 1) - g i) = d)
    {m : ℕ} (hm : j * L + m ≤ t) (ω : CoupledLinkSpace k t) :
    waveFrontMartingale k t L j ε pVirt g m ω =
      g (coupledWaveFront k t L ω j (j * L + m)) - (m : ℝ) * d := by
  induction m with
  | zero => simp [waveFrontMartingale]
  | succ m ih =>
      have hlt : j * L + m < t := by omega
      simp only [waveFrontMartingale, hlt, ↓reduceIte]
      rw [ih (by omega), hd, show j * L + (m + 1) = j * L + m + 1 by omega, Nat.cast_succ]; ring

/-- Expectation identity `E[g(I_{j, j * L + m})] = g(0) + m * d` under constant expected drift `d`.
-/
theorem integral_coupledWaveFront_of_const_drift (k t L j : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ)
    (g : ℕ → ℝ) (d : ℝ)
    (hε : ∀ i < k, 0 ≤ ε i ∧ ε i ≤ 1) (hp : 0 ≤ pVirt ∧ pVirt ≤ 1)
    (hd : ∀ i, waveFrontStepProb ε k pVirt i * (g (i + 1) - g i) = d)
    {m : ℕ} (hm : j * L + m ≤ t) :
    ∫ ω, g (coupledWaveFront k t L ω j (j * L + m)) ∂coupledLinkMeasure k t ε pVirt =
      g 0 + (m : ℝ) * d := by
  have hmg := martingale_waveFrontMartingale k t L j ε pVirt g hε hp
  have heq := hmg.setIntegral_eq (Nat.zero_le m) MeasurableSet.univ
  simp only [Measure.restrict_univ] at heq
  have h0 : ∫ ω, waveFrontMartingale k t L j ε pVirt g 0 ω ∂coupledLinkMeasure k t ε pVirt =
      g 0 := by simp [coupledWaveFront_eq_zero_of_le k t L _ j (j * L) le_rfl]
  have hm_eq : ∫ ω, waveFrontMartingale k t L j ε pVirt g m ω ∂coupledLinkMeasure k t ε pVirt =
      (∫ ω, g (coupledWaveFront k t L ω j (j * L + m)) ∂coupledLinkMeasure k t ε pVirt) -
        (m : ℝ) * d := by
    have hcongr : (fun ω ↦ waveFrontMartingale k t L j ε pVirt g m ω) =
        fun ω ↦ g (coupledWaveFront k t L ω j (j * L + m)) - (m : ℝ) * d :=
      funext (waveFrontMartingale_eq_of_const_drift k t L j ε pVirt g d hd hm)
    rw [hcongr, integral_sub Integrable.of_finite (integrable_const _)]; simp
  linarith

/-- Maximal Azuma–Hoeffding concentration bound for `waveFrontMartingale` under constant drift `d`
and uniform increment bound `M`. -/
theorem waveFrontMartingale_max_abs_ge_le (k t L j N : ℕ) (ε : ℕ → ℝ) (pVirt : ℝ)
    (g : ℕ → ℝ) {d M V r : ℝ}
    (hε : ∀ i < k, 0 ≤ ε i ∧ ε i ≤ 1) (hp : 0 ≤ pVirt ∧ pVirt ≤ 1) (hg0 : g 0 = 0)
    (hd : ∀ i, waveFrontStepProb ε k pVirt i * (g (i + 1) - g i) = d)
    (hM : ∀ i, |g (i + 1) - g i - d| ≤ M ∧ |-d| ≤ M)
    (hN : j * L + N ≤ t) (hV : (N : ℝ) * M ^ 2 ≤ V) (hr : 0 < r) :
    (coupledLinkMeasure k t ε pVirt).real
      {ω | ∃ m ≤ N, r ≤ |g (coupledWaveFront k t L ω j (j * L + m)) - (m : ℝ) * d|} ≤
      2 * Real.exp (-r ^ 2 / (2 * V)) := by
  have hmg := martingale_waveFrontMartingale k t L j ε pVirt g hε hp
  have hbound : ∀ m < N, ∀ᵐ ω ∂coupledLinkMeasure k t ε pVirt,
      waveFrontMartingale k t L j ε pVirt g (m + 1) ω -
        waveFrontMartingale k t L j ε pVirt g m ω ∈ Set.Icc (-M) M := fun m hm ↦
    ae_of_all _ fun ω ↦ by
      have hlt : j * L + m < t := by omega
      simp only [waveFrontMartingale, hlt, ↓reduceIte, hd]
      have hjl : j * L ≤ j * L + m := Nat.le_add_right _ _
      set i := coupledWaveFront k t L ω j (j * L + m)
      have hstep : coupledWaveFront k t L ω j (j * L + m + 1) = i ∨
          coupledWaveFront k t L ω j (j * L + m + 1) = i + 1 := by
        simp only [coupledWaveFront, hjl, ↓reduceIte, hlt, ↓reduceDIte]
        split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]
      rcases hstep with hi | hi1
      · rw [hi]; have habs := abs_le.mp (hM i).2; exact ⟨by linarith, by linarith⟩
      · rw [hi1]; have habs := abs_le.mp (hM i).1; exact ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).2
  have hazuma := hmg.measureReal_exists_le_abs_sub_ge_le_of_predictable_Icc_of_measurable N
    (a := fun _ _ ↦ -M) (b := fun _ _ ↦ M) (c := fun _ _ ↦ M) (V := V)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const) hbound (fun _ _ ↦ ae_of_all _ fun _ ↦ by linarith)
    (ae_of_all _ fun _ ↦ by simpa [Finset.sum_const, nsmul_eq_mul] using hV) hr
  refine (measureReal_mono ?_).trans hazuma
  rintro ω ⟨m, hmN, hrm⟩
  refine ⟨m, hmN, ?_⟩
  have hZm := waveFrontMartingale_eq_of_const_drift k t L j ε pVirt g d hd (m := m) (by omega) ω
  have hZ0 : waveFrontMartingale k t L j ε pVirt g 0 ω = 0 := by
    rw [waveFrontMartingale_zero, coupledWaveFront_eq_zero_of_le k t L ω j (j * L) le_rfl, hg0]
  rwa [hZm, hZ0, sub_zero]
end Papers.arxiv_2604_13588
