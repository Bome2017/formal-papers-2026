module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import CslibFrontier.Computability.WordRAM.Function
public import Papers.arxiv_2602_06514.R2WordRAMDecide
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Papers.arxiv_2602_06514.ShortILPs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Word-RAM Solver and Complexity Bounds for `R2 || C_max` (Corollary 1)

This module completes Stage 5 (binary search over `C ∈ [0, min(∑ p₁, ∑ p₂)]`) and proves the
headline complexity theorems for Corollary 1 (`main.tex:510-512`) unconditionally under standard
Lean axioms in the `Cslib.WordRAM` model (`Cslib.WordRAM.UniformComputableInTimeLogWord .standard`):

* `r2MakespanCode` / `r2Makespan_exec`: fixed 36-register Word-RAM program computing
  `optMakespanR2 inst.p₁ inst.p₂` in `≤ 600 * ((n + 1) + (P + 1)^4 * (⌊log₂(n P + 2)⌋ + 1))`
  instructions whenever `logWidth 8 (sizeR2 inst) ≤ w`.
* `corollary_r2_makespan_time`: exact `O(n + p_max^4 log(n p_max))` transdichotomous Word-RAM
  certificate (`UniformComputableInTimeLogWord .standard`).
* `corollary_r2_makespan_p6_bound`: Corollary 1's stated `Õ(p_max^6 · n)` bound derived directly
  from `corollary_r2_makespan_time`.
* `r2_soundness_nonvacuous`: concrete non-degenerate 4-job ground witness verifying exact optimal
  makespan, `ILP_6` feasibility/infeasibility, and Word-RAM input fitting.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset Cslib.WordRAM

/-! ## Stage 5: Binary Search and Top-Level Program (`r2MakespanCode`) -/

/-- Single binary-search iteration testing midpoint `rC = (rLo + rHi) / 2`. -/
def binSearchBody : Code .standard 36 := ram[
  rC ← rLo + rHi;
  rC ← rC / rTwo;
  ⟪decideCode⟫;
  rT1 ← #0;
  if rT1 < rOk then [
    rHi ← rC
  ] else [
    rLo ← rC + rOne
  ]
]

/-- Full 36-register Word-RAM program computing `optMakespanR2 inst.p₁ inst.p₂` in `rLo`. -/
def r2MakespanCode : Code .standard 36 := ram[
  ⟪scanInputCode⟫;
  rT1 ← #0;
  if rT1 < rP then [
    ⟪buildTypesCode⟫;
    ⟪sortTypesCode⟫;
    rLo ← #0;
    if rSumP1 < rSumP2 then [ rHi ← rSumP1 ] else [ rHi ← rSumP2 ];
    while rLo < rHi do [ ⟪binSearchBody⟫ ]
  ] else [
    rLo ← #0
  ]
]

private def binRank (d : ℕ) : ℕ :=
  if d = 0 then 0 else Nat.log 2 d + 1

private lemma binRank_lt_of_le_div_two {d d' : ℕ} (hd : 0 < d) (hle : d' ≤ d / 2) :
    binRank d' < binRank d := by
  unfold binRank
  simp only [show d ≠ 0 by omega, ↓reduceIte]
  by_cases hd0 : d' = 0
  · simp [hd0]
  · simp only [hd0, ↓reduceIte]
    have hpow1 : 2 ^ (Nat.log 2 d' + 1) ≤ d := by
      have h1 : 2 ^ Nat.log 2 d' ≤ d' := Nat.pow_log_le_self 2 hd0
      rw [pow_succ, mul_comm]
      omega
    have hpow2 : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two d
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (lt_of_le_of_lt hpow1 hpow2)

private lemma binRank_le_log_succ {d M : ℕ} (hle : d ≤ M) :
    binRank d ≤ Nat.log 2 (M + 2) + 1 := by
  unfold binRank
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

theorem r2Makespan_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w r2MakespanCode (.init (encodeR2 inst)) y
        (600 * ((inst.n + 1) + (P + 1) ^ 4 * (Nat.log 2 (inst.n * P + 2) + 1))) ∧
      y.regs rLo = optMakespanR2 inst.p₁ inst.p₂ := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set opt := optMakespanR2 inst.p₁ inst.p₂
  set L := Nat.log 2 (inst.n * P + 2) + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hw_raw : logWidth 8 (inst.n + P + 2) ≤ w := by simpa [sizeR2_eq] using hw
  have hF := fits_valBound hw_raw
  have hsum1_le : (∑ j : Fin inst.n, inst.p₁ j) ≤ inst.n * P := sum_p1_le inst
  have hsum2_le : (∑ j : Fin inst.n, inst.p₂ j) ≤ inst.n * P := sum_p2_le inst
  refine WP.exists_execWithin ?_
  unfold r2MakespanCode
  wram_call (scanInput_exec inst hw) with u₀ ⟨hu0L, hu0C⟩
  have hu0P : u₀.regs rP = P := hu0L.P_eq
  by_cases hP : 0 < P
  · -- Main branch: `1 ≤ P`
    have hP1 : 1 ≤ P := hP
    wram_exec * [hu0P]
    wram_call (buildTypes_exec inst hw (u₀.set rT1 0) (hu0L.set_gt (by decide) 0) hu0C)
      with u₁ ⟨hu1L, hu1T⟩
    wram_call (sortTypes_exec inst hw u₁ hu1L hu1T)
      with u₂ ⟨hu2L, ts, hvalid, hu2T⟩
    have hu2s1 : u₂.regs rSumP1 = ∑ j : Fin inst.n, inst.p₁ j := hu2L.sumP1_eq
    have hu2s2 : u₂.regs rSumP2 = ∑ j : Fin inst.n, inst.p₂ j := hu2L.sumP2_eq
    set hi₀ := min (∑ j : Fin inst.n, inst.p₁ j) (∑ j : Fin inst.n, inst.p₂ j)
    have hhi0_le : hi₀ ≤ inst.n * P := (min_le_left _ _).trans hsum1_le
    have hopt_le_hi0 : opt ≤ hi₀ := optMakespanR2_le_min_sums inst.p₁ inst.p₂
    let Inv (d : Data 36) : Prop :=
      HasLayout inst d ∧ HoldsTypes inst.n P ts d.mem ∧
      d.regs rLo ≤ opt ∧ opt ≤ d.regs rHi ∧ d.regs rHi ≤ inst.n * P
    have hbody : ∀ d, Inv d → (Cond.lt rLo rHi).Holds d →
        ∃ z, ExecWithin w binSearchBody d z (220 * (P + 1) ^ 4 + 308) ∧
          Inv z ∧ binRank (z.regs rHi - z.regs rLo) < binRank (d.regs rHi - d.regs rLo) := by
      intro d hInv hc
      obtain ⟨hdL, hdT, hlo_opt, hopt_hi, hhi_le⟩ := hInv
      have hlo_lt_hi : d.regs rLo < d.regs rHi := by simpa only [Cond.holds_lt] using hc
      set lo := d.regs rLo
      set hi := d.regs rHi
      have hlo_def : d.regs rLo = lo := rfl
      have hhi_def : d.regs rHi = hi := rfl
      set mid := (lo + hi) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_lt_hi : mid < hi := by omega
      have hmid_le_nP : mid ≤ inst.n * P := by omega
      refine WP.exists_execWithin ?_
      unfold binSearchBody
      wram_exec * [hdL.two_eq, hlo_def, hhi_def]
      have hdL' : HasLayout inst ((d.set rC (lo + hi)).set rC mid) :=
        (hdL.set_gt (by decide) _).set_gt (by decide) _
      wram_call (decide_exec inst hw hP1 hvalid ((d.set rC (lo + hi)).set rC mid) hdL' hdT
          (by simp) hmid_le_nP) with v ⟨hvPL, hvT, hvOk_le, hvOk_iff⟩
      have hvL : HasLayout inst v := hvPL.hasLayout hdL'
      have hvLo : v.regs rLo = lo := by
        rw [hvPL rLo (by decide)]; wram_simp * [hlo_def]
      have hvHi : v.regs rHi = hi := by
        rw [hvPL rHi (by decide)]; wram_simp * [hhi_def]
      have hvC : v.regs rC = mid := by
        rw [hvPL rC (by decide)]; simp
      wram_exec * [hvL.one_eq, hvLo, hvHi, hvC]
      · -- `0 < v.regs rOk`, so `v.regs rOk = 1` and `opt ≤ mid`: set `rHi ← mid`
        have hok1 : v.regs rOk = 1 := by omega
        have hopt_mid : opt ≤ mid := hvOk_iff.mp hok1
        refine ⟨by dsimp only [P] at *; omega,
          ⟨?_, hvT, by wram_simp * [hvLo]; exact hlo_opt, by wram_simp *; exact hopt_mid,
            by wram_simp *; omega⟩, ?_⟩
        · exact (hvL.set_gt (by decide) _).set_gt (by decide) _
        · wram_simp * [hvLo]
          exact binRank_lt_of_le_div_two (by omega) (by omega)
      · -- `v.regs rOk = 0`, so `mid < opt`: set `rLo ← mid + 1`
        have hok0 : v.regs rOk ≠ 1 := by omega
        have hmid_lt_opt : mid < opt := by
          by_contra hle; exact hok0 (hvOk_iff.mpr (by omega))
        refine ⟨by dsimp only [P] at *; omega,
          ⟨?_, hvT, by wram_simp *; omega, by wram_simp * [hvHi]; exact hopt_hi,
            by wram_simp * [hvHi]; omega⟩, ?_⟩
        · exact (hvL.set_gt (by decide) _).set_gt (by decide) _
        · wram_simp * [hvHi]
          exact binRank_lt_of_le_div_two (by omega) (by omega)
    have hfinish : ∀ v, opt ≤ v → v ≤ inst.n * P →
        ∃ y, ExecWithin w (ram[ while rLo < rHi do [ ⟪binSearchBody⟫ ] ])
            ((u₂.set rLo 0).set rHi v) y (L * (220 * (P + 1) ^ 4 + 310) + 2) ∧
          y.regs rLo = opt := by
      intro v hopt_v hv_le
      let d₀ := (u₂.set rLo 0).set rHi v
      have hinit : Inv d₀ :=
        ⟨(hu2L.set_gt (by decide) _).set_gt (by decide) _, hu2T,
          by dsimp only [d₀]; wram_simp *; exact Nat.zero_le _,
          by dsimp only [d₀]; wram_simp *; exact hopt_v,
          by dsimp only [d₀]; wram_simp *; exact hv_le⟩
      obtain ⟨y, hyExec, hyInv, hstop⟩ :=
        ExecWithin.loop_invariant Inv (fun d => binRank (d.regs rHi - d.regs rLo)) hbody hinit
      obtain ⟨_, _, hlo_opt, hopt_hi, _⟩ := hyInv
      have hlo_ge_hi : y.regs rHi ≤ y.regs rLo := by
        simp only [Cond.holds_lt] at hstop; omega
      have hrank_le : binRank (d₀.regs rHi - d₀.regs rLo) ≤ L := by
        have hr : d₀.regs rHi - d₀.regs rLo = v := by dsimp only [d₀]; wram_simp *
        rw [hr]
        exact binRank_le_log_succ hv_le
      have hloop_le : binRank (d₀.regs rHi - d₀.regs rLo) * (220 * (P + 1) ^ 4 + 308 + 2) + 2 ≤
          L * (220 * (P + 1) ^ 4 + 310) + 2 := by
        have h310 : 220 * (P + 1) ^ 4 + 308 + 2 = 220 * (P + 1) ^ 4 + 310 := by omega
        rw [h310]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hrank_le) 2
      exact ⟨y, hyExec.mono hloop_le, by omega⟩
    have htotal_le : 38 * inst.n + 36 + 1 + 1 + (16 * (P * (P + 1)) + 4) +
        (35 * (P * (P + 1)) ^ 2 + 10 * (P * (P + 1)) + 4) + 5 +
        (L * (220 * (P + 1) ^ 4 + 310) + 2) ≤
        600 * ((inst.n + 1) + (P + 1) ^ 4 * L) := by
      have hK_le : P * (P + 1) ≤ (P + 1) * (P + 1) := Nat.mul_le_mul_right _ (Nat.le_succ P)
      have hK2_le : (P * (P + 1)) ^ 2 ≤ (P + 1) ^ 4 := by
        have h1 : (P * (P + 1)) ^ 2 = (P * (P + 1)) * (P * (P + 1)) := by ring
        have h2 : (P + 1) ^ 4 = ((P + 1) * (P + 1)) * ((P + 1) * (P + 1)) := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul hK_le hK_le
      have hP4_pos : 1 ≤ (P + 1) ^ 4 := one_le_pow₀ (by omega)
      have hK_le_P4 : P * (P + 1) ≤ (P + 1) ^ 4 := by
        have h2 : (P + 1) ^ 4 = ((P + 1) * (P + 1)) * ((P + 1) * (P + 1)) := by ring
        nlinarith
      have h530 : L * (220 * (P + 1) ^ 4 + 310) ≤ 530 * ((P + 1) ^ 4 * L) := by nlinarith
      nlinarith
    wram_exec * [hu2s1, hu2s2]
    · obtain ⟨y, hyExec, hyOpt⟩ := hfinish (∑ j : Fin inst.n, inst.p₁ j)
        (hopt_le_hi0.trans (min_le_left _ _)) hsum1_le
      exact WP.of_execWithin hyExec ⟨by dsimp only [P] at htotal_le ⊢; omega, hyOpt⟩
    · obtain ⟨y, hyExec, hyOpt⟩ := hfinish (∑ j : Fin inst.n, inst.p₂ j)
        (hopt_le_hi0.trans (min_le_right _ _)) hsum2_le
      exact WP.of_execWithin hyExec ⟨by dsimp only [P] at htotal_le ⊢; omega, hyOpt⟩
  · -- Trivial branch: `P = 0`, so `optMakespanR2 = 0`
    have hP0 : P = 0 := by omega
    wram_exec * [hu0P]
    wram_simp *
    exact (optMakespanR2_eq_zero_of_pMax_zero inst.p₁ inst.p₂ hP0).symm

/-! ## Corollary 1 (`main.tex:510-512`): Uniform Transdichotomous Word-RAM Bounds -/

/-- Tight unconditional Word-RAM upper bound for `R2 || C_max`:
a single fixed 36-register Word-RAM program computes `optMakespanR2 inst.p₁ inst.p₂` in
`O(n + p_max^4 log(n p_max))` instructions under the standard logarithmic word-size assumption. -/
theorem corollary_r2_makespan_time :
    UniformComputableInTimeLogWord .standard
      (fun inst : R2Instance => optMakespanR2 inst.p₁ inst.p₂)
      (fun _ => encodeR2) sizeR2
      (fun inst _ =>
        601 * ((inst.n + 1) + (pMaxR2 inst.p₁ inst.p₂ + 1) ^ 4 *
          (Nat.log 2 (inst.n * pMaxR2 inst.p₁ inst.p₂ + 2) + 1))) := by
  refine ⟨8, by decide, ?_⟩
  have hadmit : InputAdmissible (fun _ => encodeR2)
      (fun inst w => logWidth 8 (sizeR2 inst) ≤ w) :=
    inputAdmissible_of_widthIndependent encodeR2 (fun inst => logWidth 8 (sizeR2 inst))
  have hbase := UniformComputableInTime.of_code r2MakespanCode rLo hadmit
    (fun inst w hw _ => r2Makespan_exec inst hw)
  refine hbase.mono (fun inst _ => ?_) (fun _ _ h => h) hadmit
  have hpos : 1 ≤ (inst.n + 1) + (pMaxR2 inst.p₁ inst.p₂ + 1) ^ 4 *
      (Nat.log 2 (inst.n * pMaxR2 inst.p₁ inst.p₂ + 2) + 1) := by omega
  omega

/-- Corollary 1 (`main.tex:510-512`): `R2 || C_max` is solved uniformly on the standard Word-RAM
in `Õ(p_max^6 · n)` time (explicitly `O((p_max + 1)^6 · (n + 1) · log(n · p_max + 2))`),
proved unconditionally under standard Lean axioms. -/
theorem corollary_r2_makespan_p6_bound :
    UniformComputableInTimeLogWord .standard
      (fun inst : R2Instance => optMakespanR2 inst.p₁ inst.p₂)
      (fun _ => encodeR2) sizeR2
      (fun inst _ =>
        1202 * ((pMaxR2 inst.p₁ inst.p₂ + 1) ^ 6 * (inst.n + 1) *
          (Nat.log 2 (inst.n * pMaxR2 inst.p₁ inst.p₂ + 2) + 1))) := by
  obtain ⟨k, hk, hcomp⟩ := corollary_r2_makespan_time
  refine ⟨k, hk, hcomp.mono (fun inst _ => ?_) (fun _ _ h => h) hcomp.inputAdmissible⟩
  set P := pMaxR2 inst.p₁ inst.p₂
  set L := Nat.log 2 (inst.n * P + 2) + 1
  have hP1 : 1 ≤ (P + 1) ^ 6 := one_le_pow₀ (by omega)
  have hP46 : (P + 1) ^ 4 ≤ (P + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h1 : inst.n + 1 ≤ (P + 1) ^ 6 * (inst.n + 1) * L := by
    have ha : inst.n + 1 ≤ (P + 1) ^ 6 * (inst.n + 1) := Nat.le_mul_of_pos_left _ hP1
    exact ha.trans (Nat.le_mul_of_pos_right _ hL1)
  have h2 : (P + 1) ^ 4 * L ≤ (P + 1) ^ 6 * (inst.n + 1) * L := by
    have ha : (P + 1) ^ 4 ≤ (P + 1) ^ 6 * (inst.n + 1) :=
      hP46.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact Nat.mul_le_mul_right L ha
  omega

/-! ## Non-Degenerate Ground Witness for `R2 || C_max` -/

/-- Concrete non-degenerate 4-job `R2 || C_max` witness (`p₁ = (2, 3, 1, 2)`, `p₂ = (3, 2, 2, 1)`):
`p_max = 3`, `optMakespanR2 = 3`, `ILP_6` is feasible at `C = 3` and infeasible at `C = 2`, and
the Word-RAM encoding fits at `w = logWidth 8 (sizeR2 inst)`. -/
theorem r2_soundness_nonvacuous :
    let inst : R2Instance := ⟨4, ![2, 3, 1, 2], ![3, 2, 2, 1]⟩
    pMaxR2 inst.p₁ inst.p₂ = 3 ∧
    optMakespanR2 inst.p₁ inst.p₂ = 3 ∧
    (∃ x s₁ s₂, ILP6Feasible inst.p₁ inst.p₂ 3 x s₁ s₂) ∧
    (¬ ∃ x s₁ s₂, ILP6Feasible inst.p₁ inst.p₂ 2 x s₁ s₂) ∧
    InputFits (logWidth 8 (sizeR2 inst)) (encodeR2 inst) := by
  intro inst
  have hpmax : pMaxR2 inst.p₁ inst.p₂ = 3 := by
    apply le_antisymm
    · rw [pMaxR2_le_iff]
      constructor <;> (intro j; fin_cases j <;> decide)
    · have h := le_pMaxR2_left inst.p₁ inst.p₂ (1 : Fin 4)
      simpa [inst] using h
  have hsched3 : ∃ σ : Fin 4 → Fin 2, makespanR2 inst.p₁ inst.p₂ σ ≤ 3 := by
    refine ⟨![0, 1, 0, 1], ?_⟩
    rw [makespanR2_le_iff]
    constructor <;> decide
  have hnosched2 : ¬ ∃ σ : Fin 4 → Fin 2, makespanR2 inst.p₁ inst.p₂ σ ≤ 2 := by
    rintro ⟨σ, hσ⟩
    rw [makespanR2_le_iff] at hσ
    rcases hσ with ⟨h1, h2⟩
    have hσ1 : σ 1 = 1 := by
      by_contra hne
      have h0 : σ 1 = 0 := by omega
      have hge : inst.p₁ 1 ≤ ∑ j : Fin 4 with σ j = 0, inst.p₁ j :=
        Finset.single_le_sum (f := inst.p₁) (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨mem_univ _, h0⟩)
      have hbad : inst.p₁ 1 ≤ 2 := hge.trans h1
      have hv : inst.p₁ 1 = 3 := rfl
      omega
    have hother : ∀ j : Fin 4, j ≠ 1 → σ j = 0 := by
      intro j hj
      by_contra hne
      have hj1 : σ j = 1 := by omega
      have hsub : ({1, j} : Finset (Fin 4)) ⊆ univ.filter (fun k => σ k = 1) := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [hσ1, hj1]
      have hle : ∑ k ∈ ({1, j} : Finset (Fin 4)), inst.p₂ k ≤ 2 :=
        (Finset.sum_le_sum_of_subset hsub (f := inst.p₂)).trans h2
      rw [Finset.sum_pair hj.symm] at hle
      have hpos : 1 ≤ inst.p₂ j := by fin_cases j <;> decide
      have hv1 : inst.p₂ 1 = 2 := rfl
      omega
    have hsub0 : ({0, 2, 3} : Finset (Fin 4)) ⊆ univ.filter (fun k => σ k = 0) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · simp [hother 0 (by decide)]
      · simp [hother 2 (by decide)]
      · simp [hother 3 (by decide)]
    have hle0 : ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), inst.p₁ k ≤ 2 :=
      (Finset.sum_le_sum_of_subset hsub0 (f := inst.p₁)).trans h1
    have hsum0 : ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), inst.p₁ k = 5 := by decide
    omega
  have hopt : optMakespanR2 inst.p₁ inst.p₂ = 3 := by
    apply le_antisymm
    · exact (optMakespanR2_le_iff _ _ 3).2 hsched3
    · by_contra hlt
      exact hnosched2 ((optMakespanR2_le_iff _ _ 2).1 (by omega))
  exact ⟨hpmax, hopt,
    (ilp6Feasible_iff_exists_schedule inst.p₁ inst.p₂ 3).2 hsched3,
    fun h => hnosched2 ((ilp6Feasible_iff_exists_schedule inst.p₁ inst.p₂ 2).1 h),
    inputFits_encodeR2 le_rfl⟩

end Papers.arxiv_2602_06514
