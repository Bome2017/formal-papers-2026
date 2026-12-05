module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29439.Coupling

/-!
# Pathwise Coupled Dominance and Stopped-Workload Ordering

Formalization of Section 6.1 (`SyS.tex`, lines 1449–1491) of `arXiv:2607.29439` under standard
Lean axioms: the coupled controlled workload trajectory `cplWorkload`, stopped workload
`cplStoppedWorkload`, the inductive pathwise coupling invariant (`cpl_invariant`), deterministic
stopped-workload dominance `cplStoppedWorkload_le_of_valid`, and the almost-sure lift
`stoppedWorkload_coupled_le_ae` under `couplingMeasure B Ψ₀`.

## Main declarations

- `cplWorkload`, `cplStoppedWorkload`.
- `cpl_invariant`, `cplStoppedWorkload_le_of_valid`, `stoppedWorkload_coupled_le_ae`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- Section 6.1 pathwise stopped-workload dominance (`SyS.tex`, lines 1449–1491): `cplWorkload`,
  `cplStoppedWorkload`, `cpl_invariant`, `cplStoppedWorkload_le_of_valid`,
  `stoppedWorkload_coupled_le_ae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section CouplingDominance

variable {Ω : Type*} [MeasurableSpace Ω]
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}

/-- Coupled controlled workload path $\hat{W}^x(\omega_c)$ on `CouplingSpace Ω YType`. -/
noncomputable def cplWorkload (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) : SkorokhodSpace ℝ :=
  workloadPath x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc)

theorem cplWorkload_def (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) :
    cplWorkload B g ωc =
      workloadPath x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc) := by rfl

@[simp, grind =] theorem cplWorkload_apply (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) :
    cplWorkload B g ωc =
      workloadPath x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc) := by rfl

/-- Coupled controlled workload stopped at zero $\hat{V}^x(\omega_c)$ on
`CouplingSpace Ω YType`. -/
noncomputable def cplStoppedWorkload (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) : SkorokhodSpace ℝ :=
  stopAtZeroMap (cplWorkload B g ωc)

theorem cplStoppedWorkload_def (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) :
    cplStoppedWorkload B g ωc = stopAtZeroMap (cplWorkload B g ωc) := by rfl

@[simp, grind =] theorem cplStoppedWorkload_eq (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) :
    cplStoppedWorkload B g ωc = stopAtZeroMap (cplWorkload B g ωc) := by rfl

private lemma rawNetput_le_workloadPath {y : ℝ} (hy : 0 ≤ y) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (t : ℝ≥0) :
    rawNetput y τ u t ≤ workloadPath y τ u t := by
  rw [workloadPath_apply_of_valid hy hτ hu, rawWorkload_apply]
  have hbdd : BddBelow ((fun s : ℝ≥0 ↦ min (rawNetput y τ u s) 0) '' Set.Icc 0 t) :=
    ⟨min (y - (t : ℝ)) 0, fun _ ⟨s, hs, h⟩ ↦ h ▸ min_le_min_right 0 (by
      have hst : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
      have hsum : 0 ≤ ∑ n ∈ Finset.range (arrivalCountSeq τ s), u n :=
        Finset.sum_nonneg fun n _ ↦ hu n
      rw [rawNetput_eq_sum_range hτ]; linarith)⟩
  have hsInf : sInf ((fun s : ℝ≥0 ↦ min (rawNetput y τ u s) 0) '' Set.Icc 0 t) ≤ 0 :=
    (csInf_le hbdd ⟨0, ⟨zero_le, zero_le⟩, rfl⟩).trans_eq
      (by dsimp only; rw [rawNetput_zero hτ.pos, min_eq_right hy])
  linarith

private lemma rawNetput_eq_workloadPath_of_lt_zeroHitTime {y : ℝ} (hy : 0 ≤ y) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < zeroHitTime (workloadPath y τ u)) :
    0 < rawNetput y τ u t ∧ rawNetput y τ u t = workloadPath y τ u t := by
  have hpos : 0 < workloadPath y τ u t := pos_of_lt_zeroHitTime ht
  have hnet_eq : rawNetput y τ u t = workloadPath y τ u t ∨ workloadPath y τ u t = 0 := by
    cases hk : arrivalCountSeq τ t with
    | zero =>
      have ht0 : t < τ 0 := (arrivalCountSeq_eq_zero_iff hτ).mp hk
      rw [workloadPath_of_lt_first hy hτ hu ht0, rawNetput_eq_sum_range hτ, hk,
        Finset.range_zero, Finset.sum_empty, add_zero]
      exact max_cases (y - (t : ℝ)) 0 |>.imp (fun h ↦ h.1.symm) (fun h ↦ h.1)
    | succ m =>
      rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
      have hpre := preJumpWorkload_eq_netput_of_le_zeroHitTime hy hτ hu
        ((ENNReal.coe_le_coe.mpr h1).trans ht.le)
      have hnet : rawNetput y τ u t = postJumpWorkload y τ u m - ((t : ℝ) - (τ m : ℝ)) := by
        rw [rawNetput_eq_sum_range hτ, hk, Finset.sum_range_succ, postJumpWorkload_apply, hpre]
        ring
      rw [workloadPath_of_mem_Ico hy hτ hu h1 h2, ← hnet]
      exact max_cases (rawNetput y τ u t) 0 |>.imp (fun h ↦ h.1.symm) (fun h ↦ h.1)
  rcases hnet_eq with heq | h0
  · exact ⟨heq ▸ hpos, heq⟩
  · exact ((lt_irrefl 0) (h0 ▸ hpos)).elim

private lemma sum_range_le_and_eq_iff_of_pos {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ r < b, 0 < f r) :
    ∑ r ∈ Finset.range a, f r ≤ ∑ r ∈ Finset.range b, f r ∧
      ((∑ r ∈ Finset.range a, f r = ∑ r ∈ Finset.range b, f r) ↔ a = b) := by
  have hle : ∑ r ∈ Finset.range a, f r ≤ ∑ r ∈ Finset.range b, f r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      fun r hr _ ↦ (hf r (Finset.mem_range.mp hr)).le
  refine ⟨hle, ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩⟩
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  have hle_succ := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_of_lt hlt)) fun r hr _ ↦ (hf r (Finset.mem_range.mp hr)).le
  rw [Finset.sum_range_succ, heq] at hle_succ
  linarith [hf a hlt]

theorem cplAlive_mono_index (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    {ωc : CouplingSpace Ω YType} (hτ : IsValidArrivalSeq (fun k ↦ B.T k ωc.1))
    {m n : ℕ} (hmn : m ≤ n) (hn : cplAlive B g n ωc) : cplAlive B g m ωc := by
  rw [cplAlive_iff_full] at hn ⊢
  exact ⟨hτ, (ENNReal.coe_le_coe.mpr (hτ.strictMono.monotone hmn)).trans hn.2⟩

theorem le_zeroHitTime_baseline_of_cplAlive (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    {ωc : CouplingSpace Ω YType} (hτ : IsValidArrivalSeq (fun k ↦ B.T k ωc.1)) {n : ℕ}
    (hn : cplAlive B g n ωc)
    (hsum : ∀ k ≤ n,
      ∑ j ∈ Finset.range k, cplJump B g j ωc ≤ ∑ j ∈ Finset.range k, B.jump j ωc.1) :
    (B.T n ωc.1 : ℝ≥0∞) ≤ zeroHitTime (B.workload ωc.1) := by
  rw [cplAlive_iff_full] at hn
  rw [B.workload_apply, le_zeroHitTime_iff_forall_lt_pos]
  intro s hs
  have hnet_cpl := rawNetput_eq_workloadPath_of_lt_zeroHitTime B.hx.le hτ
    (fun k ↦ cplJump_nonneg B g k ωc) ((ENNReal.coe_lt_coe.mpr hs).trans_le hn.2)
  have hnet_le : rawNetput x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc) s ≤
      rawNetput x (fun k ↦ B.T k ωc.1) (fun k ↦ B.jump k ωc.1) s := by
    rw [rawNetput_eq_sum_range hτ, rawNetput_eq_sum_range hτ]
    linarith [hsum _ ((arrivalCountSeq_le_iff hτ).mpr hs)]
  linarith [hnet_cpl.1, rawNetput_le_workloadPath B.hx.le hτ (fun k ↦ B.jump_nonneg k ωc.1) s]

theorem cplI_eq_joinDec_of_alive (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    {ωc : CouplingSpace Ω YType} (hτ : IsValidArrivalSeq (fun k ↦ B.T k ωc.1)) {n : ℕ}
    (hn : cplAlive B g n ωc) (hcnt : uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n)
    (hsum : ∀ k ≤ n,
      ∑ j ∈ Finset.range k, cplJump B g j ωc ≤ ∑ j ∈ Finset.range k, B.jump j ωc.1)
    (heq : ∑ j ∈ Finset.range n, cplJump B g j ωc = ∑ j ∈ Finset.range n, B.jump j ωc.1) :
    cplI B g n ωc = B.joinDec n ωc.1 := by
  classical
  have hy : cplY B g n ωc = B.Y n ωc.1 := by
    rw [cplY_eq, ite_eq_left_iff]; exact fun h ↦ (h ⟨hn, hcnt⟩).elim
  have hpre : preJumpWorkload x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc) n =
      preJumpWorkload x (fun k ↦ B.T k ωc.1) (fun k ↦ B.jump k ωc.1) n := by
    rw [preJumpWorkload_eq_netput_of_le_zeroHitTime B.hx.le hτ (fun k ↦ cplJump_nonneg B g k ωc)
        ((cplAlive_iff_full B g n ωc).mp hn).2,
      preJumpWorkload_eq_netput_of_le_zeroHitTime B.hx.le hτ (fun k ↦ B.jump_nonneg k ωc.1)
        (B.workload_apply ωc.1 ▸ le_zeroHitTime_baseline_of_cplAlive B g hτ hn hsum), heq]
  rw [cplI_eq_ctrlJoinRec, ctrlJoinRec_eq, BaselineModel.joinDec_apply, baselineJoinRec_eq,
    show ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc) (fun k ↦ cplS B g k ωc)
      (fun k ↦ cplJ B g k ωc) = fun k ↦ cplJump B g k ωc from
      funext fun k ↦ (cplJump_eq_ctrlJumpRec B g k ωc).symm,
    show baselineJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ B.Y k ωc.1) (fun k ↦ B.S k ωc.1) =
      fun k ↦ B.jump k ωc.1 from funext fun k ↦ (B.jump_def k ωc.1).symm, hy, hpre]

private def CplInv (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) (n : ℕ) : Prop :=
  cplJoinCount B g ωc n ≤ uncontrolledJoinCount B ωc.1 n ∧
    (∀ j < n, (cplI B g j ωc && cplJ B g j ωc) = true →
      cplJump B g j ωc = B.S (kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j)) ωc.1) ∧
    (∑ j ∈ Finset.range n, cplJump B g j ωc =
        ∑ r ∈ Finset.range (cplJoinCount B g ωc n),
          B.S (kthUncontrolledJoinIdx B ωc.1 r) ωc.1 ∧
      ∑ r ∈ Finset.range (cplJoinCount B g ωc n),
          B.S (kthUncontrolledJoinIdx B ωc.1 r) ωc.1 ≤
        ∑ j ∈ Finset.range n, B.jump j ωc.1 ∧
      ((∑ j ∈ Finset.range n, cplJump B g j ωc = ∑ j ∈ Finset.range n, B.jump j ωc.1) ↔
        uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n))

private lemma cpl_invariant_prefix (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    {ωc : CouplingSpace Ω YType} (hτ : IsValidArrivalSeq (fun k ↦ B.T k ωc.1))
    (n : ℕ) (hS : ∀ j < n, B.joinDec j ωc.1 = true → 0 < B.S j ωc.1)
    (halive : ∀ m, m + 1 ≤ n → cplAlive B g m ωc) : CplInv B g ωc n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [CplInv, cplJoinCount_zero]
    | succ m =>
      have halive_m : cplAlive B g m ωc := halive m le_rfl
      have hm_inv : ∀ k ≤ m, CplInv B g ωc k := fun k hk ↦
        ih k (Nat.lt_succ_of_le hk) (fun j hj ↦ hS j (hj.trans_le (hk.trans (Nat.le_succ m))))
          fun r hr ↦ halive r (hr.trans (hk.trans (Nat.le_succ m)))
      rcases hm_inv m le_rfl with ⟨hcnt_m, hb_m, hsum_m, hle_m, hiff_m⟩
      have hsum_le_m : ∀ k ≤ m,
          ∑ j ∈ Finset.range k, cplJump B g j ωc ≤ ∑ j ∈ Finset.range k, B.jump j ωc.1 :=
        fun k hk ↦ by rcases hm_inv k hk with ⟨_, _, h1, h2, _⟩; exact h1 ▸ h2
      have hS_pos_lt : ∀ r < uncontrolledJoinCount B ωc.1 (m + 1),
          0 < B.S (kthUncontrolledJoinIdx B ωc.1 r) ωc.1 := fun r hr ↦
        hS _ (kthUncontrolledJoinIdx_lt B ωc.1 hr) (joinDec_kthUncontrolledJoinIdx B ωc.1 hr)
      have hBsum : ∑ j ∈ Finset.range (m + 1), B.jump j ωc.1 =
          ∑ r ∈ Finset.range (uncontrolledJoinCount B ωc.1 (m + 1)),
            B.S (kthUncontrolledJoinIdx B ωc.1 r) ωc.1 := by
        rw [sum_range_jump_eq_sum_kthUncontrolledJoinIdx]
        exact Finset.sum_congr rfl fun r hr ↦
          max_eq_left (hS_pos_lt r (Finset.mem_range.mp hr)).le
      have hstep : cplJoinCount B g ωc (m + 1) ≤ uncontrolledJoinCount B ωc.1 (m + 1) ∧
          ((cplI B g m ωc && cplJ B g m ωc) = true → cplJump B g m ωc =
            B.S (kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc m)) ωc.1) := by
        cases hdec : cplI B g m ωc && cplJ B g m ωc
        · rw [cplJoinCount_succ, hdec, uncontrolledJoinCount_succ]
          exact ⟨by simpa using hcnt_m.trans (Nat.le_add_right _ _), fun h ↦ by simp at h⟩
        · rcases eq_or_lt_of_le hcnt_m with heq | hlt
          · have hI := cplI_eq_joinDec_of_alive B g hτ halive_m heq.symm hsum_le_m
              (hiff_m.mpr heq.symm)
            have hBm : B.joinDec m ωc.1 = true := hI ▸ ((Bool.and_eq_true _ _).mp hdec).1
            have hidx := ((kthUncontrolledJoinIdx_eq_iff_of_lt B ωc.1 (lt_add_one m)).mpr
              ⟨heq.symm, hBm⟩).1
            have hSm : cplS B g m ωc = B.S m ωc.1 := by
              rw [cplS_eq, ite_eq_left_iff.mpr fun h ↦ (h ⟨halive_m, hdec⟩).elim,
                ite_eq_left_iff.mpr fun h ↦ (h heq.symm).elim]
            refine ⟨by rw [cplJoinCount_succ, hdec, uncontrolledJoinCount_succ, hBm, heq],
              fun _ ↦ ?_⟩
            rw [cplJump_eq_step, hdec]
            simp [hSm, max_eq_left (hS m (lt_add_one m) hBm).le, hidx]
          · have hBm_pos := hS_pos_lt _ (hlt.trans_le
              (monotone_uncontrolledJoinCount B ωc.1 (Nat.le_succ m)))
            have hSm : cplS B g m ωc =
                B.S (kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc m)) ωc.1 := by
              rw [cplS_eq, ite_eq_left_iff.mpr fun h ↦ (h ⟨halive_m, hdec⟩).elim,
                ite_eq_right_iff.mpr fun h ↦ (hlt.ne' h).elim,
                ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
            refine ⟨?_, fun _ ↦ ?_⟩
            · rw [cplJoinCount_succ, hdec, uncontrolledJoinCount_succ]
              exact (Nat.succ_le_of_lt hlt).trans (Nat.le_add_right _ _)
            · rw [cplJump_eq_step, hdec]; simp [hSm, max_eq_left hBm_pos.le]
      have hb_succ : ∀ j < m + 1, (cplI B g j ωc && cplJ B g j ωc) = true →
          cplJump B g j ωc = B.S (kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j)) ωc.1 :=
        fun j hj hjd ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun h ↦ hb_m j h hjd)
          fun h ↦ by subst h; exact hstep.2 hjd
      have hcpl_sum : ∑ j ∈ Finset.range (m + 1), cplJump B g j ωc =
          ∑ r ∈ Finset.range (cplJoinCount B g ωc (m + 1)),
            B.S (kthUncontrolledJoinIdx B ωc.1 r) ωc.1 := by
        rw [Finset.sum_range_succ, cplJoinCount_succ]
        cases hdec : cplI B g m ωc && cplJ B g m ωc
        · rw [cplJump_eq_step, hdec]; simpa using hsum_m
        · simp [hstep.2 hdec, hsum_m, Finset.sum_range_succ]
      rcases sum_range_le_and_eq_iff_of_pos hstep.1 hS_pos_lt with ⟨hle_succ, hiff_succ⟩
      rw [← hBsum] at hle_succ hiff_succ; rw [← hcpl_sum] at hiff_succ
      exact ⟨hstep.1, hb_succ, hcpl_sum, hle_succ, hiff_succ.trans ⟨Eq.symm, Eq.symm⟩⟩

/-- Inductive pathwise coupling invariant (`SyS.tex`, lines 1464–1491): whenever the arrival
sequence is valid, baseline service times are positive, and the coupled controlled workload stays
strictly positive on $[0, T_n)$, the coupled join count is dominated by the uncontrolled join
count, every coupled jump equals the corresponding $k$-th uncontrolled service requirement
$S_{n_k}$, and total coupled work up to $n$ is dominated by uncontrolled work with equality iff the
join counts coincide. -/
theorem cpl_invariant (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    {ωc : CouplingSpace Ω YType} (hτ : IsValidArrivalSeq (fun k ↦ B.T k ωc.1))
    (hS : ∀ k, 0 < B.S k ωc.1) {n : ℕ} (halive : cplAlive B g n ωc) :
    cplJoinCount B g ωc n ≤ uncontrolledJoinCount B ωc.1 n ∧
      (∀ j < n, (cplI B g j ωc && cplJ B g j ωc) = true →
        cplJump B g j ωc = B.S (kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j)) ωc.1) ∧
      (∑ j ∈ Finset.range n, cplJump B g j ωc =
          ∑ r ∈ Finset.range (cplJoinCount B g ωc n),
            B.S (kthUncontrolledJoinIdx B ωc.1 r) ωc.1 ∧
        ∑ r ∈ Finset.range (cplJoinCount B g ωc n),
            B.S (kthUncontrolledJoinIdx B ωc.1 r) ωc.1 ≤
          ∑ j ∈ Finset.range n, B.jump j ωc.1 ∧
        ((∑ j ∈ Finset.range n, cplJump B g j ωc = ∑ j ∈ Finset.range n, B.jump j ωc.1) ↔
          uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n)) :=
  cpl_invariant_prefix B g hτ n (fun j _ _ ↦ hS j)
    fun _ hm ↦ cplAlive_mono_index B g hτ (Nat.le_of_lt hm) halive

/-- Deterministic pointwise stopped-workload dominance $\hat{V}^x \le V^x$ on every sample point
with a valid arrival sequence and positive baseline service times (`SyS.tex`, lines 1449–1491). -/
theorem cplStoppedWorkload_le_of_valid (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    {ωc : CouplingSpace Ω YType} (hτ : IsValidArrivalSeq (fun k ↦ B.T k ωc.1))
    (hS : ∀ k, 0 < B.S k ωc.1) :
    cplStoppedWorkload B g ωc ≤ B.stoppedWorkload ωc.1 := by
  intro t
  rw [cplStoppedWorkload_eq, BaselineModel.stoppedWorkload_eq, cplWorkload_apply,
    B.workload_apply, stopAtZeroMap_apply, stopAtZeroMap_apply,
    rationalZeroHit_workloadPath_eq, rationalZeroHit_workloadPath_eq]
  by_cases ht : (t : ℝ≥0∞) < zeroHitTime (cplWorkload B g ωc)
  · have hnet_le_at : ∀ s ≤ t,
        rawNetput x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc) s ≤
          rawNetput x (fun k ↦ B.T k ωc.1) (fun k ↦ B.jump k ωc.1) s := fun s hst ↦ by
      have hs_lt := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
      rw [rawNetput_eq_sum_range hτ, rawNetput_eq_sum_range hτ]
      cases hk : arrivalCountSeq (fun k ↦ B.T k ωc.1) s with
      | zero => simp
      | succ m =>
        rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨hm1, _⟩
        have halive : ∀ r, r + 1 ≤ m + 1 → cplAlive B g r ωc := fun r hr ↦
          (cplAlive_iff_full B g r ωc).mpr ⟨hτ, (ENNReal.coe_le_coe.mpr
            ((hτ.strictMono.monotone (Nat.lt_succ_iff.mp hr)).trans hm1)).trans hs_lt.le⟩
        rcases cpl_invariant_prefix B g hτ (m + 1) (fun j _ _ ↦ hS j) halive with
          ⟨_, _, h1, h2, _⟩
        linarith [h1 ▸ h2]
    have hpos_B : (t : ℝ≥0∞) < zeroHitTime (B.workload ωc.1) := by
      rw [B.workload_apply, lt_zeroHitTime_iff_forall_pos]; intro s hst
      have hcpl := rawNetput_eq_workloadPath_of_lt_zeroHitTime B.hx.le hτ
        (fun k ↦ cplJump_nonneg B g k ωc) ((ENNReal.coe_le_coe.mpr hst).trans_lt ht)
      linarith [hcpl.1, hnet_le_at s hst,
        rawNetput_le_workloadPath B.hx.le hτ (fun k ↦ B.jump_nonneg k ωc.1) s]
    have hcpl_t := rawNetput_eq_workloadPath_of_lt_zeroHitTime B.hx.le hτ
      (fun k ↦ cplJump_nonneg B g k ωc) ht
    have hle_t : cplWorkload B g ωc t ≤ B.workload ωc.1 t := by
      rw [cplWorkload_apply, B.workload_apply]
      linarith [hcpl_t.2, hnet_le_at t le_rfl,
        rawNetput_le_workloadPath B.hx.le hτ (fun k ↦ B.jump_nonneg k ωc.1) t]
    rw [cplWorkload_apply] at ht; rw [B.workload_apply] at hpos_B hle_t
    rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, ite_eq_left_iff.mpr fun h ↦ (h hpos_B).elim]
    exact max_le_max_right 0 hle_t
  · rw [cplWorkload_apply] at ht; rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    split_ifs <;> [exact le_max_right _ 0; exact le_rfl]

/-- Almost-sure pathwise stopped-workload dominance $\hat{V}^x \le V^x$ under
`couplingMeasure B Ψ₀` when `∀ y, Ψ y = Ψ₀` (`SyS.tex`, lines 1449–1453). -/
theorem stoppedWorkload_coupled_le_ae (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) :
    ∀ᵐ ωc ∂couplingMeasure B Ψ₀, cplStoppedWorkload B g ωc ≤ B.stoppedWorkload ωc.1 :=
  (ae_valid_and_pos_couplingMeasure B hΨ₀).mono fun _ ⟨hτ, hS, _⟩ ↦
    cplStoppedWorkload_le_of_valid B g hτ hS

end CouplingDominance

end Papers.arxiv_2607_29439
